From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Terms Utils.
Require Import HM.Declarative.HMDeclarativeSyntax
  HM.Declarative.HMDeclarativeTyping HM.Declarative.HMDeclarativeSubstitution
  HM.Declarative.Completeness.HMDeclarativeCompletenessSchemeTransfer
  HM.Declarative.Completeness.HMDeclarativeCompletenessCommon
  HM.W.HMWSolver.

(** * Реляционный алгоритм W

    Успешный вывод W строится по синтаксису выражения, используя
    контракт решателя для унификации монотипов. Запас имён представлен
    счётчиком: имена ниже него уже зарезервированы.
    Свободные имена внешнего окружения можно закрепить, оставив при этом
    разрешёнными подстановки для переменных, порождённых под лямбдами.
    Кванторы не подставляются; ниже отдельно проверяется отсутствие захвата
    при каждом уточнении окружения. *)

(** ** Выделение имён и правила исполнения *)

(** При инстанцировании счётчик и имена тела запрещают использовать
    уже занятые имена, включая имена из соседних подвыражений. *)
Definition hm_w_var_avoid (n : nat) (s : hm_scheme) : list nat :=
  seq 0 n ++ type_fv (scheme_body s).

(** Одновременная выдача свежих переменных для кванторов схемы. *)
Definition hm_w_var_type (n : nat) (s : hm_scheme) : hm_type :=
  type_subst (subst_freshen (scheme_bound s) (hm_w_var_avoid n s) [])
    (scheme_body s).

(** Следующее свободное имя строго выше уже выданных имён. *)
Definition hm_w_next (n : nat) (t : hm_type) : nat :=
  Nat.max n (Utils.open_ids_bound (type_fv t)).

(** Успешное исполнение W. Правый подвывод получает окружение после
    подстановки левого. В применении решается одно уравнение, а в [let]
    схема вычисляется обобщением в уточнённом окружении. Ни один шаг
    не обращается к декларативному суждению. *)
Inductive hm_w_run (solve : hm_w_solver) (r : list nat) :
    hm_env -> hm_expr -> nat -> hm_subst -> hm_type -> nat -> Prop :=
| HMW_Var : forall g n x s,
    nth_error g x = Some s ->
    hm_w_run solve r g (EVar x) n [] (hm_w_var_type n s)
      (hm_w_next n (hm_w_var_type n s))
| HMW_Int : forall g n, hm_w_run solve r g EInt n [] TInt n
| HMW_Bool : forall g n, hm_w_run solve r g EBool n [] TBool n
| HMW_Lam : forall g n e s b m,
    hm_w_run solve r (mono (TVar n) :: g) e (S n) s b m ->
    hm_w_run solve r g (ELam e) n s (TArrow (type_subst s (TVar n)) b) m
| HMW_App : forall g n f a s t m d u k w,
    hm_w_run solve r g f n s t m ->
    hm_w_run solve r (env_subst s g) a m d u k ->
    solve r (type_subst d t) (TArrow u (TVar k)) w ->
    hm_w_run solve r g (EApp f a) n (subst_compose w (subst_compose d s))
      (type_subst w (TVar k)) (S k)
| HMW_Pair : forall g n e f s t m d u k,
    hm_w_run solve r g e n s t m ->
    hm_w_run solve r (env_subst s g) f m d u k ->
    hm_w_run solve r g (EPair e f) n (subst_compose d s)
      (TPair (type_subst d t) u) k
| HMW_Let : forall g n e f s t m d u k,
    hm_w_run solve r g e n s t m ->
    hm_w_run solve r (Gen (env_subst s g) t :: env_subst s g) f m d u k ->
    hm_w_run solve r g (ELet e f) n (subst_compose d s) u k.

(** ** Живые имена и инварианты входа *)

(** Листья типа покрываются запасом и не встречаются среди запрещённых. *)
Definition hm_w_live (k : nat) (avoid xs : list nat) : Prop :=
  Utils.nat_list_bounded_avoiding k avoid xs.

(** Любой живой лист имени имеет живые образы. Это используется и для
    имён, не входящих в текущий контекст, но ожидающих унификации. *)
Definition hm_w_live_subst (k : nat) (avoid : list nat) (s : hm_subst) : Prop :=
  forall x, x < k -> ~ In x avoid ->
    hm_w_live k avoid (type_fv (type_subst s (TVar x))).

(** Для защиты от захвата схема либо неподвижна (её свободные имена
    закреплены), либо все её кванторы запрещены для живых листьев. *)
Definition hm_w_ok
    (r : list nat) (g : hm_env) (avoid : list nat) (n : nat) : Prop :=
  hm_w_live n avoid (env_fv g) /\
  (forall x, In x (r ++ avoid) -> x < n) /\
  forall s, In s g -> incl (scheme_fv s) r \/ incl (scheme_bound s) avoid.

(** Схема из окружения не имеет внешних свободных имён. *)
Local Lemma w_member_fv g s : In s g -> incl (scheme_fv s) (env_fv g).
Proof.
  intros S x X. unfold env_fv. apply in_flat_map. exists s. auto.
Qed.

(** Подстановка переносит живость с листьев на весь тип. *)
Local Lemma w_live_type k a s t :
  hm_w_live_subst k a s -> hm_w_live k a (type_fv t) ->
  hm_w_live k a (type_fv (type_subst s t)).
Proof.
  intros S T y Y. apply type_subst_fv_spec in Y as (x & X & Y).
  destruct (T x X). eapply S; eauto.
Qed.

Local Notation w_live_weaken := Utils.nat_list_bounded_avoiding_mono
  (only parsing).

(** Пустая подстановка ничего не меняет. *)
Local Lemma w_live_nil k a : hm_w_live_subst k a [].
Proof. intros x X A y [<-|[]]. auto. Qed.

(** Отказ от части запретов допустим для всех выходных листьев подстановки,
    если она не меняет ни одного запрещённого входного имени. *)
Local Lemma w_live_relax k a b s :
  hm_w_live_subst k (b ++ a) s -> hm_subst_fixes b s ->
  hm_w_live_subst k a s.
Proof.
  intros S F x X A.
  destruct (in_dec Nat.eq_dec x b) as [B|B].
  - rewrite (F x B). intros y [<-|[]]. auto.
  - intros y Y. destruct (S x X ltac:(rewrite in_app_iff; tauto) y Y).
    rewrite in_app_iff in H0. tauto.
Qed.

(** При композиции можно передать второй подстановке любой живой тип,
    полученный на первой стадии. *)
Local Lemma w_live_compose k a s d :
  hm_w_live_subst k a s -> hm_w_live_subst k a d ->
  hm_w_live_subst k a (subst_compose d s).
Proof.
  intros S D x X A. rewrite <- type_subst_compose.
  apply w_live_type; auto.
Qed.

(** Если живой тип использует только старые имена, дополнительный запрет
    на старое имя не нужен при тождественном образе самого имени. *)
Local Lemma w_safe r g a n k s :
  hm_w_ok r g a n -> n <= k -> hm_w_live_subst k a s ->
  hm_subst_fixes r s -> env_subst_safe s g.
Proof.
  intros (G & _ & Schemes) NK Live Fixed q Q x u y X Lookup Y Bound.
  destruct (Schemes q Q) as [Rigid|Hidden].
  - specialize (Fixed x (Rigid x X)). simpl in Fixed.
    rewrite Lookup in Fixed. subst u. simpl in Y.
    destruct Y as [<-|[]]. exact (proj2 (proj1 (scheme_fv_spec q x) X) Bound).
  - destruct (G x (w_member_fv g q Q x X)) as [Less Not].
    assert (Y' : In y (type_fv (type_subst s (TVar x)))).
    { simpl. now rewrite Lookup. }
    destruct (Live x ltac:(lia) Not y Y') as [_ Avoid].
    exact (Avoid (Hidden y Bound)).
Qed.

(** Безопасное уточнение сохраняет закреплённость неподвижных схем
    и тот же список кванторов у остальных. *)
Local Lemma w_ok_subst r g a n k s :
  hm_w_ok r g a n -> n <= k -> hm_w_live_subst k a s ->
  hm_subst_fixes r s -> hm_w_ok r (env_subst s g) a k.
Proof.
  intros (G & Below & Schemes) NK Live Fixed.
  split.
  - intros y Y. apply hm_decl_env_subst_fv_origin in Y as (x & X & Y).
    destruct (G x X). eapply Live; eauto. lia.
  - split; [intros x X; specialize (Below x X); lia|].
    intros q Q. unfold env_subst in Q.
    apply in_map_iff in Q as (p & <- & P).
    destruct (Schemes p P) as [R|B]; [left|now right].
    intros y Y.
    assert (Y' : In y (env_fv (env_subst s [p]))).
    { unfold env_fv, env_subst. simpl. now apply in_or_app; left. }
    apply hm_decl_env_subst_fv_origin in Y' as (x & X & Y').
    simpl in X. rewrite app_nil_r in X. specialize (R x X).
    rewrite (Fixed x R) in Y'. destruct Y' as [<-|[]]. exact R.
Qed.

(** Мономорфное связывание лямбды вводит текущее свободное имя. *)
Local Lemma w_ok_lambda r g a n :
  hm_w_ok r g a n -> hm_w_ok r (mono (TVar n) :: g) a (S n).
Proof.
  intros (G & Below & Schemes). split.
  - intros x [<-|X].
    + split; [lia|]. intro A.
      specialize (Below n ltac:(apply in_or_app; auto)). lia.
    + apply (w_live_weaken n (S n) a (env_fv g)); auto.
  - split; [intros x X; specialize (Below x X); lia|].
    intros q [<-|Q]; [right; intros x []|auto].
Qed.

(** У обобщения свободные имена уже находятся в окружении, а кванторы
    можно дополнительно запретить на время обработки тела. *)
Local Lemma w_ok_let r g a n t :
  hm_w_ok r g a n -> hm_w_live n a (type_fv t) ->
  hm_w_ok r (Gen g t :: g) (gen_vars g t ++ a) n.
Proof.
  intros (G & Below & Schemes) T. split.
  - intros x X. apply Gen_env_fv in X.
    destruct (G x X) as [L A]. split; [exact L|].
    rewrite in_app_iff. intros [B|B]; [|contradiction].
    apply gen_vars_spec in B. tauto.
  - split.
    + intros x X. repeat rewrite in_app_iff in X.
      destruct X as [R|[B|A]].
      * apply Below, in_or_app. auto.
      * apply gen_vars_spec in B. exact (proj1 (T x (proj1 B))).
      * apply Below, in_or_app. auto.
    + intros q [<-|Q]; [right; intros x X; apply in_or_app; auto|].
      destruct (Schemes q Q); [auto|right; intros x X; apply in_or_app; auto].
Qed.

(** Образ живой переменной при унификации остаётся живым: он либо
    сам исходный лист, либо один из листьев текущего уравнения. *)
Local Lemma w_solve_live solve (laws : hm_w_solver_laws solve)
    r a b s k v :
  solve r a b s -> hm_w_live k v (type_fv a ++ type_fv b) ->
  hm_w_live_subst k v s.
Proof.
  intros S L x X A y Y.
  destruct (hm_w_solve_support _ laws _ _ _ _ S x y Y) as [<-|Q];
    auto.
Qed.

(** Каждый выходной лист инстанцированной схемы либо из её свободной
    поддержки, либо из свежей порции запаса. *)
Local Lemma w_var_live g n v x q :
  nth_error g x = Some q -> hm_w_live n v (env_fv g) ->
  (forall x, In x v -> x < n) ->
  hm_w_live (hm_w_next n (hm_w_var_type n q)) v
    (type_fv (hm_w_var_type n q)).
Proof.
  intros At G V y Y. split.
  - unfold hm_w_next. eapply Nat.lt_le_trans.
    + exact (Utils.open_ids_bound_member _ _ Y).
    + apply Nat.le_max_r.
  - unfold hm_w_var_type in Y.
    apply type_subst_fv_spec in Y as (z & Z & Y).
    simpl in Y. rewrite subst_lookup_freshen in Y.
    destruct (existsb (Nat.eqb z) (scheme_bound q)) eqn:B;
      simpl in Y; destruct Y as [<-|[]].
    + intros A. apply (Utils.fresh_name_not_in (hm_w_var_avoid n q) z).
      unfold hm_w_var_avoid. apply in_or_app. left. apply in_seq.
      split; [lia|exact (V _ A)].
    + assert (Free : In z (scheme_fv q)).
      { apply scheme_fv_spec. split; [exact Z|].
        intros F. apply existsb_nat_eqb_spec in F. congruence. }
      exact (proj2 (G z (w_member_fv g q (nth_error_In _ _ At) z Free))).
Qed.

(** Безымянные константы и инстанцирование дают экземпляры схем напрямую. *)
Local Lemma w_var_instance n q : instance q (hm_w_var_type n q).
Proof.
  exists (subst_freshen (scheme_bound q) (hm_w_var_avoid n q) []).
  unfold instantiate, hm_w_var_type. apply instantiate_type_as_subst.
  intros x X B. rewrite subst_lookup_freshen.
  destruct (existsb (Nat.eqb x) (scheme_bound q)) eqn:E; [|reflexivity].
  apply existsb_nat_eqb_spec in E. contradiction.
Qed.

(** ** Инварианты результата и сохранение типизации *)

(** Образы имён, ещё не выданных к концу исполнения, тождественны. *)
Definition hm_w_unallocated (k : nat) (s : hm_subst) : Prop :=
  forall x, k <= x -> type_subst s (TVar x) = TVar x.

(** Инварианты выхода: запас монотонен, запрещённые имена неподвижны
    и отсутствуют среди выходных листьев, уточнение контекста безопасно. *)
Record hm_w_meta r g v n s t m : Prop := {
  hm_w_meta_progress : n <= m;
  hm_w_meta_result : hm_w_live m v (type_fv t);
  hm_w_meta_images : hm_w_live_subst m v s;
  hm_w_meta_rigid : hm_subst_fixes r s;
  hm_w_meta_hidden : hm_subst_fixes v s;
  hm_w_meta_unused : hm_w_unallocated m s;
  hm_w_meta_safe : env_subst_safe s g;
  hm_w_meta_env : hm_w_ok r (env_subst s g) v m
}.

(** Из покомпонентных инвариантов следуют безопасность и инвариант
    уточнённого окружения. *)
Local Lemma w_meta_finish r g v n s t m :
  hm_w_ok r g v n -> n <= m ->
  hm_w_live m v (type_fv t) -> hm_w_live_subst m v s ->
  hm_subst_fixes r s -> hm_subst_fixes v s -> hm_w_unallocated m s ->
  hm_w_meta r g v n s t m.
Proof.
  intros O L T I R V U. constructor; auto.
  - eapply w_safe; eauto.
  - eapply w_ok_subst; eauto.
Qed.

(** При переносе анализа на более поздний счётчик новые имена всё ещё
    тождественны для прежней подстановки. *)
Local Lemma w_images_weaken n k v s :
  n <= k -> hm_w_unallocated n s -> hm_w_live_subst n v s ->
  hm_w_live_subst k v s.
Proof.
  intros N U I x X A.
  destruct (Nat.lt_ge_cases x n) as [L|L].
  - apply (w_live_weaken n); [exact N|exact (I x L A)].
  - rewrite U by exact L. intros y [<-|[]]. auto.
Qed.

(** Композиция сохраняет неподвижность имён из общего списка. *)
Local Lemma w_fixed_compose r s d :
  hm_subst_fixes r s -> hm_subst_fixes r d ->
  hm_subst_fixes r (subst_compose d s).
Proof.
  intros S D x X. rewrite <- type_subst_compose, (S x X). now apply D.
Qed.

(** Имя вне запаса обеих стадий не меняется и композицией. *)
Local Lemma w_unused_compose m k s d :
  m <= k -> hm_w_unallocated m s -> hm_w_unallocated k d ->
  hm_w_unallocated k (subst_compose d s).
Proof.
  intros B S D x X. rewrite <- type_subst_compose, S by lia. now apply D.
Qed.

(** Два безопасных этапа уточнения совпадают с одним применением
    составной подстановки к окружению. *)
Local Lemma w_compose_env s d g :
  env_subst_safe s g ->
  env_subst d (env_subst s g) = env_subst (subst_compose d s) g.
Proof.
  intros S. apply hm_decl_factor_env_equal; [exact S|].
  intros x X. symmetry. apply type_subst_compose.
Qed.

(** Объединение поддержек живых типов сохраняет живость. *)
Local Notation w_live_app := Utils.nat_list_bounded_avoiding_app
  (only parsing).

(** Успешные подвыводы сохраняют совместимость счётчика и кванторов
    при всех последующих уточнениях. *)
Theorem hm_w_run_meta solve (laws : hm_w_solver_laws solve) :
  forall r g e n s t m, hm_w_run solve r g e n s t m ->
  forall v, hm_w_ok r g v n -> hm_w_meta r g v n s t m.
Proof.
  intros r g e n s t m Run. induction Run; intros v O.
  - eapply w_meta_finish; [exact O|apply Nat.le_max_l| | | | |].
    + eapply w_var_live; [exact H|exact (proj1 O)|].
      intros y Y. apply (proj1 (proj2 O)), in_or_app. auto.
    + apply w_live_nil.
    + intros y Y; reflexivity.
    + intros y Y; reflexivity.
    + intros y Y; reflexivity.
  - eapply w_meta_finish; [exact O|lia|intros x []|apply w_live_nil| | |];
      intros x X; reflexivity.
  - eapply w_meta_finish; [exact O|lia|intros x []|apply w_live_nil| | |];
      intros x X; reflexivity.
  - destruct (IHRun v (w_ok_lambda _ _ _ _ O))
      as [NM B I R V U _ _].
    eapply w_meta_finish; [exact O|lia| |exact I|exact R|exact V|exact U].
    simpl. apply w_live_app. split; [|exact B].
    apply I; [lia|]. intros X. pose proof (proj1 (proj2 O) n
      (in_or_app r v n (or_intror X))). lia.
  - destruct (IHRun1 v O) as [NM T I R V U Safe O'].
    destruct (IHRun2 v O') as [MK B J R' V' U' Safe' O''].
    assert (T' : hm_w_live (S k) v (type_fv (type_subst d t))).
    { eapply w_live_weaken; [apply Nat.le_succ_diag_r|].
      apply w_live_type; [exact J|eapply w_live_weaken; eauto]. }
    assert (N : hm_w_live (S k) v (type_fv (TVar k))).
    { intros y [<-|[]]. split; [lia|]. intros Y.
      pose proof (proj1 (proj2 O'') k (in_or_app r v k (or_intror Y))).
      lia. }
    assert (Equation :
      hm_w_live (S k) v (type_fv (type_subst d t) ++
        type_fv (TArrow u (TVar k)))).
    { apply w_live_app. split; [exact T'|]. simpl. apply w_live_app.
      split; [eapply w_live_weaken; eauto using Nat.le_succ_diag_r|exact N]. }
    assert (W : hm_w_live_subst (S k) v w) by (eapply w_solve_live; eauto).
    assert (WV : hm_subst_fixes v w).
    { intros x X. eapply hm_w_solve_outside; eauto.
      intros F. exact (proj2 (Equation x F) X). }
    assert (WU : hm_w_unallocated (S k) w).
    { intros x X. eapply hm_w_solve_outside; eauto.
      intros F. pose proof (proj1 (Equation x F)). lia. }
    eapply w_meta_finish; [exact O|lia| | | | |].
    + apply w_live_type; assumption.
    + apply w_live_compose; [|exact W].
      apply w_live_compose.
      * exact (w_images_weaken m (S k) v s ltac:(lia) U I).
      * exact (w_images_weaken k (S k) v d ltac:(lia) U' J).
    + apply w_fixed_compose; [now apply w_fixed_compose|].
      eapply hm_w_solve_fixed; eauto.
    + apply w_fixed_compose; [now apply w_fixed_compose|exact WV].
    + eapply w_unused_compose with (m := k); [lia| |exact WU].
      eapply w_unused_compose; eauto.
  - destruct (IHRun1 v O) as [NM T I R V U Safe O'].
    destruct (IHRun2 v O') as [MK B J R' V' U' Safe' O''].
    eapply w_meta_finish; [exact O|lia| | | | |].
    + simpl. apply w_live_app. split; [|exact B].
      apply w_live_type; [exact J|eapply w_live_weaken; eauto].
    + apply w_live_compose; [|exact J]. eapply w_images_weaken; eauto.
    + now apply w_fixed_compose.
    + now apply w_fixed_compose.
    + eapply w_unused_compose; eauto.
  - destruct (IHRun1 v O) as [NM T I R V U Safe O'].
    destruct (IHRun2 _ (w_ok_let _ _ _ _ _ O' T))
      as [MK B J R' V' U' Safe' O''].
    assert (V'' : hm_subst_fixes v d).
    { intros x X. apply V', in_or_app. now right. }
    eapply w_meta_finish; [exact O|lia| | | | |].
    + intros x X. destruct (B x X) as [L A].
      split; [exact L|]. intros F. apply A, in_or_app. now right.
    + apply w_live_compose; [eapply w_images_weaken; eauto|].
      eapply w_live_relax; [exact J|].
      intros x X. apply V', in_or_app. now left.
    + now apply w_fixed_compose.
    + now apply w_fixed_compose.
    + eapply w_unused_compose; eauto.
Qed.

(** Выражение имеет именно возвращённый монотип в уточнённом
    окружении [env_subst s g], а не обязательно в исходном [g]. *)
Theorem hm_w_run_sound solve (laws : hm_w_solver_laws solve) :
  forall r g e n s t m, hm_w_run solve r g e n s t m ->
  forall v, hm_w_ok r g v n -> hm_has_type (env_subst s g) e t.
Proof.
  intros r g e n s t m Run. induction Run; intros v O.
  - rewrite hm_decl_env_subst_empty.
    eapply HT_Var; [exact H|apply w_var_instance].
  - constructor.
  - constructor.
  - apply HT_Lam. specialize (IHRun v (w_ok_lambda _ _ _ _ O)).
    simpl in IHRun. now rewrite scheme_subst_mono in IHRun.
  - destruct (hm_w_run_meta solve laws _ _ _ _ _ _ _ Run1 v O)
      as [NM T I R V U Safe O'].
    destruct (hm_w_run_meta solve laws _ _ _ _ _ _ _ Run2 v O')
      as [MK B J R' V' U' Safe' O''].
    pose proof (hm_decl_env_subst_compose_safe g s d Safe Safe') as SafeSD.
    assert (Equation : hm_w_live (S k) v
      (type_fv (type_subst d t) ++ type_fv (TArrow u (TVar k)))).
    { apply w_live_app. split.
      - eapply w_live_weaken; [apply Nat.le_succ_diag_r|].
        apply w_live_type; [exact J|eapply w_live_weaken; eauto].
      - simpl. apply w_live_app. split.
        + eapply w_live_weaken; eauto using Nat.le_succ_diag_r.
        + intros x [<-|[]]. split; [lia|]. intros X.
          pose proof (proj1 (proj2 O'') k (in_or_app r v k (or_intror X))).
          lia. }
    assert (SafeW : env_subst_safe w (env_subst (subst_compose d s) g)).
    { rewrite <- w_compose_env by exact Safe.
      eapply w_safe with (n := k) (k := S k); try eassumption; [lia| |].
      - eapply w_solve_live; eauto.
      - eapply hm_w_solve_fixed; eauto. }
    rewrite <- w_compose_env by exact SafeSD.
    assert (Fn : hm_has_type (env_subst d (env_subst s g)) f
      (type_subst d t)).
    { apply hm_typing_type_subst; [exact Safe'|exact (IHRun1 v O)]. }
    specialize (IHRun2 v O').
    assert (Fn' : hm_has_type
      (env_subst w (env_subst (subst_compose d s) g)) f
      (type_subst w (type_subst d t))).
    { apply hm_typing_type_subst; [exact SafeW|].
      rewrite <- w_compose_env by exact Safe. exact Fn. }
    rewrite (hm_w_solve_sound _ laws _ _ _ _ H) in Fn'. simpl in Fn'.
    eapply HT_App; [exact Fn'|].
    apply hm_typing_type_subst; [exact SafeW|].
    rewrite <- w_compose_env by exact Safe. exact IHRun2.
  - destruct (hm_w_run_meta solve laws _ _ _ _ _ _ _ Run1 v O)
      as [_ _ _ _ _ _ Safe O'].
    destruct (hm_w_run_meta solve laws _ _ _ _ _ _ _ Run2 v O')
      as [_ _ _ _ _ _ Safe' _].
    rewrite <- w_compose_env by exact Safe. apply HT_Pair.
    + apply hm_typing_type_subst; [exact Safe'|exact (IHRun1 v O)].
    + exact (IHRun2 v O').
  - destruct (hm_w_run_meta solve laws _ _ _ _ _ _ _ Run1 v O)
      as [_ T _ _ _ _ Safe O'].
    pose proof (w_ok_let _ _ _ _ _ O' T) as BO.
    destruct (hm_w_run_meta solve laws _ _ _ _ _ _ _ Run2 _ BO)
      as [_ _ _ _ _ _ Safe' _].
    set (h := env_subst s g) in *.
    rewrite <- w_compose_env by exact Safe. fold h.
    destruct (transfer_let_fresh h (env_subst d h) d t)
      as [rhs_subst [Agree Transfer]].
    eapply HT_Let with (a := type_subst rhs_subst t).
    + pose proof (hm_typing_transfer h e t (IHRun1 v O)
        (env_subst d h) (fun x => x) rhs_subst) as Rhs.
      rewrite expr_rename_identity in Rhs. apply Rhs.
      intros x q X. exists (scheme_subst d q). split.
      * unfold env_subst. now rewrite nth_error_map, X.
      * eapply scheme_transfer_ext; [|apply scheme_subst_transfer].
        -- intros y Y. apply Agree.
           eapply w_member_fv; eauto using nth_error_In.
        -- apply Safe'. right. eapply nth_error_In; eauto.
    + pose proof (IHRun2 _ BO) as Body. simpl in Body.
      eapply hm_decl_body_more_general_scheme; [|exact Body].
      eapply hm_decl_subst_scheme_transfer_dominates.
      * apply Safe'. now left.
      * exact Transfer.
Qed.

(** ** Сравнение схем и окружений *)

(** Сравнивающая схема допускает лишь те экземпляры, которые допускает
    операционная схема после подстановки её свободных имён. Местная
    подстановка кванторов независима от сравнительной. *)
Definition hm_w_covers (theta : hm_subst) (s q : hm_scheme) : Prop :=
  forall t, instance q t -> exists local,
    transfer_type (scheme_bound s) theta local (scheme_body s) = t.

(** Модель сравнивает схемы окружений по позициям, а не требует, чтобы
    одно окружение было буквальной подстановкой другого. Свободные имена
    в образах свободных имён [g] должны быть свободны в [h]: это важно
    для шага обобщения. *)
Definition hm_w_model (theta : hm_subst) (g h : hm_env) : Prop :=
  Forall2 (hm_w_covers theta) g h /\
  forall x, In x (env_fv g) ->
    incl (type_fv (type_subst theta (TVar x))) (env_fv h).

(** При пустой подстановке окружение сравнимо с самим собой. *)
Lemma hm_w_model_identity g : hm_w_model [] g g.
Proof.
  split.
  - induction g as [|q g IH]; constructor; auto.
    intros t [local I]. exists local. now rewrite transfer_type_empty.
  - intros x X y [<-|[]]. exact X.
Qed.

(** Поиск позиции в сравнивающем окружении определяет соответствующую
    операционную схему. *)
Local Lemma w_model_lookup theta g h x q :
  Forall2 (hm_w_covers theta) g h -> nth_error h x = Some q ->
  exists s, nth_error g x = Some s /\ hm_w_covers theta s q.
Proof.
  intros M. revert x.
  induction M as [|s p g h C M IH]; intros [|i] At; simpl in At;
    try discriminate.
  - inversion At; subst. exists s. auto.
  - exact (IH i At).
Qed.

(** На типе без связанных имён смешанное инстанцирование совпадает
    с одной свободной подстановкой. *)
Local Lemma w_transfer_free t b d local :
  (forall x, In x (type_fv t) -> ~ In x b) ->
  transfer_type b d local t = type_subst d t.
Proof.
  induction t; intros F; simpl; try reflexivity;
    try (f_equal; [apply IHt1|apply IHt2]; intros x X;
      apply F, in_or_app; auto).
  destruct (existsb (Nat.eqb n) b) eqn:E; [|reflexivity].
  apply existsb_nat_eqb_spec in E. exfalso. exact (F n (or_introl eq_refl) E).
Qed.

(** Смешанное инстанцирование после безопасной подстановки схемы
    реализует композицию на её свободных именах. *)
Local Lemma w_transfer_compose t b s d local :
  (forall x u y, In x (type_fv t) -> ~ In x b ->
    subst_lookup x s = Some u -> In y (type_fv u) -> ~ In y b) ->
  transfer_type b d local
    (type_subst (filter (fun p => negb (existsb (Nat.eqb (fst p)) b)) s) t) =
  transfer_type b (subst_compose d s) local t.
Proof.
  induction t; intros Safe; simpl; try reflexivity.
  - rewrite subst_lookup_exclude.
    destruct (existsb (Nat.eqb n) b) eqn:B.
    + simpl. now rewrite B.
    + rewrite subst_lookup_compose.
      destruct (subst_lookup n s) as [u|] eqn:S.
      * apply w_transfer_free. intros y Y.
        eapply Safe; [now left| |exact S|exact Y].
        intros N. apply existsb_nat_eqb_spec in N. congruence.
      * simpl. now rewrite B.
  - f_equal; [apply IHt1|apply IHt2]; intros x u y X N S Y;
      eapply Safe; eauto using in_or_app.
  - f_equal; [apply IHt1|apply IHt2]; intros x u y X N S Y;
      eapply Safe; eauto using in_or_app.
Qed.

(** Остаток после уточнения окружения сохраняет сравнение; опасные
    совпадения его образов с кванторами не могут захватить переменные,
    поскольку сравнение использует смешанное инстанцирование. *)
Local Lemma w_model_factor theta s d g h :
  hm_w_model theta g h -> env_subst_safe s g ->
  (forall x, In x (env_fv g) ->
    type_subst theta (TVar x) = type_subst d (type_subst s (TVar x))) ->
  hm_w_model d (env_subst s g) h.
Proof.
  intros [M Images] Safe Factor. split.
  - assert (Covers : forall p q, In p g ->
      hm_w_covers theta p q -> hm_w_covers d (scheme_subst s p) q).
    { intros p q P C t Inst. destruct (C t Inst) as [local L].
      exists local. unfold scheme_subst. simpl.
      rewrite w_transfer_compose.
       - rewrite <- L. apply transfer_type_values_ext.
        intros x X Free.
        assert (X' : In x (scheme_fv p)).
        { apply scheme_fv_spec. auto. }
        specialize (Factor x (w_member_fv _ _ P _ X')).
        now rewrite <- type_subst_compose.
      - intros x u y X F At Y. eapply Safe; [exact P| |exact At|exact Y].
        apply scheme_fv_spec. auto. }
    clear Images Safe Factor. unfold env_subst.
    induction M; constructor; auto.
    + apply Covers; [now left|assumption].
    + apply IHM. intros p q P C. apply Covers; [now right|exact C].
  - intros x X y Y. apply hm_decl_env_subst_fv_origin in X as (z & Z & X).
    apply (Images z Z). rewrite Factor by exact Z.
    apply type_subst_fv_spec. exists x. auto.
Qed.

(** Мономорфный параметр источника моделируется отдельным образом
    свежего имени и не затрагивает схемы хвоста. *)
Local Lemma w_model_lambda theta g h k a :
  hm_w_model theta g h -> ~ In k (env_fv g) ->
  hm_w_model ((k, a) :: theta) (mono (TVar k) :: g) (mono a :: h).
Proof.
  intros [M Images] Fresh. split.
  - constructor.
    + intros t T. apply instance_mono in T. subst t.
      exists []. simpl. now rewrite Nat.eqb_refl.
    + assert (Covers : forall p q, In p g -> hm_w_covers theta p q ->
          hm_w_covers ((k, a) :: theta) p q).
      { intros p q P C t T. destruct (C t T) as [local L]. exists local.
         rewrite <- L. apply transfer_type_values_ext. intros x X Free.
        assert (X' : In x (scheme_fv p)) by (apply scheme_fv_spec; auto).
        assert (x <> k).
        { intro E. subst x. exact (Fresh (w_member_fv _ _ P _ X')). }
        simpl. apply Nat.eqb_neq in H. now rewrite H. }
      clear Images Fresh. induction M; constructor; auto.
      * apply Covers; [now left|assumption].
      * apply IHM. intros p q P C. apply Covers; [now right|exact C].
  - intros x X y Y. change (In x (k :: env_fv g)) in X.
    change (In y (scheme_fv (mono a) ++ env_fv h)).
    apply in_or_app. destruct X as [<-|X].
    + left. simpl in Y. rewrite Nat.eqb_refl in Y. now apply mono_fv_spec.
    + right. assert (x <> k) by (intro E; subst x; contradiction).
      simpl in Y. apply Nat.eqb_neq in H. rewrite H in Y.
      exact (Images x X y Y).
Qed.

(** При [let] частный RHS равен образу операционного RHS. Любой экземпляр
    его обобщения реализуется одной локальной подстановкой кванторов,
    потому что свободные образы операционной схемы не обобщаются. *)
Local Lemma w_model_let delta g h t u :
  hm_w_model delta g h -> type_subst delta t = u ->
  hm_w_model delta (Gen g t :: g) (Gen h u :: h).
Proof.
  intros [M Images] <-. split.
  - constructor; [|exact M]. intros v V.
    apply Gen_instance_iff in V as [eta [Fixed Equal]].
    exists (subst_compose eta delta). rewrite <- Equal, type_subst_compose.
    change (transfer_type (gen_vars g t) delta (subst_compose eta delta) t =
      type_subst (subst_compose eta delta) t).
    assert (Free : forall x, In x (type_fv t) ->
       ~ In x (gen_vars g t) -> In x (env_fv g)).
    { intros x X F. destruct (in_dec Nat.eq_dec x (env_fv g)); auto.
      exfalso. apply F, gen_vars_spec. auto. }
    assert (Agree : forall x, In x (type_fv t) ->
       ~ In x (gen_vars g t) ->
       type_subst delta (TVar x) =
       type_subst (subst_compose eta delta) (TVar x)).
    { intros x X N. rewrite <- type_subst_compose.
      symmetry. apply type_subst_irrelevant. intros y Y.
      apply Fixed. exact (Images x (Free x X N) y Y). }
    clear M Images Free Equal Fixed v. set (b := gen_vars g t) in *.
    clearbody b.
    induction t; simpl in *; try reflexivity.
    + destruct (existsb (Nat.eqb n) b) eqn:B; [reflexivity|].
      apply (Agree n); [now left|].
      intros N. apply existsb_nat_eqb_spec in N. congruence.
    + f_equal; [apply IHt1|apply IHt2]; intros x X N; apply Agree;
        [apply in_or_app; now left|exact N|apply in_or_app; now right|exact N].
    + f_equal; [apply IHt1|apply IHt2]; intros x X N; apply Agree;
        [apply in_or_app; now left|exact N|apply in_or_app; now right|exact N].
  - intros x X y Y. apply Gen_env_fv. apply Gen_env_fv in X.
    exact (Images x X y Y).
Qed.

(** ** Факторизация на входном запасе имён *)

(** Остаток факторизует модель на всём входном запасе. Такой запас
    включает ожидающие типы соседних ветвей, даже если их нет в Γ. *)
Definition hm_w_factor_on n theta s delta : Prop :=
  forall x, x < n -> type_subst theta (TVar x) =
    type_subst delta (type_subst s (TVar x)).

(** Факторизацию на именах можно применить к любому покрытому монотипу. *)
Local Lemma w_factor_type n theta s delta t :
  hm_w_factor_on n theta s delta ->
  (forall x, In x (type_fv t) -> x < n) ->
  type_subst theta t = type_subst delta (type_subst s t).
Proof.
  intros F T. rewrite type_subst_compose.
  apply hm_decl_type_subst_values_ext. intros x X.
  rewrite <- type_subst_compose. now apply F, T.
Qed.

(** Верхняя граница действует и на образы запрещённых имён:
    запрещённые имена не подставляются. *)
Local Lemma w_meta_image_below r g v n s t m :
  hm_w_meta r g v n s t m ->
  forall x, x < m -> forall y, In y (type_fv (type_subst s (TVar x))) ->
    y < m.
Proof.
  intros [_ _ I _ V _ _ _] x X y Y.
  destruct (in_dec Nat.eq_dec x v) as [InV|NotV].
  - rewrite V in Y by exact InV. destruct Y as [<-|[]]. exact X.
  - exact (proj1 (I x X NotV y Y)).
Qed.

(** Последовательная факторизация соединяет остатки обеих ветвей. *)
Local Lemma w_factor_chain n m theta s eta d delta :
  hm_w_factor_on n theta s eta ->
  hm_w_factor_on m eta d delta ->
  (forall x, x < n -> forall y, In y (type_fv (type_subst s (TVar x))) ->
    y < m) ->
  hm_w_factor_on n theta (subst_compose d s) delta.
Proof.
  intros F G Below x X. rewrite (F x X), <- type_subst_compose.
  eapply w_factor_type; [exact G|now apply Below].
Qed.

(** Добавление пары «свежее имя — тип» меняет лишь образ этого имени. *)
Local Lemma w_cons_other k t theta x :
  x <> k -> type_subst ((k, t) :: theta) (TVar x) =
    type_subst theta (TVar x).
Proof. intros N. simpl. apply Nat.eqb_neq in N. now rewrite N. Qed.

(** Расширение подстановки не влияет на монотип из старого запаса. *)
Local Lemma w_cons_old k t theta u :
  (forall x, In x (type_fv u) -> x < k) ->
  type_subst ((k, t) :: theta) u = type_subst theta u.
Proof.
  intros B. apply hm_decl_type_subst_values_ext.
  intros x X. apply w_cons_other. specialize (B x X). lia.
Qed.

(** Свежее имя не является закреплённым параметром. *)
Local Lemma w_cons_fixed r k t theta :
  (forall x, In x r -> x < k) -> hm_subst_fixes r theta ->
  hm_subst_fixes r ((k, t) :: theta).
Proof.
  intros B F x X. rewrite w_cons_other; [now apply F|].
  specialize (B x X). lia.
Qed.

(** ** Полнота относительно сравнивающего вывода *)

(** Полнота с остатком формулируется для любого сравнивающего вывода,
    не только для подстановок, безопасных под кванторами Γ. *)
Definition hm_w_complete_at solve e : Prop :=
  forall r g h n v theta u,
  hm_w_ok r g v n -> hm_w_model theta g h -> hm_subst_fixes r theta ->
  hm_has_type h e u ->
  exists s t m, hm_w_run solve r g e n s t m /\
    exists delta, hm_subst_fixes r delta /\ hm_w_factor_on n theta s delta /\
      u = type_subst delta t.

(** Сначала факторизуется левый вывод, затем остаток играет роль модели
    для правого. Одним итоговым остатком восстанавливаются оба типа. *)
Local Lemma w_complete_seq solve (laws : hm_w_solver_laws solve) e f :
  hm_w_complete_at solve e -> hm_w_complete_at solve f ->
  forall r g h n v theta a b,
    hm_w_ok r g v n -> hm_w_model theta g h -> hm_subst_fixes r theta ->
    hm_has_type h e a -> hm_has_type h f b ->
    exists s t m d u k,
      hm_w_run solve r g e n s t m /\
      hm_w_run solve r (env_subst s g) f m d u k /\
      exists delta, hm_subst_fixes r delta /\
        hm_w_factor_on n theta (subst_compose d s) delta /\
        a = type_subst delta (type_subst d t) /\ b = type_subst delta u.
Proof.
  intros Left Right r g h n v theta a b O Model Fixed A B.
  destruct (Left r g h n v theta a O Model Fixed A)
    as (s & t & m & L & eta & ER & EF & EA).
  pose proof (hm_w_run_meta solve laws _ _ _ _ _ _ _ L v O) as Meta.
  pose proof Meta as [NM T I R V U Safe O'].
  assert (Model' : hm_w_model eta (env_subst s g) h).
  { eapply w_model_factor; eauto. intros x X. apply EF.
    exact (proj1 (proj1 O x X)). }
  destruct (Right r (env_subst s g) h m v eta b O' Model' ER B)
    as (d & u & k & Run & delta & DR & DF & DB).
  exists s, t, m, d, u, k. split; [exact L|]. split; [exact Run|].
  exists delta. split; [exact DR|]. split.
  - eapply w_factor_chain; [exact EF|exact DF|].
    intros x X. eapply w_meta_image_below; [exact Meta|lia].
  - split; [|exact DB]. rewrite EA.
    eapply w_factor_type; [exact DF|].
    intros x X. exact (proj1 (T x X)).
Qed.

(** Декларативный вывод в сравнивающем окружении даёт успешное исполнение
    при инварианте [hm_w_ok] и модели [hm_w_model], фиксирующей жёсткие
    имена. Один остаток факторизует модель на всём входном запасе
    и превращает возвращённый тип в тип сравнивающего вывода. *)
Theorem hm_w_run_complete solve (laws : hm_w_solver_laws solve) :
  forall e, hm_w_complete_at solve e.
Proof.
  induction e as [i| | |e Body|f Fn a Arg|e Left f Right|e Rhs f Body];
    intros r g h n v theta u O Model Fixed Typed.
  - inversion Typed as [h' i' q u' At I| | | | | |]; subst.
    destruct (w_model_lookup theta g h i q (proj1 Model) At)
      as [s [L Covers]].
    destruct (Covers u I) as [local Eq].
    exists [], (hm_w_var_type n s), (hm_w_next n (hm_w_var_type n s)).
    split; [now constructor|].
    set (delta := subst_unfreshen (scheme_bound s) (hm_w_var_avoid n s)
      local ++ theta).
    assert (Old : forall x, x < n ->
      type_subst delta (TVar x) = type_subst theta (TVar x)).
    { intros x X. unfold delta. simpl. rewrite hm_decl_subst_lookup_app.
      rewrite subst_unfreshen_avoids; [reflexivity|].
      unfold hm_w_var_avoid. apply in_or_app. left. apply in_seq.
      split; [lia|exact X]. }
    exists delta. split.
    + intros x X. rewrite Old; [now apply Fixed|].
      apply (proj1 (proj2 O)), in_or_app. now left.
    + split; [intros x X; symmetry; now apply Old|].
      rewrite <- Eq. unfold delta, hm_w_var_type.
      apply hm_decl_freshen_transfer_append. intros x X.
      unfold hm_w_var_avoid. apply in_or_app. now right.
  - inversion Typed; subst u. exists [], TInt, n. split; [constructor|].
    exists theta. repeat split; assumption || reflexivity.
  - inversion Typed; subst u. exists [], TBool, n. split; [constructor|].
    exists theta. repeat split; assumption || reflexivity.
  - inversion Typed as [| | |h' e' a b BT| | |]; subst.
    assert (R : forall x, In x r -> x < n).
    { intros x X. apply (proj1 (proj2 O)), in_or_app. now left. }
    assert (M : hm_w_model ((n, a) :: theta)
        (mono (TVar n) :: g) (mono a :: h)).
    { apply w_model_lambda; [exact Model|].
      intros X. pose proof (proj1 (proj1 O n X)). lia. }
    destruct (Body r (mono (TVar n) :: g) (mono a :: h) (S n) v
      ((n, a) :: theta) b (w_ok_lambda _ _ _ _ O) M
      (w_cons_fixed r n a theta R Fixed) BT)
      as (s & t & m & Run & delta & DR & DF & DE).
    exists s, (TArrow (type_subst s (TVar n)) t), m. split.
    + now constructor.
    + exists delta. split; [exact DR|]. split.
      * intros x X. specialize (DF x ltac:(lia)).
        rewrite w_cons_other in DF by lia. exact DF.
      * simpl. f_equal; [|exact DE].
        specialize (DF n ltac:(lia)). simpl in DF.
        now rewrite Nat.eqb_refl in DF.
  - inversion Typed as [| | | |h' f' a' dom cod FT AT| |]; subst.
    destruct (w_complete_seq solve laws _ _ Fn Arg r g h n v theta
        (TArrow dom u) dom O Model Fixed FT AT)
      as (s & t & m & d & b & k & L & R & eta & ER & EF & EA & EB).
    pose proof (hm_w_run_meta solve laws _ _ _ _ _ _ _ L v O) as ML.
    pose proof (hm_w_run_meta solve laws _ _ _ _ _ _ _ R v
      (hm_w_meta_env _ _ _ _ _ _ _ ML)) as MR.
    pose proof ML as [NM T I SR V U Safe O'].
    pose proof MR as [MK B J DR V' U' Safe' O''].
    assert (A' : forall x, In x (type_fv (type_subst d t)) -> x < k).
    { intros x X. apply type_subst_fv_spec in X as (y & Y & X).
      destruct (T y Y) as [YM YV]. exact (proj1 (J y ltac:(lia) YV x X)). }
    assert (B' : forall x, In x (type_fv b) -> x < k).
    { intros x X. exact (proj1 (B x X)). }
    set (mu := (k, u) :: eta).
    assert (Mu : hm_subst_fixes r mu).
    { apply w_cons_fixed; [|exact ER].
      intros x X. apply (proj1 (proj2 O'')), in_or_app. now left. }
    assert (Eq : type_subst mu (type_subst d t) =
        type_subst mu (TArrow b (TVar k))).
    { unfold mu. rewrite w_cons_old by exact A'. simpl.
      rewrite Nat.eqb_refl, (w_cons_old _ _ _ _ B').
      now rewrite <- EA, <- EB. }
    destruct (hm_w_solve_complete _ laws _ _ _ _ Mu Eq) as [w W].
    destruct (hm_w_solve_factor _ laws _ _ _ _ W _ Mu Eq)
      as [delta [Delta Factor]].
    exists (subst_compose w (subst_compose d s)),
      (type_subst w (TVar k)), (S k). split.
    + econstructor; eassumption.
    + exists delta. split; [exact Delta|]. split.
      * intros x X. rewrite (EF x X),
          <- (type_subst_compose (TVar x) w (subst_compose d s)).
        transitivity (type_subst mu (type_subst (subst_compose d s) (TVar x))).
        -- symmetry. unfold mu. apply w_cons_old.
           rewrite <- type_subst_compose. intros y Y.
           apply type_subst_fv_spec in Y as (z & Z & Y).
           eapply w_meta_image_below; [exact MR| |exact Y].
           assert (z < m).
           { eapply w_meta_image_below with (x := x); [exact ML|lia|exact Z]. }
           lia.
        -- rewrite (type_subst_compose
             (type_subst (subst_compose d s) (TVar x)) delta w).
           apply hm_decl_type_subst_values_ext. intros y Y.
           rewrite <- type_subst_compose. apply Factor.
      * specialize (Factor k). simpl in Factor.
        now rewrite Nat.eqb_refl in Factor.
  - inversion Typed as [| | | | |h' e' f' a b LT RT|]; subst.
    destruct (w_complete_seq solve laws _ _ Left Right r g h n v theta
        a b O Model Fixed LT RT)
      as (s & t & m & d & u' & k & L & R & delta & DF & F & A & B).
    exists (subst_compose d s), (TPair (type_subst d t) u'), k. split.
    + eapply HMW_Pair; eassumption.
    + exists delta. split; [exact DF|]. split; [exact F|].
      change (TPair a b =
        TPair (type_subst delta (type_subst d t)) (type_subst delta u')).
      now rewrite <- A, <- B.
  - inversion Typed as [| | | | | |h' e' f' a b RT BT]; subst.
    destruct (Rhs r g h n v theta a O Model Fixed RT)
      as (s & t & m & L & eta & ER & EF & EA).
    pose proof (hm_w_run_meta solve laws _ _ _ _ _ _ _ L v O) as Meta.
    pose proof Meta as [NM T I R V U Safe O'].
    assert (Model' : hm_w_model eta (env_subst s g) h).
    { eapply w_model_factor; eauto. intros x X. apply EF.
      exact (proj1 (proj1 O x X)). }
    destruct (Body r (Gen (env_subst s g) t :: env_subst s g)
      (Gen h a :: h) m (gen_vars (env_subst s g) t ++ v) eta u
      (w_ok_let _ _ _ _ _ O' T) (w_model_let _ _ _ _ _ Model' (eq_sym EA))
      ER BT) as (d & b & k & Run & delta & DF & F & B).
    exists (subst_compose d s), b, k. split.
    + eapply HMW_Let; eassumption.
    + exists delta. split; [exact DF|]. split; [|exact B].
      eapply w_factor_chain; [exact EF|exact F|].
      intros x X. eapply w_meta_image_below; [exact Meta|lia].
Qed.

(** ** Однозначность исполнения и факторизация любого результата *)

(** Запас и таблица подстановки однозначны, если однозначен шаг
    унификации. В частности, выбор сравнительной модели не меняет
    операционный результат. *)
Theorem hm_w_run_deterministic solve (laws : hm_w_solver_laws solve) :
  forall r g e n s t m, hm_w_run solve r g e n s t m ->
  forall d u k, hm_w_run solve r g e n d u k ->
  s = d /\ t = u /\ m = k.
Proof.
  intros r g e n s t m Run. induction Run; intros d' u' k' Other.
  - inversion Other as [g' n' x' s' At| | | | | |]; subst.
    rewrite H in At. inversion At; subst. auto.
  - inversion Other; subst. auto.
  - inversion Other; subst. auto.
  - inversion Other as [| | |g' n' e' s' b' m' B| | |]; subst.
    destruct (IHRun _ _ _ B) as [<- [<- <-]]. auto.
  - inversion Other as [| | | |g' n' f' a' s' t' m' d'' u'' k'' w' F A W
      | |]; subst.
    destruct (IHRun1 _ _ _ F) as [<- [<- <-]].
    destruct (IHRun2 _ _ _ A) as [<- [<- <-]].
    assert (w = w') by (eapply hm_w_solve_deterministic; eauto).
    now subst w'.
  - inversion Other as [| | | | |g' n' e' f' s' t' m' d'' u'' k'' L R|];
      subst.
    destruct (IHRun1 _ _ _ L) as [<- [<- <-]].
    destruct (IHRun2 _ _ _ R) as [<- [<- <-]]. auto.
  - inversion Other as [| | | | | |g' n' e' f' s' t' m' d'' u'' k'' L R];
      subst.
    destruct (IHRun1 _ _ _ L) as [<- [<- <-]].
    destruct (IHRun2 _ _ _ R) as [<- [<- <-]]. auto.
Qed.

(** Тот же контракт факторизации выполняется для любого успешного
    исполнения, а не только для свидетеля полноты. Остаток фиксирует
    жёсткие имена, а область факторизации модели — имена ниже входного
    счётчика, включая зарезервированные порты соседних подвыводов. *)
Theorem hm_w_run_factor solve (laws : hm_w_solver_laws solve) :
  forall r g e n s t m, hm_w_run solve r g e n s t m ->
  forall h v theta u,
    hm_w_ok r g v n -> hm_w_model theta g h -> hm_subst_fixes r theta ->
    hm_has_type h e u ->
    exists delta, hm_subst_fixes r delta /\ hm_w_factor_on n theta s delta /\
      u = type_subst delta t.
Proof.
  intros r g e n s t m Run h v theta u O Model Fixed Typed.
  destruct (hm_w_run_complete solve laws e r g h n v theta u
    O Model Fixed Typed) as (d & b & k & Other & delta & D & F & B).
  destruct (hm_w_run_deterministic solve laws _ _ _ _ _ _ _ Run
    _ _ _ Other) as [<- [<- <-]].
  exists delta. auto.
Qed.
