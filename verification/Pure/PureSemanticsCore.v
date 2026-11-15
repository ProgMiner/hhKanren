From Stdlib Require Import List Lia.
Import ListNotations.
Require Import Terms Kripke Pure.PureFormulas.

(** * Семантика Крипке формул

    Интерпретируем синтаксис [PureFormulas] в модели Крипке. Домен мира
    содержит допустимые значения; не следует путать его с синтаксической
    областью видимости переменных, которую уровни ограничивают при поиске.
    Списки встречающихся связанных имён определены в [Terms] и
    [PureFormulas]; ниже они используются для сравнения оценок переменных, а в
    [PureSearchSoundness] — для сопоставления оценок с лексическими
    окружениями. *)

Section Semantics.
  Context (M : kripke_model).

  (** Теперь определим истинность формул. Оценка истинности цели и программы следует
      их взаимному синтаксису: импликация и всеобщность проверяются во всех
      будущих мирах, свидетель существования берётся из текущей области,
      а равенство означает тождество элементов общего носителя. *)
  Fixpoint forces_goal {B} (w : world M) (rho : valuation M B)
      (g : goal B) : Prop :=
    (match g in goal B return valuation M B -> Prop with
    | GAtom p t => fun rho => predicate M p (eval M rho t) w
    | GEq t u => fun rho => eval M rho t = eval M rho u
    | GTrue => fun rho => True
    | GFalse => fun rho => False
    | GAnd g h => fun rho => forces_goal w rho g /\ forces_goal w rho h
    | GOr g h => fun rho => forces_goal w rho g \/ forces_goal w rho h
    | GExists g => fun rho => exists x,
        domain M w x /\ forces_goal w (extend M x rho) g
    | GForall g => fun rho => forall v x, future M w v -> domain M v x ->
                              forces_goal v (extend M x rho) g
    | GImplies d g => fun rho => forall v, future M w v ->
        forces_clause v rho d -> forces_goal v rho g
    end) rho
  (** Программные формулы интерпретируются вместе с целями: тело правила
      оценивается как цель, а голова — как атом предиката. *)
  with forces_clause {B} (w : world M) (rho : valuation M B)
      (d : clause B) : Prop :=
    (match d in clause B return valuation M B -> Prop with
    | DAtom p t => fun rho => predicate M p (eval M rho t) w
    | DImplies g p t => fun rho => forall v, future M w v ->
        forces_goal v rho g -> predicate M p (eval M rho t) v
    | DForall d => fun rho => forall v x, future M w v -> domain M v x ->
                              forces_clause v (extend M x rho) d
    | DAnd d e => fun rho => forces_clause w rho d /\ forces_clause w rho e
    end) rho.
End Semantics.

(** Истинность закрытого запроса во всех моделях Крипке, мирах и допустимых
    оценках. Константы и пара могут отождествляться; свободная алгебра не
    предполагается. *)
Definition valid_closed (g : goal Empty_set) : Prop :=
  forall (M : kripke_model) w (rho : valuation M Empty_set),
    valuation_in M w rho -> forces_goal M w rho g.

Section EigenUpdates.
  Context (M : kripke_model).

  (** Обновление меняет только значение указанной eigen-переменной. *)
  Definition update_eigen {B} (rho : valuation M B) z a : valuation M B :=
    {| logical_value := logical_value M rho;
       eigen_value := fun x => if variable_eq_dec x z then a
                               else eigen_value M rho x;
       bound_value := bound_value M rho |}.

  (** Обновлённая eigen-переменная получает выбранное значение. *)
  Lemma update_eigen_at : forall B (rho : valuation M B) z a,
      eigen_value M (update_eigen rho z a) z = a.
  Proof.
    intros; simpl; destruct (variable_eq_dec z z); congruence.
  Qed.

  (** В будущем мире обновлённая оценка допустима, если новое значение
      принадлежит его домену. *)
  Lemma update_eigen_admissible : forall B w v (rho : valuation M B) z a,
      future M w v -> valuation_in M w rho -> domain M v a ->
      valuation_in M v (update_eigen rho z a).
  Proof.
    intros B w v rho z a F V D.
    destruct (valuation_in_future M B w v rho F V) as [L [E T]].
    repeat split; simpl; auto.
    intro x; destruct (variable_eq_dec x z); auto.
  Qed.

  (** Обновление eigen-переменной уровня выше k не меняет значение терма,
      ограниченного уровнем k. *)
  Lemma scoped_eigen_update : forall B (rho : valuation M B) t k z a,
      scoped_term k t -> k < snd z ->
      eval_runtime M (update_eigen rho z a) t = eval_runtime M rho t.
  Proof.
    intros B rho t; induction t as [x|x|x|c|p IH q IH'];
      intros k z a S K; simpl in *; try reflexivity.
    - change ((if variable_eq_dec x z then a else eigen_value M rho x) =
        eigen_value M rho x).
      destruct (variable_eq_dec x z); [subst; simpl in S; lia|reflexivity].
    - destruct S.
      change (pair M (eval_runtime M (update_eigen rho z a) p)
        (eval_runtime M (update_eigen rho z a) q) =
        pair M (eval_runtime M rho p) (eval_runtime M rho q)).
      now rewrite (IH k z a), (IH' k z a).
  Qed.
End EigenUpdates.

Section Properties.
  Context (M : kripke_model).

  (** Истинность сохраняется в будущем для любых оценок переменных, даже вне текущей
      области. Взаимная индукция использует монотонность предикатов и областей
      и транзитивность отношения будущего. *)
  Theorem forcing_persistence :
    (forall B (g : goal B) w (rho : valuation M B) v,
       future M w v ->
       forces_goal M w rho g -> forces_goal M v rho g) /\
    (forall B (d : clause B) w (rho : valuation M B) v,
       future M w v ->
       forces_clause M w rho d -> forces_clause M v rho d).
  Proof.
    apply formula_mutual_ind; cbn [forces_goal forces_clause].
    - intros; eapply predicate_future; eauto.
    - auto.
    - auto.
    - auto.
    - intros B g Ig h Ih w rho v R [G H]; split; eauto.
    - intros B g Ig h Ih w rho v R [G|H]; [left|right]; eauto.
    - intros B g Ig w rho v R [x [D G]]. exists x; split.
      + eapply domain_future; eauto.
      + eapply Ig; eauto.
    - intros B g Ig w rho v R H u x S D. eapply H;
        [eapply future_trans; eauto|exact D].
    - intros B d Id g Ig w rho v R H u S D. eapply H;
        [eapply future_trans; eauto|exact D].
    - intros; eapply predicate_future; eauto.
    - intros B g Ig p t w rho v R H u S G. eapply H;
        [eapply future_trans; eauto|exact G].
    - intros B d Id w rho v R H u x S D. eapply H;
        [eapply future_trans; eauto|exact D].
    - intros B d Id e Ie w rho v R [D E]; split; eauto.
  Qed.

  (** Импликацию цели можно применить в текущем мире: он является собственным
      будущим благодаря рефлексивности. *)
  Lemma forces_implies_elim : forall B w (rho : valuation M B) d g,
      forces_goal M w rho (GImplies d g) ->
      forces_clause M w rho d -> forces_goal M w rho g.
  Proof. intros B w rho d g H D; apply H; auto using future_refl. Qed.

  (** Программное правило и его тело дают головной атом в текущем мире;
      достаточно применить правило к рефлексивному будущему. *)
  Lemma forces_clause_elim : forall B w (rho : valuation M B) g p t,
      forces_clause M w rho (DImplies g p t) ->
      forces_goal M w rho g -> forces_goal M w rho (GAtom p t).
  Proof. intros B w rho g p t H G; apply H; auto using future_refl. Qed.

  (** Всеобщую цель можно специализировать элементом текущей области,
      выбрав текущий мир как будущее. *)
  Lemma forces_forall_goal_elim : forall B w (rho : valuation M B) g x,
      forces_goal M w rho (GForall g) -> domain M w x ->
      forces_goal M w (extend M x rho) g.
  Proof. intros B w rho g x H D; apply H; auto using future_refl. Qed.

  (** Аналогичная специализация применима к всеобщей программной формуле; используется
      рефлексивность будущего и принадлежность элемента области. *)
  Lemma forces_forall_clause_elim : forall B w (rho : valuation M B) d x,
      forces_clause M w rho (DForall d) -> domain M w x ->
      forces_clause M w (extend M x rho) d.
  Proof. intros B w rho d x H D; apply H; auto using future_refl. Qed.

  (** При допустимой оценке значение терма лежит в текущей области, поэтому
      им можно специализировать всеобщую программную формулу. *)
  Lemma forces_forall_clause_term : forall B w (rho : valuation M B) d t,
      valuation_in M w rho -> forces_clause M w rho (DForall d) ->
      forces_clause M w (extend M (eval M rho t) rho) d.
  Proof.
    intros B w rho d t V H; apply forces_forall_clause_elim;
      auto using eval_in_domain.
  Qed.

  (** При допустимой оценке значение терма служит свидетелем существования;
      его принадлежность области следует из допустимости оценки. *)
  Lemma forces_exists_term : forall B w (rho : valuation M B) g t,
      valuation_in M w rho ->
      forces_goal M w (extend M (eval M rho t) rho) g ->
      forces_goal M w rho (GExists g).
  Proof.
    intros B w rho g t V H; simpl; exists (eval M rho t); split;
      auto using eval_in_domain.
  Qed.
End Properties.
