From Stdlib Require Import List Arith Lia Bool.
Import ListNotations.
Require Import Terms Kripke Pure.PureFormulas Pure.PureSemantics
  Pure.Uniform.PureUniform.
Require Export Pure.Herbrand.PureHerbrandModel.

(** * Канонические оценки

    Для отражения нужно связать семантическое вычисление с раскрытием
    синтаксического окружения. Корневая оценка интерпретирует доступные
    eigen-переменные ими самими, а остальные имена — доступной константой.
    При переходе в будущее оценку переменных можно канонизировать, не меняя
    истинность формул, корректных в исходном мире.

    В данном мире допустимые eigen-переменные обозначают себя, а недоступные
    имена и все логические переменные получают фиксированную константу. *)
Definition herbrand_root_valuation (w : herbrand_world) :
    valuation herbrand_model Empty_set :=
  @Build_valuation herbrand_model Empty_set
     (fun _ => HConst 0)
     (fun x =>
       if (fst x <? hw_bound w) && (snd x <=? hw_level w)
       then HParam x else HConst 0)
     (fun x : Empty_set => match x with end).

(** Оценка допустима для всех переменных, включая недоступные eigen-переменные. *)
Lemma herbrand_root_valuation_in : forall w,
    valuation_in herbrand_model w (herbrand_root_valuation w).
Proof.
  intros w; unfold valuation_in; split.
  - intros; apply herbrand_constant_in.
  - split.
    + intros [i l]; simpl.
      destruct (i <? hw_bound w) eqn:I;
        destruct (l <=? hw_level w) eqn:L; simpl;
        try apply herbrand_constant_in.
      apply Nat.ltb_lt in I; apply Nat.leb_le in L.
      split; [unfold ids_below; simpl; intros j [<-|[]]; exact I|exact L].
    + intros [].
Qed.

(** На допустимых eigen-переменных оценка буквально тождественна; нужны как
    граница идентификаторов, так и ограничение уровня. *)
Lemma herbrand_root_eigen_identity : forall w x,
    fst x < hw_bound w -> snd x <= hw_level w ->
    eigen_value herbrand_model (herbrand_root_valuation w) x = HParam x.
Proof.
  intros w [i l] I L; simpl in *.
  apply Nat.ltb_lt in I; apply Nat.leb_le in L.
  now rewrite I, L.
Qed.

(** На допустимом терме Эрбрана вычисление по корневой оценке возвращает
    исходный элемент: ограничение [ids_below] дополняется областью уровней. *)
Lemma herbrand_root_eval_runtime : forall w t,
    herbrand_domain w t ->
    eval_runtime herbrand_model (herbrand_root_valuation w)
      (herbrand_runtime t) = t.
Proof.
  intros w t; induction t as [c|[i l]|a IH b IH']; intros [I S]; simpl in *.
  - reflexivity.
  - apply herbrand_root_eigen_identity.
    + unfold ids_below in I; apply I; simpl; auto.
    + exact S.
  - apply ids_below_pair in I as [A B]; destruct S as [C D].
    change (HPair (eval_runtime herbrand_model (herbrand_root_valuation w)
      (herbrand_runtime a)) (eval_runtime herbrand_model
      (herbrand_root_valuation w) (herbrand_runtime b)) = HPair a b).
    now rewrite (IH (conj A C)), (IH' (conj B D)).
Qed.

(** Вложение свободной алгебры в синтаксические runtime-термы инъективно:
    разные конструкторы и разные eigen-переменные не отождествляются. *)
Lemma herbrand_runtime_injective : forall a b,
    herbrand_runtime a = herbrand_runtime b -> a = b.
Proof.
  induction a as [c|x|a IH b IH']; intros t E;
    destruct t; simpl in E; try discriminate; inversion E; subst;
    try reflexivity.
  f_equal; eauto.
Qed.

(** Вычисление вложенного терма возвращает его при тождественной оценке
    eigen-переменных; значения логических и связанных переменных не используются. *)
Lemma herbrand_eval_runtime : forall B (rho : valuation herbrand_model B) t,
    (forall x, eigen_value herbrand_model rho x = HParam x) ->
    eval_runtime herbrand_model rho (herbrand_runtime t) = t.
Proof.
  intros B rho t E; induction t as [c|x|a IH b IH'];
    cbn [eval_runtime runtime_valuation eval herbrand_runtime herbrand_model]
      in *; auto.
  - change (eigen_value herbrand_model rho x = HParam x). apply E.
  - change (HPair (eval_runtime herbrand_model rho (herbrand_runtime a))
        (eval_runtime herbrand_model rho (herbrand_runtime b)) = HPair a b).
    now rewrite IH, IH'.
Qed.

(** При согласовании eigen-переменных и связанных переменных семантическое
    вычисление совпадает с раскрытием после вложения в runtime-терм. *)
Lemma herbrand_eval_instantiate : forall B (t : term B)
    (e : B -> herbrand_term) (rho : valuation herbrand_model B),
    (forall x, eigen_value herbrand_model rho x = HParam x) ->
    (forall x, bound_value herbrand_model rho x = e x) ->
    herbrand_no_logical t ->
    herbrand_runtime (eval herbrand_model rho t) =
      instantiate (fun x => herbrand_runtime (e x)) t.
Proof.
  intros B t; induction t as [x|x|x|c|a IH b IH'];
    intros e rho E V G; simpl in G; try contradiction.
  - cbn [eval instantiate]. now rewrite E.
  - cbn [eval instantiate]. now rewrite V.
  - reflexivity.
  - destruct G as [A B0].
    change (Con (herbrand_runtime (eval herbrand_model rho a))
      (herbrand_runtime (eval herbrand_model rho b)) =
      Con (instantiate (fun x => herbrand_runtime (e x)) a)
        (instantiate (fun x => herbrand_runtime (e x)) b)).
    now rewrite (IH e rho E V A), (IH' e rho E V B0).
Qed.

(** Вложение терма Эрбрана не содержит логических имён. *)
Lemma herbrand_runtime_no_logical : forall t,
    herbrand_no_logical (herbrand_runtime t).
Proof. induction t; simpl; auto. Qed.

(** Каждый runtime-терм без логических имён представим термом Эрбрана.
    Выбор представителя конструктивен и не требует разрешимости равенства. *)
Lemma herbrand_no_logical_representable : forall t : runtime_term,
    herbrand_no_logical t -> exists h, herbrand_runtime h = t.
Proof.
  induction t as [x|x|x|c|a IH b IH']; simpl; intros H.
  - contradiction.
  - exists (HParam x); reflexivity.
  - destruct x.
  - exists (HConst c); reflexivity.
  - destruct H as [A B]. destruct (IH A) as [ha Ha].
    destruct (IH' B) as [hb Hb].
    exists (HPair ha hb); simpl; now rewrite Ha, Hb.
Qed.

(** Допустимый свидетель после подстановки представим элементом области
    того же мира. Это локальный факт о свидетелях, а не нормализация вывода. *)
Lemma herbrand_ground_witness : forall w t,
    proof_term (hw_bound w) (hw_level w) t ->
    exists h, herbrand_runtime h = herbrand_ground_term t /\
              herbrand_domain w h.
Proof.
  intros w t W.
  destruct (herbrand_no_logical_representable (herbrand_ground_term t)
    (herbrand_ground_no_logical _ t)) as [h H].
  exists h; split; [exact H|]. unfold herbrand_domain.
  rewrite H. now apply herbrand_ground_proof_term.
Qed.

(** Контекст всякого будущего мира остаётся ground по определению мира. *)
Lemma herbrand_ground_context_future : forall w v,
    herbrand_future w v -> herbrand_ground_context (hw_context v).
Proof. intros w v _; apply hw_context_ground. Qed.

(** Оценка интерпретирует доступные eigen-переменные буквально и согласована с
    лексическим окружением; за пределами сигнатуры оценка произвольна. *)
Definition herbrand_valuation_matches {B} (w : herbrand_world)
    (e : environment B) (rho : valuation herbrand_model B) : Prop :=
  (forall x, fst x < hw_bound w -> snd x <= hw_level w ->
    eigen_value herbrand_model rho x = HParam x) /\
  (forall x, herbrand_runtime (bound_value herbrand_model rho x) = e x).

(** В корректном ground-терме значение совпадает с раскрытием окружения:
    тождественность оценки нужна только на допустимых eigen-переменных. *)
Lemma herbrand_eval_ground_matches : forall B (t : term B) w
    (e : environment B) (rho : valuation herbrand_model B),
    formula_term_wf (hw_bound w) (hw_level w) t ->
    herbrand_no_logical t -> herbrand_valuation_matches w e rho ->
    herbrand_runtime (eval herbrand_model rho t) = instantiate e t.
Proof.
  intros B t; induction t as [x|x|x|c|a IH b IH'];
    intros w e rho W G [E V]; simpl in G; try contradiction.
  - simpl in W. cbn [eval instantiate]. now rewrite E by tauto.
  - cbn [eval instantiate]. apply V.
  - reflexivity.
  - simpl in W. destruct W as [Wa Wb], G as [Ga Gb].
    change (Con (herbrand_runtime (eval herbrand_model rho a))
      (herbrand_runtime (eval herbrand_model rho b)) =
      Con (instantiate e a) (instantiate e b)).
    rewrite (IH w e rho Wa Ga (conj E V)),
      (IH' w e rho Wb Gb (conj E V)). reflexivity.
Qed.

(** В новом мире разрешённые eigen-переменные интерпретируются буквально,
    остальные — константой; логические и связанные значения не меняются. *)
Definition herbrand_canonical_valuation {B} (v : herbrand_world)
    (rho : valuation herbrand_model B) : valuation herbrand_model B :=
  {| logical_value := logical_value herbrand_model rho;
     eigen_value := fun x =>
       if (fst x <? hw_bound v) && (snd x <=? hw_level v)
       then HParam x else HConst 0;
     bound_value := bound_value herbrand_model rho |}.

(** Каноническая оценка допустима в будущем мире и согласована с тем же
    окружением; допустимость старых значений переносится монотонностью. *)
Lemma herbrand_canonical_valuation_properties : forall B w v
    (e : environment B) (rho : valuation herbrand_model B),
    herbrand_future w v -> valuation_in herbrand_model w rho ->
    herbrand_valuation_matches w e rho ->
    valuation_in herbrand_model v (herbrand_canonical_valuation v rho) /\
    herbrand_valuation_matches v e (herbrand_canonical_valuation v rho).
Proof.
  intros B w v e rho F VI [E V].
  pose proof (valuation_in_future herbrand_model B w v rho F VI) as [L [I R]].
  split.
  - split; [exact L|]. split; [|exact R]. intros x.
    change (herbrand_domain v
      (if (fst x <? hw_bound v) && (snd x <=? hw_level v)
       then HParam x else HConst 0)).
    destruct ((fst x <? hw_bound v) && (snd x <=? hw_level v)) eqn:A.
    + apply andb_true_iff in A as [A D].
      apply Nat.ltb_lt in A. apply Nat.leb_le in D.
      unfold herbrand_domain, proof_term; simpl.
      split; [unfold ids_below; simpl; intros i [<-|[]]; exact A|exact D].
    + apply herbrand_constant_in.
  - split.
    + intros x A D. simpl.
      assert ((fst x <? hw_bound v) = true) as X by (apply Nat.ltb_lt; exact A).
      assert ((snd x <=? hw_level v) = true) as Y by (apply Nat.leb_le; exact D).
      now rewrite X, Y.
    + exact V.
Qed.

(** На свободных именах корректного терма канонизация будущего мира
    совпадает с исходной оценкой, согласованной со старой сигнатурой. *)
Lemma herbrand_canonical_term_agrees : forall B (t : term B) C w v
    (e : environment C) (rho : valuation herbrand_model C),
    herbrand_future w v -> herbrand_valuation_matches w e rho ->
    formula_term_wf (hw_bound w) (hw_level w) t ->
    term_free_agrees herbrand_model rho (herbrand_canonical_valuation v rho) t.
Proof.
  intros B t; induction t as [x|x|b|k|t IHt1 u IHt2];
    intros C w v e rho [N [L F]] [E V] W;
    simpl in *; try exact I; try reflexivity.
  - rewrite E by tauto.
    assert ((fst x <? hw_bound v) = true) as X by
      (apply Nat.ltb_lt; lia).
    assert ((snd x <=? hw_level v) = true) as Y by
      (apply Nat.leb_le; lia).
    now rewrite X, Y.
  - destruct W as [W1 W2]; split.
    + exact (IHt1 C w v e rho (conj N (conj L F)) (conj E V) W1).
    + exact (IHt2 C w v e rho (conj N (conj L F)) (conj E V) W2).
Qed.

(** Согласие на свободных именах одновременно переносится на корректные
    цели и программные формулы; связанные значения канонизация не изменяет. *)
Lemma herbrand_canonical_formulas_agree :
  (forall B (g : goal B) C w v (e : environment C)
      (rho : valuation herbrand_model C),
    herbrand_future w v -> herbrand_valuation_matches w e rho ->
    goal_wf (hw_bound w) (hw_level w) g ->
    goal_free_agrees herbrand_model rho (herbrand_canonical_valuation v rho) g) /\
  (forall B (c : clause B) C w v (e : environment C)
      (rho : valuation herbrand_model C),
    herbrand_future w v -> herbrand_valuation_matches w e rho ->
    clause_wf (hw_bound w) (hw_level w) c ->
    clause_free_agrees herbrand_model rho
      (herbrand_canonical_valuation v rho) c).
Proof.
  apply formula_mutual_ind; simpl; intros;
    intuition eauto using herbrand_canonical_term_agrees.
Qed.

(** Для корректных формул истинность не зависит от замены оценки переменных
    канонической: свободные имена совпадают, связанные значения неизменны. *)
Lemma herbrand_canonical_forcing :
  (forall B (g : goal B) w v (e : environment B)
      (rho : valuation herbrand_model B),
    herbrand_future w v -> herbrand_valuation_matches w e rho ->
    goal_wf (hw_bound w) (hw_level w) g ->
    (forces_goal herbrand_model v rho g <->
     forces_goal herbrand_model v (herbrand_canonical_valuation v rho) g)) /\
  (forall B (c : clause B) w v (e : environment B)
      (rho : valuation herbrand_model B),
    herbrand_future w v -> herbrand_valuation_matches w e rho ->
    clause_wf (hw_bound w) (hw_level w) c ->
    (forces_clause herbrand_model v rho c <->
     forces_clause herbrand_model v (herbrand_canonical_valuation v rho) c)).
Proof.
  split; intros B f w v e rho F M W.
  - apply (proj1 (binder_support_semantics herbrand_model));
      [exact (proj1 herbrand_canonical_formulas_agree B f B w v e rho F M W)
      |intros; reflexivity].
  - apply (proj2 (binder_support_semantics herbrand_model));
      [exact (proj2 herbrand_canonical_formulas_agree B f B w v e rho F M W)
      |intros; reflexivity].
Qed.
