From Stdlib Require Import List.
Require Import Terms Kripke Pure.PureFormulas Pure.PureSemanticsCore.

(** * Компиляция условия в чистую программную формулу

    Под квантором старые связанные имена отображаются через [Some]; новое
    имя [None] при этом не захватывает переменные исходного условия. *)

(** Поднятие отображения связанных имён под один квантор. *)
Definition guard_lift {B C} (f : B -> C) (x : option B) : option C :=
  match x with None => None | Some b => Some (f b) end.

(** Переименование только связанных имён терма. *)
Fixpoint guard_rename_term {B C} (f : B -> C) (t : term B) : term C :=
  match t with
  | LVar x => LVar x
  | EVar x => EVar x
  | BVar b => BVar (f b)
  | Cst n => Cst n
  | Con t u => Con (guard_rename_term f t) (guard_rename_term f u)
  end.

(** Переименование связанных имён цели с учётом вложенных кванторов. *)
Fixpoint guard_rename_goal {B C} (f : B -> C) (g : goal B) : goal C :=
  (match g in goal B return (B -> C) -> goal C with
  | GAtom p t => fun f => GAtom p (guard_rename_term f t)
  | GEq t u => fun f => GEq (guard_rename_term f t) (guard_rename_term f u)
  | GTrue => fun _ => GTrue
  | GFalse => fun _ => GFalse
  | GAnd g h => fun f => GAnd (guard_rename_goal f g) (guard_rename_goal f h)
  | GOr g h => fun f => GOr (guard_rename_goal f g) (guard_rename_goal f h)
  | GExists g => fun f => GExists (guard_rename_goal (guard_lift f) g)
  | GForall g => fun f => GForall (guard_rename_goal (guard_lift f) g)
  | GImplies d g => fun f => GImplies (guard_rename_clause f d)
                                (guard_rename_goal f g)
  end) f
(** Переименование связанных имён программной формулы. *)
with guard_rename_clause {B C} (f : B -> C) (d : clause B) : clause C :=
  (match d in clause B return (B -> C) -> clause C with
  | DAtom p t => fun f => DAtom p (guard_rename_term f t)
  | DImplies g p t => fun f => DImplies (guard_rename_goal f g) p
                                    (guard_rename_term f t)
  | DForall d => fun f => DForall (guard_rename_clause (guard_lift f) d)
  | DAnd d e => fun f => DAnd (guard_rename_clause f d) (guard_rename_clause f e)
  end) f.

(** Охрана добавляет условие ко всем атомарным головам программной формулы:
    у факта оно становится телом, у правила соединяется с прежним телом.
    Конъюнкция обходится по частям, а под квантором условие переименовывается,
    чтобы новое связанное имя не захватило старые. *)
Fixpoint pure_guard {B} (a : goal B) (d : clause B) : clause B :=
  (match d in clause B return goal B -> clause B with
  | DAtom p t => fun a => DImplies a p t
  | DImplies b p t => fun a => DImplies (GAnd a b) p t
  | DForall body => fun a => DForall (pure_guard (guard_rename_goal Some a) body)
  | DAnd d e => fun a => DAnd (pure_guard a d) (pure_guard a e)
  end) a.

(** Переименование связанных имён сохраняет корректность терма. *)
Lemma guard_rename_term_wf : forall B C (t : term B) (f : B -> C) n l,
    formula_term_wf n l (guard_rename_term f t) <-> formula_term_wf n l t.
Proof.
  intros B C t; induction t; simpl; intros; try tauto.
  now rewrite IHt1, IHt2.
Qed.

(** Корректность цели и программы не зависит от имён связанных переменных. *)
Lemma guard_rename_formulas_wf :
  (forall B (g : goal B) C (f : B -> C) n l,
      goal_wf n l (guard_rename_goal f g) <-> goal_wf n l g) /\
  (forall B (d : clause B) C (f : B -> C) n l,
      clause_wf n l (guard_rename_clause f d) <-> clause_wf n l d).
Proof.
  apply formula_mutual_ind; cbn [guard_rename_goal guard_rename_clause
    goal_wf clause_wf]; intros; try tauto;
    repeat rewrite guard_rename_term_wf; firstorder.
  all: first [solve [eapply H; eassumption] |
              solve [eapply H0; eassumption]].
Qed.

(** Согласованность оценок для переименования связанных имён: свободные
    компоненты совпадают, а значения связанных имён согласованы через [f]. *)
Definition guard_rename_agree (M : kripke_model) {B C} (f : B -> C)
    (rho : valuation M B) (sigma : valuation M C) : Prop :=
  (forall x, logical_value M sigma x = logical_value M rho x) /\
  (forall x, eigen_value M sigma x = eigen_value M rho x) /\
  (forall b, bound_value M sigma (f b) = bound_value M rho b).

(** Добавление одного значения новой связанной переменной сохраняет
    согласованность: прежние имена проходят под [Some], новое имя
    получает общее значение [x] с обеих сторон. *)
Lemma guard_rename_agree_extend : forall (M : kripke_model) B C (f : B -> C)
    (x : individual M) (rho : valuation M B) (sigma : valuation M C),
    guard_rename_agree M f rho sigma ->
    guard_rename_agree M (guard_lift f) (extend M x rho) (extend M x sigma).
Proof.
  intros M B C f x rho sigma [L [E B']]; split; [|split].
  - intros x0; simpl; exact (L x0).
  - intros x0; simpl; exact (E x0).
  - intros [b|]; simpl; [exact (B' b)|reflexivity].
Qed.

(** Оценка [extend x rho] согласована с [rho] для поднятия [Some]: новое
    связанное имя получает значение [x], а значения прежних имён совпадают
    по определению расширения оценки. *)
Lemma guard_rename_agree_some : forall (M : kripke_model) B
    (x : individual M) (rho : valuation M B),
    guard_rename_agree M (@Some B) rho (extend M x rho).
Proof.
  intros M B x rho; split; [|split]; intros; reflexivity.
Qed.

(** При согласованных оценках переименование связанных имён не меняет
    значения терма: на связанных листьях значения совпадают по определению
    согласованности, свободные переменные совпадают по условию. *)
Lemma guard_rename_term_eval : forall (M : kripke_model) B C (f : B -> C)
    (t : term B) (rho : valuation M B) (sigma : valuation M C),
    guard_rename_agree M f rho sigma ->
    eval M sigma (guard_rename_term f t) = eval M rho t.
Proof.
  intros M B C f t rho sigma [L [E B']]; induction t; simpl; auto.
  now rewrite IHt1, IHt2.
Qed.

(** Переименование связанных имён не меняет истинности цели и программной
    формулы при согласованных оценках. Доказательство — взаимная индукция;
    под каждым квантором согласованность восстанавливается для поднятого
    отображения и расширенных оценок. *)
Lemma guard_rename_formulas_semantics (M : kripke_model) :
  (forall B (g : goal B) C (f : B -> C) (rho : valuation M B)
      (sigma : valuation M C),
      guard_rename_agree M f rho sigma ->
      forall w, forces_goal M w sigma (guard_rename_goal f g) <->
                forces_goal M w rho g) /\
  (forall B (d : clause B) C (f : B -> C) (rho : valuation M B)
      (sigma : valuation M C),
      guard_rename_agree M f rho sigma ->
      forall w, forces_clause M w sigma (guard_rename_clause f d) <->
                forces_clause M w rho d).
Proof.
  apply formula_mutual_ind;
    cbn [guard_rename_goal guard_rename_clause forces_goal forces_clause].
  - intros B p t C f rho sigma AG w.
    rewrite (guard_rename_term_eval M B C f t rho sigma AG); reflexivity.
  - intros B t u C f rho sigma AG w.
    rewrite !(guard_rename_term_eval M B C f _ rho sigma AG); reflexivity.
  - reflexivity.
  - reflexivity.
  - intros B g H g0 H0 C f rho sigma AG w; split.
    + intros [G1 G2]; split.
      * exact (proj1 (H C f rho sigma AG w) G1).
      * exact (proj1 (H0 C f rho sigma AG w) G2).
    + intros [G1 G2]; split.
      * exact (proj2 (H C f rho sigma AG w) G1).
      * exact (proj2 (H0 C f rho sigma AG w) G2).
  - intros B g H g0 H0 C f rho sigma AG w; split.
    + intros [G1|G2]; [left|right].
      * exact (proj1 (H C f rho sigma AG w) G1).
      * exact (proj1 (H0 C f rho sigma AG w) G2).
    + intros [G1|G2]; [left|right].
      * exact (proj2 (H C f rho sigma AG w) G1).
      * exact (proj2 (H0 C f rho sigma AG w) G2).
  - intros B g H C f rho sigma AG w; split.
    + intros [x [Dx G]]; exists x; split; [exact Dx|].
      exact (proj1 (H (option C) (guard_lift f) (extend M x rho)
        (extend M x sigma) (guard_rename_agree_extend M B C f x rho sigma AG)
        w) G).
    + intros [x [Dx G]]; exists x; split; [exact Dx|].
      exact (proj2 (H (option C) (guard_lift f) (extend M x rho)
        (extend M x sigma) (guard_rename_agree_extend M B C f x rho sigma AG)
        w) G).
  - intros B g H C f rho sigma AG w; split.
    + intros H' v x R Dx.
      exact (proj1 (H (option C) (guard_lift f) (extend M x rho)
        (extend M x sigma) (guard_rename_agree_extend M B C f x rho sigma AG)
        v) (H' v x R Dx)).
    + intros H' v x R Dx.
      exact (proj2 (H (option C) (guard_lift f) (extend M x rho)
        (extend M x sigma) (guard_rename_agree_extend M B C f x rho sigma AG)
        v) (H' v x R Dx)).
  - intros B c H g H0 C f rho sigma AG w; split; intros H' v R D.
    + exact (proj1 (H0 C f rho sigma AG v)
        (H' v R (proj2 (H C f rho sigma AG v) D))).
    + exact (proj2 (H0 C f rho sigma AG v)
        (H' v R (proj1 (H C f rho sigma AG v) D))).
  - intros B p t C f rho sigma AG w.
    rewrite (guard_rename_term_eval M B C f t rho sigma AG); reflexivity.
  - intros B g H p t C f rho sigma AG w.
    rewrite (guard_rename_term_eval M B C f t rho sigma AG); split;
      intros H' v R G.
    + exact (H' v R (proj2 (H C f rho sigma AG v) G)).
    + exact (H' v R (proj1 (H C f rho sigma AG v) G)).
  - intros B d H C f rho sigma AG w; split.
    + intros H' v x R Dx.
      exact (proj1 (H (option C) (guard_lift f) (extend M x rho)
        (extend M x sigma) (guard_rename_agree_extend M B C f x rho sigma AG)
        v) (H' v x R Dx)).
    + intros H' v x R Dx.
      exact (proj2 (H (option C) (guard_lift f) (extend M x rho)
        (extend M x sigma) (guard_rename_agree_extend M B C f x rho sigma AG)
        v) (H' v x R Dx)).
  - intros B d H d0 H0 C f rho sigma AG w; split.
    + intros [D1 D2]; split.
      * exact (proj1 (H C f rho sigma AG w) D1).
      * exact (proj1 (H0 C f rho sigma AG w) D2).
    + intros [D1 D2]; split.
      * exact (proj2 (H C f rho sigma AG w) D1).
      * exact (proj2 (H0 C f rho sigma AG w) D2).
Qed.

(** Частный случай для поднятия [Some]: истинность переименованной цели
    при расширенной оценке совпадает с истинностью исходной цели. *)
Lemma guard_rename_goal_some_semantics : forall (M : kripke_model) B
    (a : goal B) (x : individual M) (rho : valuation M B) w,
    forces_goal M w (extend M x rho) (guard_rename_goal Some a) <->
    forces_goal M w rho a.
Proof.
  intros M B a x rho w.
  apply (proj1 (guard_rename_formulas_semantics M) B a (option B) (@Some B)
    rho (extend M x rho)).
  apply guard_rename_agree_some.
Qed.

(** Если условие и исходная программная формула корректны, результат тоже
    корректен. Индукция по формуле использует сохранение корректности при
    переименовании под квантором. *)
Theorem pure_guard_wf : forall B (d : clause B) (a : goal B) n l,
    goal_wf n l a -> clause_wf n l d -> clause_wf n l (pure_guard a d).
Proof.
  intros B d; induction d; intros a nn ll A D; simpl in *; try tauto.
  - apply IHd; auto. apply (proj2 (proj1 guard_rename_formulas_wf
      _ a _ (@Some B) nn ll)); exact A.
  - destruct D; split; auto.
Qed.



(** Семантика результата совпадает с интуиционистской импликацией из условия
    в исходную программную формулу во всех будущих мирах, для произвольной
    оценки. Индукция по формуле использует устойчивость истинности и рост
    областей в кванторном случае. Это закон охраны, а не теорема о поиске. *)
Theorem pure_guard_semantics : forall (M : kripke_model) B (d : clause B)
    (a : goal B) w (rho : valuation M B),
    forces_clause M w rho (pure_guard a d) <->
    (forall v, future M w v -> forces_goal M v rho a ->
       forces_clause M v rho d).
Proof.
  intros M B d; induction d; intros a w rho; cbn [pure_guard forces_clause].
  - tauto.
  - split.
    + intros H v R A u S G. apply (H u); auto.
      * eapply future_trans; eauto.
      * split; auto. eapply (proj1 (forcing_persistence M)); eauto.
    + intros H v R [A G]. apply (H v R A v); auto using future_refl.
  - (* [DForall]: внутреннее охраняющее условие читается через поднятие
       [Some]; внешний квантор слева инстанцируется миром [u] из цели,
       посылка переносится в [u] монотонностью истинности, а принадлежность
       области — монотонностью растущих доменов. *)
    split.
    + intros H v R A u x S Dx.
      apply (proj1 (IHd (guard_rename_goal Some a) u (extend M x rho))
              (H u x (future_trans M w v u R S) Dx) u (future_refl M u)).
      exact (proj2 (guard_rename_goal_some_semantics M B a x rho u)
              (proj1 (forcing_persistence M) B a v rho u S A)).
    + intros H v x R Dx.
      apply (proj2 (IHd (guard_rename_goal Some a) v (extend M x rho))).
      intros u0 S0 A0.
      apply (H u0 (future_trans M w v u0 R S0)).
      * exact (proj1 (guard_rename_goal_some_semantics M B a x rho u0) A0).
      * exact (future_refl M u0).
      * exact (domain_future M v u0 x S0 Dx).
  - rewrite IHd1, IHd2. split.
    + intros [H K] v R A; split; auto.
    + intros H; split; intros v R A; specialize (H v R A); tauto.
Qed.
