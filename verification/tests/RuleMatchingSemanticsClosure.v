Require Import tests.RuleForwardSoundCandidates.
From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Kripke
  Substitution.Substitution Substitution.SubstitutionNormal
  Pure.PureFormulas Pure.PureSemantics
  Rule.RuleFormulas Rule.RuleTranslation Rule.Preparation.RulePreparationDerive
  Rule.Preparation.RulePreparationForwardSound.

Module RF := RuleFormulas.
Module RT := RuleTranslation.
Module RD := RulePreparationDerive.

(** * Контрпример к [close_many_bridge]

    В [RuleForwardSoundCandidates] семантика замыкания производной программной формулы
    ([close_many_bridge]) сформулирована как гипотеза, призванная оправдать
    замыкание [∀X′∀Y]. Здесь показывается, что в ВИДЕ, ЗАПИСАННОМ ТАМ, она
    ЛОЖНА: квантор в заключении пробегает элементы областей БУДУЩИХ миров, а
    гипотеза говорит только о значениях в текущем мире. В модели Крипке с
    растущей областью (мир [CW0] с областью [{0}], будущий мир [CW1] с
    областью [nat]) замыкание одной переменной требует истинности атома на
    значении [1], о котором гипотеза ничего не говорит.

    Это не опровергает саму идею замыкания и не устанавливает общую
    теорему для моделей с постоянной областью. Контрпример показывает:
    [close_many_bridge] в текущей
    формулировке НЕ является достаточным основанием для
    [derive_forward_sound_fixed], и называть последний доказанным нельзя.

    Все вычисления — по определению; аксиом нет. *)

(** ** Двухмировая модель с растущей областью *)

Inductive cworld : Type := CW0 | CW1.

(** [CW0] — начальный мир, [CW1] — его собственное будущее; обратного
    перехода нет. *)
Definition cfuture (a b : cworld) : Prop := b = CW1 \/ a = b.

Lemma cfuture_refl : forall a, cfuture a a.
Proof. intros a; right; reflexivity. Qed.

Lemma cfuture_trans : forall a b c,
    cfuture a b -> cfuture b c -> cfuture a c.
Proof.
  intros a b c H1 H2. destruct H2 as [H2|H2].
  - left. exact H2.
  - destruct H1 as [H1|H1].
    + left. rewrite <- H2. exact H1.
    + right. rewrite H1, H2. reflexivity.
Qed.

(** Область [CW0] — [{0}], область [CW1] — весь [nat]. *)
Definition cdomain (w : cworld) (x : nat) : Prop := w = CW0 -> x = 0.

Lemma cdomain_future : forall w v x,
    cfuture w v -> cdomain w x -> cdomain v x.
Proof.
  intros w v x F D E. apply D.
  destruct F as [H|H].
  - rewrite E in H; discriminate H.
  - rewrite H; exact E.
Qed.

Lemma cdomain_pair : forall w a b,
    cdomain w a -> cdomain w b -> cdomain w (a + b).
Proof.
  intros w a b Da Db E.
  rewrite (Da E), (Db E). reflexivity.
Qed.

Definition cmodel : kripke_model :=
  {| world := cworld;
     future := cfuture;
     future_refl := cfuture_refl;
     future_trans := cfuture_trans;
     individual := nat;
     domain := cdomain;
     domain_nonempty := fun _ => ex_intro _ 0 (fun _ => eq_refl);
     domain_future := cdomain_future;
     constant := fun _ => 0;
     pair := fun a b => a + b;
     constant_in_domain := fun _ _ _ => eq_refl;
     pair_in_domain := cdomain_pair;
     predicate := fun _ x _ => x = 0;
     predicate_future := fun _ _ _ _ _ P => P |}.

(** ** Вычисление замыкания одного атома *)

(** [close_many [x] (DAtom p (LVar x))] — это [DForall] по одному
    связанному имени, и маркер глубины [0] равен [None]. *)
Lemma close_many_atom : forall x,
    RD.close_many (B := Empty_set) [x]
      (RF.DAtom (B := Empty_set) 0 (LVar x))
    = RF.DForall (RF.DAtom 0 (BVar None)).
Proof.
  intros x.
  unfold RD.close_many, RD.close_body, RD.closeCen, RD.closeTerm, RD.ms_root.
  cbn [fold_right].
  destruct (variable_eq_dec x x) as [E|E].
  - reflexivity.
  - exfalso. exact (E eq_refl).
Qed.

(** ** Гипотеза моста выполняется *)

(** При [rho'], совпадающей с [assign] на [x], атом [0(x)] истинен в [CW0]:
    область [CW0] содержит только ноль. *)
Lemma bridge_hypothesis :
  forall (rho0 : valuation cmodel Empty_set) (x0 : variable),
    (forall assign : variable -> nat,
        (forall v, In v [x0] -> cdomain CW0 (assign v)) ->
        forall rho' : valuation cmodel Empty_set,
          (forall y, In y [x0] -> logical_value cmodel rho' y = assign y) ->
          (forall y, ~ In y [x0] ->
             logical_value cmodel rho' y = logical_value cmodel rho0 y) ->
          forces_clause cmodel CW0 rho'
            (RT.translate_clause (RF.DAtom (B := Empty_set) 0 (LVar x0)))).
Proof.
  intros rho0 x0 assign Domv rho' Lx Other.
  cbn [RT.translate_clause forces_clause eval].
  rewrite (Lx x0 (or_introl eq_refl)).
  exact (Domv x0 (or_introl eq_refl) eq_refl).
Qed.

(** ** Заключение ложно *)

(** В мире [CW1] значение [1] принадлежит области, но атом [0(1)] ложен. *)
Lemma bridge_conclusion_false :
  forall (rho0 : valuation cmodel Empty_set) (x0 : variable),
    ~ forces_clause cmodel CW0 rho0
        (RT.translate_clause
          (RD.close_many (B := Empty_set) [x0]
             (RF.DAtom (B := Empty_set) 0 (LVar x0)))).
Proof.
  intros rho0 x0 C.
  rewrite close_many_atom in C.
  cbn [RT.translate_clause forces_clause eval extend] in C.
  specialize (C CW1 1).
  assert (F : cfuture CW0 CW1) by (left; reflexivity).
  assert (D : cdomain CW1 1) by (intro E; discriminate E).
  specialize (C F D).
  cbn in C. discriminate C.
Qed.

(** ** Итог: [close_many_bridge] ложно *)

Theorem close_many_bridge_false :
  ~ RuleForwardSoundCandidates.close_many_bridge cmodel.
Proof.
  intro H.
  pose (rho0 := Build_valuation cmodel Empty_set
    (fun _ => 0) (fun _ => 0) (fun x => match x with end)).
  pose (x0 := (0, 0)).
  assert (ND : NoDup (x0 :: nil)).
  { constructor.
    - intros [].
    - constructor. }
  pose proof (H Empty_set (x0 :: nil)
    (RF.DAtom (B := Empty_set) 0 (LVar x0)) CW0 rho0 ND
    (bridge_hypothesis rho0 x0)) as C.
  exact (bridge_conclusion_false rho0 x0 C).
Qed.

(** Отчёт об аксиомах: контрпример вычислителен. *)
