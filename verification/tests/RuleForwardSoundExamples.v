From Stdlib Require Import List Arith Lia Bool.
Import ListNotations.
Require Import Terms Store Kripke Substitution.Substitution
  Substitution.SubstitutionNormal Substitution.SubstitutionSemantics
  Pure.PureSemantics
  Matching.Matching Rule.RuleFormulas Rule.RuleTranslation Rule.RuleGuard
  Rule.RuleInstantiation Rule.Preparation.RulePreparation Rule.Preparation.RulePreparationDerive Rule.Search.RuleSearch
  Rule.Search.RuleSearchBridge.

Module RF := RuleFormulas.
Module RT := RuleTranslation.
Module RG := RuleGuard.
Module RI := RuleInstantiation.
Module RP := RulePreparation.
Module RD := RulePreparationDerive.
Module RS := RuleSearch.
Require Import tests.RuleSearchHistoricalObligation.
Module RSnd := RuleSearchHistoricalObligation.

Require Import tests.RulePreparationForwardSound.
(** ** Контрпример к [derive_forward_sound]

    Модель минимальна: один мир, носитель [nat], область — весь носитель,
    константы — тождественные натуральные числа, единственный предикат
    истинен ровно на нуле. Область замкнута относительно пар по построению
    (пара — сумма), а предикат не зависит от мира. *)

Definition counter_model : kripke_model :=
  {| world := unit;
     future := fun _ _ => True;
     future_refl := fun _ => I;
     future_trans := fun _ _ _ _ _ => I;
     individual := nat;
     domain := fun _ _ => True;
     domain_nonempty := fun _ => ex_intro _ 0 I;
     domain_future := fun _ _ _ _ _ => I;
     constant := fun n => n;
     pair := fun a b => a + b;
     constant_in_domain := fun _ _ => I;
     pair_in_domain := fun _ _ _ _ _ => I;
     predicate := fun _ x _ => x = 0;
     predicate_future := fun _ _ _ _ _ H => H |}.

(** Единственная оценка, используемая для опровержения: все свободные
    имена равны нулю; связанных имён в [Empty_set] нет. *)
Definition counter_valuation : valuation counter_model Empty_set :=
  Build_valuation counter_model Empty_set
    (fun _ => 0) (fun _ => 0) (fun x => match x with end).

(** Хранилище сопоставления [σX]: выделенная переменная [(0,0)]
    сопоставлена с [Cst 7], то есть со значением запроса [q]. *)
Definition counter_match_store : StoreImpl.t :=
  StoreImpl.set (0,0) (Cst 7) StoreImpl.empty.

(** Хранилище ответа [store s']: та же выделенная переменная связана с
    [Cst 0]. Это законное нормализуемое хранилище; именно оно разводит
    значение, о котором говорит гипотеза о посылке, и значение, которое
    подставляет [σX] в производную программную формулу. *)
Definition counter_answer_store : StoreImpl.t :=
  StoreImpl.set (0,0) (Cst 0) StoreImpl.empty.

(** Исходное состояние подготовки: пустое хранилище, счётчик [0]. *)
Definition counter_state : state :=
  {| store := StoreImpl.empty; next_id := 0 |}.

(** Состояние после выделения одной свежей переменной (выход [prepare]). *)
Definition counter_state_mid : state :=
  {| store := StoreImpl.empty; next_id := 1 |}.

(** Состояние, используемое в обязательстве как [s'] (хранилище ответа). *)
Definition counter_state_answer : state :=
  {| store := counter_answer_store; next_id := 1 |}.

(** Пустое хранилище нормализуемо. *)
Lemma store_normalizes_empty : store_normalizes StoreImpl.empty.
Proof.
  intros x t L. rewrite StoreImpl.lookup_empty in L. discriminate.
Qed.

(** Хранилище ответа нормализуемо: единственная связь ведёт в константу. *)
Lemma store_normalizes_counter_answer :
  store_normalizes counter_answer_store.
Proof.
  intros x t L. unfold counter_answer_store in L.
  destruct (variable_eq_dec x (0,0)) as [E|E].
  - subst x. rewrite StoreImpl.lookup_set_eq in L. injection L as E. subst t.
    apply (ex_intro _ (Cst 0)). apply Normal_constant.
    eapply Walk_bound.
    + apply StoreImpl.lookup_set_eq.
    + apply Walk_constant.
  - rewrite StoreImpl.lookup_set_neq in L by exact E.
    rewrite StoreImpl.lookup_empty in L. discriminate.
Qed.

(** Нормальная форма любого терма в пустом хранилище — сам терм. Условие
    нормализуемости не используется по существу: пустое хранилище не имеет
    связей, поэтому разыменование немедленно останавливается. *)
Lemma normal_form_empty : forall (S : store_normalizes StoreImpl.empty) t,
  normal_form StoreImpl.empty S t = t.
Proof.
  intros S t. apply normal_iff_normal_form.
  apply unbound_normal_self. intros x O. apply StoreImpl.lookup_empty.
Qed.

(** Нормальная форма выделенной переменной в хранилище ответа — [Cst 0]:
    именно эту связь использует [derive] при вычислении списков переменных. *)
Lemma normal_form_answer : forall (S : store_normalizes counter_answer_store),
  normal_form counter_answer_store S (LVar (0,0)) = Cst 0.
Proof.
  intros S. apply normal_iff_normal_form.
  apply Normal_constant.
  eapply Walk_bound.
  - apply StoreImpl.lookup_set_eq.
  - apply Walk_constant.
Qed.

(** [norm_term] в пустом хранилище — тождественная операция: разыменование
    немедленно останавливается, поэтому нормальная форма логической
    переменной — сама переменная. *)
Lemma norm_term_empty : forall (S : store_normalizes StoreImpl.empty)
    B (t : term B),
  RP.norm_term StoreImpl.empty S t = t.
Proof.
  unfold RP.norm_term.
  intros S B t. induction t as [x|x|b|c|a IHa b IHb];
    cbn [Terms.solution_term].
  - unfold normal_substitution. rewrite normal_form_empty. reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - rewrite IHa, IHb. reflexivity.
Qed.

(** ** Вычисление подготовки

    На конкретных данных [prepare] возвращает ровно те компоненты, которые
    перечислены в контрпримере. Вычисление проходит по определению; все
    вызовы нормализации в пустом хранилище устраняются леммой
    [norm_term_empty], а [StoreImpl.lookup_empty] снимает блокирующий
    абстрактный поиск пустого хранилища. *)

Lemma counter_prepare :
  RP.prepare 0 counter_state store_normalizes_empty closed_environment
    (RF.GAtom 0 (Cst 7)) 1 (RF.GAtom 0 (BVar None)) (RF.DAtom 5 (BVar None))
  = Some ([(0,0)], RF.GAtom 0 (LVar (0,0)), RF.DAtom 5 (LVar (0,0)),
          counter_match_store, counter_state_mid).
Proof.
  assert (Ea : RP.allocate_fresh 0 1 counter_state
    = ([(0,0)], counter_state_mid)) by reflexivity.
  assert (Ea' : RI.open_telescope_goal (B := Empty_set) (Cst 0)
      [LVar (0,0)] 1 (RF.GAtom 0 (BVar None))
      = RF.GAtom 0 (LVar (0,0))) by reflexivity.
  assert (Ed' :
    RI.open_telescope_clause (B := Empty_set) (Cst 0)
      [LVar (0,0)] 1 (RF.DAtom 5 (BVar None))
      = RF.DAtom 5 (LVar (0,0))) by reflexivity.
  unfold RP.prepare.
  rewrite Ea. cbn [map].
  unfold counter_state, counter_state_mid, counter_match_store in *.
  rewrite Ea', Ed'.
  cbn [store].
  unfold RP.match_closed_goals.
  cbn [RP.norm_goal RP.close_goal RP.subst_binders_goal Terms.term_fold
    TermBinders.subst_binders_term RuleInstantiation.sigma_subst_goal].
  pose proof norm_term_empty as NormEmpty. unfold RP.norm_term in NormEmpty.
  rewrite !NormEmpty.
  unfold RuleMatchingSyntax.match_goal_full.
  cbn [RuleMatchingSyntax.build_gpair
    RuleMatchingSyntax.match_gpair RuleMatchingSyntax.reveal_term
    RuleMatchingSyntax.match_term_full RuleMatchingSyntax.term_to_runtime].
  destruct (Nat.eq_dec 0 0) as [_|N]; [|contradiction].
  cbn [RuleMatchingSyntax.match_gpair RuleMatchingSyntax.reveal_term
    RuleMatchingSyntax.match_term_full RuleMatchingSyntax.term_to_runtime].
  destruct (Nat.eq_dec 0 0) as [_|N]; [|contradiction].
  cbn [RuleMatchingSyntax.match_term_full RuleMatchingSyntax.term_to_runtime].
  rewrite StoreImpl.lookup_empty. reflexivity.
Qed.

(** ** Вычисление производной программной формулы

    [derive_ctx] на тех же данных даёт незамкнутую программную формулу
    [DAtom 5 (Cst 7)]: списки переменных запроса и образа посылки пусты,
    обобщать и замыкать нечего,
    а [σX] подставляет [Cst 7] вместо выделенной переменной. *)

Lemma counter_derive :
  RD.derive_ctx counter_state_answer store_normalizes_counter_answer
    closed_environment (RF.GAtom 0 (Cst 7)) (RF.GAtom 0 (LVar (0,0)))
    (RF.DAtom 5 (LVar (0,0))) [(0,0)] counter_match_store [] =
  RF.DAtom 5 (Cst 7).
Proof.
  unfold RD.derive_ctx, RD.derive, store_lookup_instance,
    RD.context_free_support,
    counter_state_answer, counter_match_store.
  cbn [flat_map store].
  cbn [RD.goal_free_norm RD.clause_free_norm RuleSupport.term_support_by
    RuleSupport.goal_support_by RuleSupport.clause_support_by Terms.term_fold].
  rewrite normal_form_answer.
  cbn [Utils.list_minus filter nodup RD.sigma_subst_clause RP.norm_clause
        solution_term lift_runtime RuleInstantiation.sigma_subst_clause
        RD.close_many
       term_fold].
  rewrite StoreImpl.lookup_set_eq.
   cbn [app nodup lift_runtime Terms.solution_term].
  change (RF.DAtom (B := Empty_set) 5 (Cst 7) =
          RF.DAtom (B := Empty_set) 5 (Cst 7)).
  reflexivity.
Qed.

(** ** Гипотезы обязательства выполнены

    Закон [∀X. 0(X) ⇒ 5(X)] истинен в модели: предикат истинен только на
    нуле, и там обе части совпадают. Открытая посылка при хранилище ответа
    истинна: это ровно уравнение [ρ(0,0) = 0], которое навязывает
    хранилище ответа. *)

(** Значение константы [0] в модели равно нулю, поэтому уравнение хранилища
    ответа даёт истинность открытой посылки. *)
Lemma counter_premise_holds : forall w (rho : valuation counter_model Empty_set),
  valuation_in counter_model w rho ->
  SubstitutionSemantics.realizes counter_model rho counter_answer_store ->
  forces_goal counter_model w
    (environment_valuation counter_model rho closed_environment)
    (RT.translate_goal (RF.GAtom 0 (LVar (0,0)))).
Proof.
  intros w rho V R.
  cbn [RT.translate_goal forces_goal].
  unfold environment_valuation. cbn [eval logical_value].
  unfold SubstitutionSemantics.realizes in R.
  assert (L : StoreImpl.lookup (0,0) counter_answer_store = Some (Cst 0)).
  { unfold counter_answer_store. apply StoreImpl.lookup_set_eq. }
  specialize (R (0,0) (Cst 0) L).
  cbn [eval_runtime eval runtime_valuation constant] in R.
  rewrite R. reflexivity.
Qed.

(** Закон истинен: в любом мире и при любом значении связанного имени
    импликация [x = 0 → x = 0] тривиальна. *)
Lemma counter_law_holds : forall w (rho : valuation counter_model Empty_set),
  valuation_in counter_model w rho ->
  SubstitutionSemantics.realizes counter_model rho counter_answer_store ->
  forces_clause counter_model w
    (environment_valuation counter_model rho closed_environment)
    (RT.law 1 (RT.translate_goal (RF.GAtom 0 (BVar None)))
              (RT.translate_clause (RF.DAtom 5 (BVar None)))).
Proof.
  intros w rho V R.
  cbn [RT.law RT.guard_close RG.pure_guard RT.translate_goal RT.translate_clause
       forces_clause eval environment_valuation extend].
  intros v x F D.
  cbn [forces_clause eval extend].
  intros u Fu G.
  exact G.
Qed.

(** Оценка [counter_valuation] допустима: область модели — весь носитель. *)
Lemma counter_valuation_in :
  valuation_in counter_model tt counter_valuation.
Proof. repeat split; intros; exact I. Qed.

(** Оценка [counter_valuation] реализует хранилище ответа: обе стороны
    единственного уравнения равны нулю. *)
Lemma counter_realizes :
  SubstitutionSemantics.realizes counter_model counter_valuation
    counter_answer_store.
Proof.
  intros x t L. unfold counter_answer_store in L.
  destruct (variable_eq_dec x (0,0)) as [E|E].
  - subst x. rewrite StoreImpl.lookup_set_eq in L. injection L as E. subst t.
    cbn [eval_runtime eval runtime_valuation constant logical_value]. reflexivity.
  - rewrite StoreImpl.lookup_set_neq in L by exact E.
    rewrite StoreImpl.lookup_empty in L. discriminate.
Qed.

(** ** Опровержение обязательства

    Все аргументы обязательства предъявлены явно. Гипотезы выполнены, а
    заключение в модели ложно: производная программная формула утверждает [7 = 0]. *)

Theorem derive_forward_sound_counterexample :
  ~ RSnd.derive_forward_sound counter_model.
Proof.
  intro H.
  pose proof (H Empty_set [] closed_environment 0 (RF.GAtom 0 (Cst 7)) 1
    (RF.GAtom 0 (BVar None)) (RF.DAtom 5 (BVar None)) RF.GTrue
    counter_state store_normalizes_empty counter_state_mid
    [(0,0)] (RF.GAtom 0 (LVar (0,0))) (RF.DAtom 5 (LVar (0,0)))
    counter_match_store counter_state_answer store_normalizes_counter_answer
    counter_prepare counter_law_holds counter_premise_holds
    tt counter_valuation counter_valuation_in counter_realizes) as C.
  rewrite counter_derive in C.
  cbn [RT.translate_clause forces_clause eval environment_valuation
       counter_valuation eval_runtime runtime_valuation constant] in C.
  discriminate C.
Qed.
