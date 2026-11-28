From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Pure.PureFormulas Pure.PureSolution
  Rule.RuleFormulas Rule.Preparation.RulePreparationSymbolicInterface
  Rule.Preparation.RulePreparationSymbolicGeneralization
  Rule.Search.Completeness.RuleSearchCompletenessSymbolic
  Rule.Search.Freshness.RuleSearchFreshness
  tests.RuleSymbolicInstantiation.
Require Rule.Preparation.RulePreparationSymbolic.
Require Substitution.SubstitutionCanonical.

Module RF := RuleFormulas.
Module SI := RulePreparationSymbolicInterface.
Module SG := RulePreparationSymbolicGeneralization.
Module SC := RuleSearchCompletenessSymbolic.
Module Sym := RuleSymbolicInstantiation.

(** * Кандидат вывода с входной и выходной оценкой

    Наблюдаемая оценка не является индексом внутренних выводов. Защитный
    список передаётся через все узлы; имена телескопа защищены в запросе.
    Это определение само по себе не является теоремой о поиске. *)

(** Взаимные конечные выводы целей и сфокусированных программных формул.
    Равенство использует сильный frame поверх ограниченного scoped MGU.
    В правиле matcher получает входную оценку, производная — выход запроса,
    а продолжение — исходный контекст с добавленной производной. *)
Inductive io_uniform :
    list variable -> nat -> nat -> RF.context -> forall B,
    environment B -> RF.goal B -> (variable -> runtime_term) ->
    nat -> (variable -> runtime_term) -> Prop :=
| IO_true : forall protected old level ctx B (env : environment B) initial,
    Sym.symbolic_plus_goal_wf old level ctx env RF.GTrue initial ->
    io_uniform protected old level ctx B env RF.GTrue initial old initial
| IO_eq : forall protected old level ctx B (env : environment B) a b
    initial new out,
    Sym.symbolic_plus_goal_wf old level ctx env (RF.GEq a b) initial ->
    RuleReductionSymbolicMGUFrame.symbolic_strong_framed_mgu old new initial
      (instantiate env a) (instantiate env b) protected out ->
    io_uniform protected old level ctx B env (RF.GEq a b) initial new out
| IO_and : forall protected old level ctx B (env : environment B) a b
    initial mid middle new out,
    Sym.symbolic_plus_goal_wf old level ctx env (RF.GAnd a b) initial ->
    io_uniform protected old level ctx B env a initial mid middle ->
    io_uniform protected mid level ctx B env b middle new out ->
    io_uniform protected old level ctx B env (RF.GAnd a b) initial new out
| IO_or_l : forall protected old level ctx B (env : environment B) a b
    initial new out,
    Sym.symbolic_plus_goal_wf old level ctx env (RF.GOr a b) initial ->
    io_uniform protected old level ctx B env a initial new out ->
    io_uniform protected old level ctx B env (RF.GOr a b) initial new out
| IO_or_r : forall protected old level ctx B (env : environment B) a b
    initial new out,
    Sym.symbolic_plus_goal_wf old level ctx env (RF.GOr a b) initial ->
    io_uniform protected old level ctx B env b initial new out ->
    io_uniform protected old level ctx B env (RF.GOr a b) initial new out
| IO_exists : forall protected old level ctx B (env : environment B) g
    initial new out,
    Sym.symbolic_plus_goal_wf old level ctx env (RF.GExists g) initial ->
    io_uniform protected (S old) level ctx (option B)
      (extend_environment (LVar (old, level)) env) g initial new out ->
    io_uniform protected old level ctx B env (RF.GExists g) initial new out
| IO_forall : forall protected old level ctx B (env : environment B) g
    initial new out,
    Sym.symbolic_plus_goal_wf old level ctx env (RF.GForall g) initial ->
    io_uniform protected (S old) (S level) ctx (option B)
      (extend_environment (EVar (old, S level)) env) g initial new out ->
    io_uniform protected old level ctx B env (RF.GForall g) initial new out
| IO_implies : forall protected old level ctx B (env : environment B) d g
    initial new out,
    Sym.symbolic_plus_goal_wf old level ctx env (RF.GImplies d g) initial ->
    io_uniform protected old level
      ({| RF.closure_binders := B; RF.closure_clause := d;
          RF.closure_env := env |} :: ctx) B env g initial new out ->
    io_uniform protected old level ctx B env (RF.GImplies d g) initial new out
| IO_atom : forall protected old level ctx B (env : environment B) p t c
    initial new out,
    Sym.symbolic_plus_goal_wf old level ctx env (RF.GAtom p t) initial ->
    In c ctx ->
    io_back protected old level ctx (RF.closure_binders c) (RF.closure_env c)
      (RF.closure_clause c) p (instantiate env t) initial new out ->
    io_uniform protected old level ctx B env (RF.GAtom p t) initial new out
| IO_rule : forall protected old level ctx B (env : environment B) q count
    (a : RF.goal (RF.binders count B)) (d : RF.clause (RF.binders count B))
    k initial vs a' d' matching mid answer new out,
    Sym.symbolic_plus_goal_wf old level ctx env (RF.GRule q count a d k) initial ->
    RulePreparationSymbolic.symbolic_prepare old level initial env q count a d =
      Some (vs, a', d', matching) ->
    io_uniform (protected ++ vs) (old + count) level ctx B env q
      initial mid answer ->
    RuleReductionSymbolicMGUFrame.symbolic_frame_extension protected initial answer ->
    io_uniform protected mid level
      ({| RF.closure_binders := B;
          RF.closure_clause := SG.symbolic_derived answer
            (fun x => StoreImpl.lookup x matching) env q a' d' vs ctx;
          RF.closure_env := env |} :: ctx)
      B env k answer new out ->
    io_uniform protected old level ctx B env (RF.GRule q count a d k)
      initial new out
with io_back :
    list variable -> nat -> nat -> RF.context -> forall B,
    environment B -> RF.clause B -> nat -> runtime_term ->
    (variable -> runtime_term) -> nat -> (variable -> runtime_term) -> Prop :=
| IB_fact : forall protected old level ctx B (env : environment B) p h t
    initial new out,
    Sym.symbolic_plus_back_wf old level ctx env (RF.DAtom p h) t initial ->
    RuleReductionSymbolicMGUFrame.symbolic_strong_framed_mgu old new initial (instantiate env h) t
      protected out ->
    io_back protected old level ctx B env (RF.DAtom p h) p t initial new out
| IB_rule : forall protected old level ctx B (env : environment B) g p h t
    initial mid middle new out,
    Sym.symbolic_plus_back_wf old level ctx env (RF.DImplies g p h) t initial ->
    RuleReductionSymbolicMGUFrame.symbolic_strong_framed_mgu old mid initial (instantiate env h) t
      protected middle ->
    io_uniform protected mid level ctx B env g middle new out ->
    io_back protected old level ctx B env (RF.DImplies g p h) p t initial new out
| IB_and_l : forall protected old level ctx B (env : environment B) a b p t
    initial new out,
    Sym.symbolic_plus_back_wf old level ctx env (RF.DAnd a b) t initial ->
    io_back protected old level ctx B env a p t initial new out ->
    io_back protected old level ctx B env (RF.DAnd a b) p t initial new out
| IB_and_r : forall protected old level ctx B (env : environment B) a b p t
    initial new out,
    Sym.symbolic_plus_back_wf old level ctx env (RF.DAnd a b) t initial ->
    io_back protected old level ctx B env b p t initial new out ->
    io_back protected old level ctx B env (RF.DAnd a b) p t initial new out
| IB_forall : forall protected old level ctx B (env : environment B) d p t
    initial new out,
    Sym.symbolic_plus_back_wf old level ctx env (RF.DForall d) t initial ->
    io_back protected (S old) level ctx (option B)
      (extend_environment (LVar (old, level)) env) d p t initial new out ->
    io_back protected old level ctx B env (RF.DForall d) p t initial new out.

(** Внешнее наблюдение ограничено только исходной границей. Остаток scoped;
    никаких значений на свежевыделенных именах наблюдателю не навязывается. *)
Definition io_observes old (target out : variable -> runtime_term) : Prop :=
  scoped_instance target /\
  exists beta, scoped_instance beta /\ SI.symbolic_factor old target out beta.

(** Схемы взаимной индукции одновременно охватывают обратную цепочку. *)
Scheme io_uniform_ind' := Induction for io_uniform Sort Prop
with io_back_ind' := Induction for io_back Sort Prop.
Combined Scheme io_mutual_ind from io_uniform_ind', io_back_ind'.

(** Выделение имён и локальные унификации не уменьшают границу. *)
Lemma io_bounds :
  (forall protected old level ctx B env g initial new out,
    io_uniform protected old level ctx B env g initial new out -> old <= new) /\
  (forall protected old level ctx B env d p t initial new out,
    io_back protected old level ctx B env d p t initial new out -> old <= new).
Proof.
  apply io_mutual_ind; intros;
    unfold RuleReductionSymbolicMGUFrame.symbolic_strong_framed_mgu, RuleReductionSymbolicMGU.symbolic_framed_pair_mgu,
      RuleReductionSymbolicMGU.symbolic_pair_mgu in *; intuition lia.
Qed.

(** Выход любого конечного вывода имеет каноническую форму на своей границе. *)
Lemma io_output_canonical :
  (forall protected old level ctx B env g initial new out,
    io_uniform protected old level ctx B env g initial new out ->
    SubstitutionCanonical.symbolic_canonical_shape new out) /\
  (forall protected old level ctx B env d p t initial new out,
    io_back protected old level ctx B env d p t initial new out ->
    SubstitutionCanonical.symbolic_canonical_shape new out).
Proof.
  apply io_mutual_ind; intros;
    unfold RuleReductionSymbolicMGUFrame.symbolic_strong_framed_mgu, RuleReductionSymbolicMGU.symbolic_framed_pair_mgu,
      RuleReductionSymbolicMGU.symbolic_pair_mgu, Sym.symbolic_plus_goal_wf in *; intuition.
Qed.

(** Даже сильный frame пустого списка не устраняет неоднозначность MGU:
    рефлексивное равенство может перенаправить старое имя на новое. Поэтому
    перенос такого вывода в фактический поиск ещё требует отдельной теоремы
    об эквивариантности matcher и продолжения, либо более сильного выбора MGU. *)
Lemma io_empty_frame_mgu_alias :
  RuleReductionSymbolicMGUFrame.symbolic_strong_framed_mgu 1 2 SubstitutionCanonical.symbolic_identity (Cst 0) (Cst 0)
    [] Sym.symbolic_cross_boundary /\
  Sym.symbolic_cross_boundary (0, 0) = LVar (1, 0).
Proof.
  split.
  - unfold RuleReductionSymbolicMGUFrame.symbolic_strong_framed_mgu, RuleReductionSymbolicMGU.symbolic_framed_pair_mgu,
      RuleReductionSymbolicMGUFrame.symbolic_frame_extension, Terms.rt_absent.
    split.
    + split; [apply Sym.symbolic_pair_mgu_fresh_alias|].
      intros v H. inversion H.
    + intros t _ v H. inversion H.
  - reflexivity.
Qed.

Print Assumptions io_bounds.
Print Assumptions io_output_canonical.
Print Assumptions io_empty_frame_mgu_alias.
