From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Substitution.SubstitutionNormal Unification.Unification
  HM.Program.HMProgram Unification.UnificationPrincipalSolution
  HM.Constraints.HMConstraintsLocalPrincipal
  Pure.PureFormulas HM.Lexical.HMLexical HM.Lexical.HMLexicalReplay
  HM.Lexical.HMLexicalStack HM.Constraints.HMConstraintsExtraction
  HM.Constraints.HMConstraintsLayout HM.Constraints.HMConstraintsObservation
  HM.Constraints.HMConstraintsCanonical HM.Constraints.HMConstraintsModelInduction
  HM.Declarative.HMDeclarativeTypeEncoding
  HM.Declarative.Completeness.Constraints.HMDeclarativeCompletenessConstraintsRepair
  HM.Declarative.Completeness.Constraints.HMDeclarativeCompletenessConstraintsLayout
  Rule.Reduction.Ranked.RuleReductionRankedUniform.

(** * Историческая проверка отражения сорта принципиального решения

    Исправленная модель той же системы факторизуется через
    принципиальную. Поскольку остаток не меняет жёсткие конструкторы,
    эта факторизация исключает посторонние конструкторы в её образах
    на рассматриваемой границе. *)

(** Если произвольный терм после подстановки совпадает со своим сортирующим
    стиранием, он уже был типовым кодом. Стирание не может скрыть чужой
    жёсткий конструктор: подстановка меняет только логические переменные. *)
Lemma hm_decl_repair_instance_reflect : forall t delta,
  Terms.subst_logical delta t = hm_repair_type t ->
  hm_type_code (fun _ => False) t.
Proof.
  fix IH 1. intros t delta Equal.
  destruct t as [x|x|x|c|a b].
  - constructor.
  - simpl in Equal. discriminate.
  - destruct x.
  - destruct c as [|[|[|[|[|[|[|[|[|[|[|[|[|c]]]]]]]]]]]]];
      simpl in Equal; try discriminate; constructor.
  - destruct a as [x|x|x|c|a1 a2].
    + destruct b; simpl in Equal; discriminate.
    + destruct b; simpl in Equal; discriminate.
    + destruct x.
    + destruct b as [y|y|y|d|b1 b2].
      * do 15 (destruct c as [|c]; [simpl in Equal; discriminate|]).
        simpl in Equal; discriminate.
      * do 15 (destruct c as [|c]; [simpl in Equal; discriminate|]).
        simpl in Equal; discriminate.
      * destruct y.
      * do 15 (destruct c as [|c]; [simpl in Equal; discriminate|]).
        simpl in Equal; discriminate.
      * do 13 (destruct c as [|c]; [simpl in Equal; discriminate|]).
        destruct c as [|c].
        -- simpl in Equal. injection Equal as E1 E2.
           change (hm_type_code (fun _ => False) (tarrow b1 b2)).
           constructor; [eapply IH; exact E1|eapply IH; exact E2].
        -- destruct c as [|c].
           ++ simpl in Equal. injection Equal as E1 E2.
              change (hm_type_code (fun _ => False) (tpair b1 b2)).
              constructor; [eapply IH; exact E1|eapply IH; exact E2].
           ++ simpl in Equal. discriminate.
    + destruct b; simpl in Equal; discriminate.
Qed.

(** Сортирующее стирание принципиального решения является scoped-моделью
    той же сортированной системы. Факторизация этой модели через исходное
    решение вынуждает все его образы на старых ID быть сортированными.
    Факторизация предполагается для всех scoped-моделей, включая
    несортированные, и охватывает все уровни старых ID. *)
Theorem hm_decl_principal_sorted_on_bound :
  forall work sigma bound,
  Forall (fun ab =>
    hm_type_code (fun _ => False) (fst ab) /\
    hm_type_code (fun _ => False) (snd ab)) work ->
  scoped_instance sigma ->
  equations_model sigma work ->
  (forall model, scoped_instance model -> equations_model model work ->
    exists residual, scoped_instance residual /\
      forall x, fst x < bound ->
        model x = Terms.subst_logical residual (sigma x)) ->
  forall x, fst x < bound -> hm_type_code (fun _ => False) (sigma x).
Proof.
  intros work sigma bound Work Scoped Model Principal.
  destruct (Principal (fun x => hm_repair_type (sigma x))
    (hm_repair_scoped_instance sigma Scoped)
    (hm_repair_equations_model work sigma Work Model))
    as [delta [_ Factor]].
  intros x Old. apply hm_decl_repair_instance_reflect with (delta := delta).
  symmetry. now apply Factor.
Qed.

(** Конечная совместная типовая система имеет принципиальное решение,
    сортированное на всей выбранной старой области ID и на всех её уровнях.
    Хранилище действительно пусто, граница строится по системе, а
    принципиальность исходной унификации сохраняется для всех scoped-моделей
    полной несортированной алгебры. *)
Theorem hm_decl_empty_store_sorted_principal :
  forall work base,
  Forall (fun ab =>
    hm_type_code (fun _ => False) (fst ab) /\
    hm_type_code (fun _ => False) (snd ab)) work ->
  (exists rho, scoped_instance rho /\ equations_model rho work) ->
  exists bound out sigma,
    base <= bound /\
    unify work {| store := StoreImpl.empty; next_id := bound |} (Some out) /\
    scoped_instance sigma /\ equations_model sigma work /\
    (forall x, fst x < bound -> hm_type_code (fun _ => False) (sigma x)) /\
    (forall rho, scoped_instance rho -> equations_model rho work ->
      exists residual, scoped_instance residual /\
        store_model residual (store out) /\
        forall x, fst x < bound ->
          rho x = Terms.subst_logical residual (sigma x)).
Proof.
  intros work base Work [rho [Scoped Model]].
  destruct (equations_choose_bound work base) as [bound [Base Below]].
  set (s := {| store := StoreImpl.empty; next_id := bound |}).
  assert (Fresh : fresh_state s).
  { intros x t Lookup. simpl in Lookup.
    rewrite StoreImpl.lookup_empty in Lookup. discriminate. }
  assert (StoreScoped : scoped_store (store s)).
  { intros x t Lookup. simpl in Lookup.
    rewrite StoreImpl.lookup_empty in Lookup. discriminate. }
  assert (Normal : store_normalizes (store s)).
  { intros x t Lookup. simpl in Lookup.
    rewrite StoreImpl.lookup_empty in Lookup. discriminate. }
  assert (EmptyModel : forall model, store_model model (store s)).
  { intros model x t Lookup. simpl in Lookup.
    rewrite StoreImpl.lookup_empty in Lookup. discriminate. }
  destruct (hm_finite_constraints_scoped_principal work s Fresh Below
    StoreScoped Normal ltac:(exists rho; repeat split; auto))
    as [out [sigma [Run [SigmaScoped [_ [_ [SigmaModel Principal]]]]]]].
  assert (Factor : forall model, scoped_instance model ->
    equations_model model work ->
    exists residual, scoped_instance residual /\
      store_model residual (store out) /\
      forall x, fst x < bound ->
        model x = Terms.subst_logical residual (sigma x)).
  { intros model MScoped MWork.
    exact (Principal model (EmptyModel model) MScoped MWork). }
  assert (Sorted : forall x, fst x < bound ->
    hm_type_code (fun _ => False) (sigma x)).
  { eapply hm_decl_principal_sorted_on_bound; [exact Work|exact SigmaScoped|
      exact SigmaModel|].
    intros model MScoped MWork.
    destruct (Factor model MScoped MWork) as [delta [D [_ F]]].
    exists delta. auto. }
  exists bound, out, sigma.
  split; [exact Base|]. split; [exact Run|]. split; [exact SigmaScoped|].
  split; [exact SigmaModel|]. split; [exact Sorted|exact Factor].
Qed.
