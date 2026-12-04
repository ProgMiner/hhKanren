From Stdlib Require Import List Arith Lia.
Require Substitution.Substitution.
Require Import Terms Store Streams Kripke Substitution.SubstitutionNormal
  Substitution.SubstitutionSemantics Pure.PureFormulas Pure.PureSemantics Pure.PureSolution
  Pure.PureStoreSemantics Pure.Uniform.PureUniformKripke
  Rule.RuleTranslation Rule.Search.RuleSearch
  Rule.Search.RuleSearchBridge Rule.Search.RuleSearchRepresentedSemantic
  Rule.Search.Invariants.RuleSearchInvariants
  Rule.Search.Scheduling.RuleSearchSchedulingStepDeterminism
  Rule.Reduction.Syntactic.RuleReductionSyntacticMatching HM.Program.HMProgram
  HM.Lexical.HMLexical
  HM.Program.HMProgramCompleteness HM.Declarative.HMDeclarativeSyntax
  HM.Declarative.HMDeclarativeTyping HM.Declarative.HMDeclarativeEncoding
  HM.Declarative.HMDeclarativeTypeEncoding HM.Declarative.HMDeclarativeTypeCodec
  HM.Declarative.HMDeclarativeKripke HM.Declarative.HMDeclarativeForallEquivalence.
Import ListNotations.
Module RF := RuleFormulas.
Module RS := RuleSearch.
Module RT := RuleTranslation.
Module RB := RuleSearchBridge.

(** * Проверки выделения eigen-имён внешнего телескопа *)

(** Для любого открытого имени его уровень строго выше исходного,
    а идентификатор лежит в отведённом телескопу диапазоне. *)
Local Lemma hm_open_forall_env_range : forall k B (env : environment B)
    n l level s,
  n <= next_id s -> l <= level ->
  (forall b, exists x, env b = Terms.EVar x /\ n <= fst x /\
    fst x < next_id s /\ l < snd x) ->
  forall b, exists x, hm_open_forall_env k env level s b = Terms.EVar x /\
    n <= fst x /\ fst x < next_id (hm_open_forall_state k s) /\ l < snd x.
Proof.
  induction k as [|k IH]; intros B env n l level s N L Old b.
  - apply Old.
  - cbn [hm_open_forall_env hm_open_forall_state].
    apply IH; [cbn [Substitution.fresh snd next_id]; lia|lia|].
    intros [x|].
    + destruct (Old x) as [z [Env [Lo [Hi Lev]]]].
      exists z. cbn [extend_environment Substitution.fresh snd next_id].
      repeat split; auto; lia.
    + exists (next_id s, S level).
      cbn [extend_environment Substitution.fresh next_id fst snd].
      repeat split; auto; lia.
Qed.

(** Идентификаторы открытых имён начинаются на границе исходного листа,
    лежат ниже нового счётчика и имеют уровень строго выше исходного.
    Поэтому они свежи и относительно предоставленных замыканий. *)
Lemma hm_open_forall_env_fresh : forall k level s b,
  exists z,
    hm_open_forall_env k closed_environment level s b = Terms.EVar z /\
    next_id s <= fst z /\ fst z < next_id (hm_open_forall_state k s) /\
    level < snd z.
Proof.
  intros k level s b.
  eapply hm_open_forall_env_range; [lia|lia|intros []].
Qed.

(** Раскрытие замкнутого телескопа выделяет разные eigen-имена для
    разных связанных имён. Следующий идентификатор строго больше всех
    идентификаторов уже открытых параметров. *)
Theorem hm_open_forall_env_injective : forall k level s a b,
  hm_open_forall_env k closed_environment level s a =
    hm_open_forall_env k closed_environment level s b -> a = b.
Proof.
  assert (General : forall k B (env : environment B) level s,
    (forall x, ids_below (next_id s) (env x)) ->
    (forall x y, env x = env y -> x = y) ->
    forall a b, hm_open_forall_env k env level s a =
      hm_open_forall_env k env level s b -> a = b).
  { induction k as [|k IH]; intros B env level s Old Inj.
    - exact Inj.
    - cbn [hm_open_forall_env]. apply IH.
      + intros [x|]; cbn [extend_environment Substitution.fresh snd next_id].
        * eapply ids_below_mono; [|apply Old]. lia.
        * intros i [<-|[]]. cbn [fst]. lia.
      + assert (Fresh : forall x, env x <> Terms.EVar (next_id s, S level)).
        { intros x E. specialize (Old x). rewrite E in Old.
          apply (Nat.lt_irrefl (next_id s)), Old. simpl; auto. }
        intros [x|] [y|] E; cbn [extend_environment] in E.
        * f_equal. now apply Inj.
        * now destruct (Fresh x E).
        * now destruct (Fresh y (eq_sym E)).
        * reflexivity. }
  intros k level s. apply General; intros [].
Qed.

(** Никакое открытое имя не может повлиять на образ исходной дыры
    допустимой подстановки. Важен именно уровень: совпадение числового
    идентификатора с некоторым нижним именем допустимо. *)
Theorem hm_open_forall_image_independent : forall k level s rho,
  scoped_instance rho ->
  forall x, snd x <= level ->
  forall b (M : kripke_model) (v : valuation M Empty_set) a,
  exists z,
    hm_open_forall_env k closed_environment level s b = Terms.EVar z /\
    eval_runtime M (update_eigen M v z a) (rho x) = eval_runtime M v (rho x).
Proof.
  intros k level s rho Scoped x X b M v a.
  destruct (hm_open_forall_env_fresh k level s b)
    as [z [Open [_ [_ Lev]]]].
  exists z. split; [exact Open|].
  eapply scoped_eigen_update; [apply Scoped|lia].
Qed.
