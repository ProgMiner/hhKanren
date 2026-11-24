From Stdlib Require Import List Lia Wf_nat.
Import ListNotations.
Require Import Terms Pure.PureFormulas HM.Program.HMProgram HM.Lexical.HMLexical
  HM.Lexical.HMLexicalLookup HM.Lexical.HMLexicalReplay
  HM.Lexical.HMLexicalStack HM.Constraints.HMConstraintsBinding
  HM.Focus.HMFocusApplication HM.Focus.HMFocusPair HM.Focus.HMFocusLambda HM.Focus.HMFocusLet.
Require Import Rule.Reduction.Ranked.RuleReductionRankedUniform.
Require Rule.Preparation.RulePreparationSymbolicInterface.

(** * Отражение ground-формы выражения

    По существующему ранговому выводу типизации восстанавливается грамматика
    ground-кода выражения. Локальные клаузы должны иметь указанные жёсткие
    головы [binding]; их тела и типовые аргументы при этом не ограничены.
    Ground означает отсутствие термовых переменных, а не корректность всех
    индексов де Брёйна в пустой среде. Последняя лемма переносит результат
    через факторизацию при отдельной границе идентификаторов. *)

(** Результат синтаксического поиска имеет натуральный индекс, даже если
    содержимое и хвост списка окружения являются произвольными термами. *)
Lemma hm_ground_reflection_lookup_index :
    forall i names key, hm_lookup_syntax i names key ->
    exists j, i = hm_index j.
Proof.
  intros i names key Lookup. induction Lookup.
  - exists 0. reflexivity.
  - destruct IHLookup as [j ->]. exists (S j). reflexivity.
Qed.

(** У атомарной клаузы обратная цепочка раскрывает именно её голову. *)
Definition hm_ground_reflection_back_atom_view (h r n l : nat)
    (ctx : marked_context) B (env : environment B)
    (c : marked_clause B) p target : Prop :=
  (match c in marked_clause C return environment C -> Prop with
   | MDAtom q head => fun e => p = q /\ instantiate e head = target
   | _ => fun _ => True
   end) env.

(** Наблюдение головы извлекается непосредственно из обратного вывода. *)
Lemma hm_ground_reflection_back_atom_view_valid :
    forall h r n l ctx B env c p target,
    ranked_uniform_back h r n l ctx B env c p target ->
    hm_ground_reflection_back_atom_view h r n l ctx B env c p target.
Proof. intros h r n l ctx B env c p target D; destruct D; simpl; auto. Qed.

(** Ранговый вывод поиска в структурно допустимом контексте отражает
    натуральность раскрытого индекса без ограничений на раскрытую среду. *)
Lemma hm_ground_reflection_ranked_lookup_index :
    forall h r n l ctx B (env : environment B) i names key,
    hm_lookup_context_spec ctx ->
    ranked_uniform h r n l ctx B env
      (MGAtom hm_lookup (args3 i names key)) ->
    exists j, instantiate env i = hm_index j.
Proof.
  intros h r n l ctx B env i names key Context Derivation.
  apply hm_ground_reflection_lookup_index with
    (names := instantiate env names) (key := instantiate env key).
  eapply hm_ranked_lookup_syntax; eauto.
Qed.

(** Любой чистый ранговый вывод типизации в статической программе с
    произвольными локальными деревьями связываний отражает ground-синтаксис
    раскрытого выражения. Ни список имён, ни тип, ни тела локальных правил
    не ограничиваются; в частности, ground RHS заранее не предполагается. *)
Theorem hm_ranked_typeof_ground_reflection :
    forall h r n l rho local B (env : environment B) expr names ty,
    (forall c, In c local ->
      exists key, hm_environment_keyed_tree key (marked_env c)
        (marked_body c)) ->
    ranked_uniform h r n l
      (local ++ marked_solution_context rho (marked_translate_context hm_context))
      B env (MGAtom hm_typeof (args3 expr names ty)) ->
    hm_ground_expression (instantiate env expr).
Proof.
  intro h. induction h using lt_wf_ind.
  intros r n l rho local B env expr names ty Local Derivation.
  assert (Focus : exists hb d, h = S hb /\ In d hm_typing_clauses /\
      ranked_uniform_back hb r n l
        (local ++ marked_solution_context rho
          (marked_translate_context hm_context))
        Empty_set (solution_environment rho closed_environment)
        (marked_solution_clause rho (marked_translate_clause d))
        hm_typeof (instantiate env (args3 expr names ty))).
  { pose proof (hm_lexical_typeof_program_focus h r n l rho local [] []
      B env (args3 expr names ty) hm_lexical_empty Local) as F.
    simpl in F. now apply F. }
  destruct Focus as (hb & d & Height & Program & Back).
  unfold hm_typing_clauses in Program. simpl in Program.
  destruct Program as [E|[E|[E|[E|[E|[E|[E|Impossible]]]]]]];
    try contradiction; subst d.
  - cbn [type_int marked_translate_clause marked_solution_clause] in Back.
    pose proof (hm_ranked_back_forall_view_valid _ _ _ _ _ _ _ _ _ _ Back)
      as View.
    simpl in View. destruct View as (k & w & _ & _ & Fact).
    pose proof (hm_ground_reflection_back_atom_view_valid
      _ _ _ _ _ _ _ _ _ _ Fact) as [_ Head].
    simpl in Head. inversion Head; subst. apply hm_ground_int.
  - cbn [type_bool marked_translate_clause marked_solution_clause] in Back.
    pose proof (hm_ranked_back_forall_view_valid _ _ _ _ _ _ _ _ _ _ Back)
      as View.
    simpl in View. destruct View as (k & w & _ & _ & Fact).
    pose proof (hm_ground_reflection_back_atom_view_valid
      _ _ _ _ _ _ _ _ _ _ Fact) as [_ Head].
    simpl in Head. inversion Head; subst. apply hm_ground_bool.
  - destruct (hm_guarded_spine_body_observe hb r n l
      (local ++ marked_solution_context rho (marked_translate_context hm_context))
      Empty_set (solution_environment rho closed_environment)
      (marked_solution_clause rho (marked_translate_clause type_var))
      hm_typeof (instantiate env (args3 expr names ty)) Back
      (fun B e g p head => hm_variable_rule_shape g p head)
      (hm_type_var_guarded_spine rho
        (solution_environment rho closed_environment)))
      as (k & C & e & g & head & Less & Shape & Head & Body).
    destruct Shape as (idx & ns & typ & Predicate & Goal & HeadShape).
    subst g head.
    unfold hm_open_variable_body in Body.
    pose proof (hm_ranked_exists_view_valid k r n l
      (local ++ marked_solution_context rho (marked_translate_context hm_context))
      C e _ Body) as Exists.
    simpl in Exists. destruct Exists as (he & w & _ & _ & Both).
    pose proof (hm_ranked_and_view_valid he r n l
      (local ++ marked_solution_context rho (marked_translate_context hm_context))
      (option C) (extend_environment w e) _ Both) as And.
    simpl in And. destruct And as (ha & ra & rb & _ & _ & Lookup & Binding).
    assert (Spec : hm_lookup_context_spec
      (local ++ marked_solution_context rho (marked_translate_context hm_context))).
    { now apply hm_lexical_lookup_context. }
    pose proof (hm_ground_reflection_ranked_lookup_index
      ha ra n l _ (option C) (extend_environment w e)
      (BVar (Some idx)) (BVar (Some ns)) (BVar None) Spec Lookup)
      as Index.
    simpl in Index. destruct Index as [j Index].
    unfold args3, hvar in Head. simpl in Head.
    inversion Head; subst. rewrite Index. apply hm_ground_var.
  - destruct (hm_ranked_lambda_focus_observe hb r n l
      (local ++ marked_solution_context rho (marked_translate_context hm_context))
      rho _ Back)
      as (C & e & body & ns & result & w1 & w2 & h3 & h4 & h5 & re & rf &
          Head & Less & E4 & E5 & Rank & W1 & W2 & Eq & ContextWF & EnvWF &
          Forall & TypeProof).
    set (ee := extend_environment (EVar (n, S l))
      (extend_environment w2 (extend_environment w1 e))).
    set (c := {| marked_binders := option (option (option C));
      marked_body := MDAtom hm_binding
        (Con (BVar None) (BVar (Some (Some None))));
      marked_env := ee |}).
    assert (Local' : forall c0, In c0 (c :: local) ->
      exists key, hm_environment_keyed_tree key (marked_env c0)
        (marked_body c0)).
    { intros c0 [<-|Member].
      - exists (n, S l). unfold c, ee. simpl. split; [reflexivity|].
        eexists. reflexivity.
      - now apply Local. }
    change (ranked_uniform h5 rf (S n) (S l)
      ((c :: local) ++ marked_solution_context rho
        (marked_translate_context hm_context))
      (option (option (option C))) ee
      (MGAtom hm_typeof
        (args3 (BVar (Some (Some (Some body))))
          (hcons (BVar None) (BVar (Some (Some (Some ns)))))
          (BVar (Some None))))) in TypeProof.
    pose proof (H h5 ltac:(lia) rf (S n) (S l) rho (c :: local)
      (option (option (option C))) ee
      (BVar (Some (Some (Some body))))
      (hcons (BVar None) (BVar (Some (Some (Some ns)))))
      (BVar (Some None)) Local' TypeProof) as Ground.
    unfold ee in Ground. simpl in Ground.
    unfold args3, hlam in Head. simpl in Head.
    inversion Head; subst. now apply hm_ground_lam.
  - destruct (hm_ranked_application_focus_observe hb r n l
      (local ++ marked_solution_context rho (marked_translate_context hm_context))
      rho _ Back)
      as (fn & arg & ns & result & w & ha & ra & rb & Head & Less &
          Rank & Witness & Fn & Arg).
    pose proof (H ha ltac:(lia) ra n l rho local Empty_set closed_environment
      fn ns (tarrow w result) Local Fn) as GFn.
    pose proof (H ha ltac:(lia) rb n l rho local Empty_set closed_environment
      arg ns w Local Arg) as GArg.
    rewrite !PureUniformStructural.instantiate_runtime in GFn, GArg.
    unfold args3 in Head. simpl in Head.
    injection Head as ExprEq NamesEq TypeEq.
    rewrite ExprEq. now apply hm_ground_app.
  - destruct (hm_ranked_pair_focus_observe hb r n l
      (local ++ marked_solution_context rho (marked_translate_context hm_context))
      rho _ Back)
      as (left & right & ns & result & w1 & w2 & h3 & h4 & re & rp &
          ra & rb & Head & Less & Height4 & Rank3 & Rank4 & W1 & W2 &
          Eq & Left & Right).
    pose proof (H h4 ltac:(lia) ra n l rho local Empty_set closed_environment
      left ns w1 Local Left) as GLeft.
    pose proof (H h4 ltac:(lia) rb n l rho local Empty_set closed_environment
      right ns w2 Local Right) as GRight.
    rewrite !PureUniformStructural.instantiate_runtime in GLeft, GRight.
    unfold args3 in Head. simpl in Head.
    injection Head as ExprEq NamesEq TypeEq.
    rewrite ExprEq. now apply hm_ground_pair.
  - destruct (hm_ranked_let_focus_observe hb r n l
      (local ++ marked_solution_context rho (marked_translate_context hm_context))
      rho _ Back)
      as (C & e & value & body & ns & result & k & h1 & h2 & hc & rq & rk & w &
          Head & Less & E1 & E2 & E3 & Rank & LessQ & LessK & ContextWF &
          EnvWF & Body & Witness & Query & Cont).
    set (ee := extend_environment w (extend_environment (EVar (n, S l)) e)).
    set (law := marked_law 1
      (MGAtom hm_typeof
        (args3 (BVar (Some (Some (Some value))))
          (BVar (Some (Some (Some ns)))) (BVar None)))
      (MDAtom hm_binding (Con (BVar (Some (Some None))) (BVar None)))).
    set (c := {| marked_binders := option (option C);
      marked_body := law; marked_env := ee |}).
    assert (Local' : forall c0, In c0 (c :: local) ->
      exists key, hm_environment_keyed_tree key (marked_env c0)
        (marked_body c0)).
    { intros c0 [<-|Member].
      - exists (n, S l).
        unfold c, law, ee.
        cbn [marked_law marked_guard_close marked_guard
          hm_environment_keyed_tree].
        intros z. simpl. split; [reflexivity|]. eexists. reflexivity.
      - now apply Local. }
    change (ranked_uniform (S hc) rq (S n) (S l)
      (local ++ marked_solution_context rho (marked_translate_context hm_context))
      (option (option C)) ee
      (MGAtom hm_typeof
        (args3 (BVar (Some (Some value))) (BVar (Some (Some ns)))
          (BVar None)))) in Query.
    change (ranked_uniform hc rk (S n) (S l)
      ((c :: local) ++ marked_solution_context rho
        (marked_translate_context hm_context))
      (option (option C)) ee
      (MGAtom hm_typeof
        (args3 (BVar (Some (Some body)))
          (hcons (BVar (Some None)) (BVar (Some (Some ns))))
          (BVar (Some (Some result)))))) in Cont.
    pose proof (H (S hc) ltac:(lia) rq (S n) (S l) rho local
      (option (option C)) ee (BVar (Some (Some value)))
      (BVar (Some (Some ns))) (BVar None) Local Query) as GValue.
    pose proof (H hc ltac:(lia) rk (S n) (S l) rho (c :: local)
      (option (option C)) ee (BVar (Some (Some body)))
      (hcons (BVar (Some None)) (BVar (Some (Some ns))))
      (BVar (Some (Some result))) Local' Cont) as GBody.
    unfold ee in GValue, GBody. simpl in GValue, GBody.
    unfold args3, hlet in Head. simpl in Head.
    inversion Head; subst. now apply hm_ground_let.
Qed.

(** При факторизации в направлении управляемого вывода ground-образ
    исходного решения неподвижен для остаточной подстановки и поэтому
    совпадает с образом принципального решения. *)
Lemma hm_ground_reflection_guided_factor :
    forall p pi mu gamma expr F,
    RulePreparationSymbolicInterface.symbolic_factor p pi mu gamma ->
    ids_below p expr ->
    hm_ground_expression (instance mu expr) ->
    instance pi expr = F ->
    instance mu expr = F.
Proof.
  intros p pi mu gamma expr F Factor Below Ground Image.
  assert (Same : instance gamma (instance mu expr) = instance pi expr).
  { rewrite instance_compose.
    apply instance_same_below with (n := p); [exact Below|exact Factor]. }
  rewrite (hm_ground_expression_instance _ Ground gamma) in Same.
  congruence.
Qed.
