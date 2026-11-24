From Stdlib Require Import List Arith Lia Wf_nat.
Import ListNotations.
Require Import Terms Store Pure.PureFormulas Pure.PureSolution
  HM.Program.HMProgram HM.Lexical.HMLexical HM.Lexical.HMLexicalReplay
  HM.Lexical.HMLexicalLookup HM.Lexical.HMLexicalStack
  HM.Constraints.HMConstraintsExtraction HM.Constraints.HMConstraintsLayout
  HM.Constraints.HMConstraintsCanonical HM.Constraints.HMConstraintsObservation
  HM.Cover.HMCover HM.Cover.HMCoverPrefix
  HM.Cover.Paired.HMCoverPairedRealBinding
  HM.Cover.Paired.HMCoverPairedTyping
  HM.Lexical.HMLexicalLookupReplay
  HM.Lexical.HMLexicalHeads
  Pure.Uniform.PureUniformStructural
  Unification.Unification Rule.Reduction.Ranked.RuleReductionRankedUniform
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGU
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant.
Require Rule.RuleFormulas Rule.Preparation.RulePreparationSymbolicInterface
  Rule.Preparation.RulePreparationSymbolicGeneralization
  Rule.Search.Completeness.RuleSearchCompleteness.

Module RF := RuleFormulas.
Module SI := RulePreparationSymbolicInterface.
Module SG := RulePreparationSymbolicGeneralization.
Module SC := RuleSearchCompleteness.

(** * Парная индукция по настоящему HM-выводу *)

(** Локальный шаг связывания теперь сочетается со случаями типизации в
    индукции по высоте настоящего вывода. Пара контекстов различается
    заменой одного закона на фактическую производную; сохранённые кадры
    могут обращаться к захваченным подсредам. Все условия секции, включая
    принципиальность указанной системы и корректность наблюдаемого стека,
    общие для последующей теоремы и не выводятся правилами типизации. *)

Section PairedTyping.
  Context {B : Type} (env : environment (hm_cover_let_binders B)).
  Context (ctx : RF.context) (names : list variable) (actual : marked_context)
    (frames : list hm_constraint_frame) (law : marked_closure)
    (key : variable) (value : runtime_term) (old old_level : nat)
    (alpha rho pi delta mu gamma : variable -> runtime_term)
    (slot : variable) (start : nat) (layout : hm_layout_result)
    (vs : list variable) (a' : RF.goal (hm_cover_let_binders B))
    (d' : RF.clause (hm_cover_let_binders B)) (matching : StoreImpl.t)
    (factor_bound : nat).

  Context (Stack : hm_lexical_stack names actual) (Fresh : ~ In key names)
    (Law : HMConstraintsExtraction.hm_lexical_law_at names key value
      (marked_env law) (marked_body law))
    (Scope : hm_layout_wellscoped frames value)
    (Layout : hm_layout_expr frames value (LVar slot) start old_level layout)
    (SlotLevel : snd slot = old_level) (SlotStart : fst slot < start)
    (SlotFresh : ~ In slot (hm_observed_frames_support frames))
    (Frames : forall x, In x (hm_observed_frames_support frames) -> fst x < start)
    (Scoped : scoped_instance rho)
    (Canon : symbolic_canonical_shape (fst slot) alpha)
    (Abs : guided_absorbs rho alpha)
    (Observed : hm_observed_stack rho names frames actual)
    (ObservedWF : exists b, context_wf b old_level (erase_context actual))
    (Linear : hm_layout_stack_linear frames)
    (ExprBound : ids_below (fst slot) (instantiate env v5))
    (RhoExpr : instance rho (instantiate env v5) = value)
    (Prepare : SC.symbolic_prepare old old_level alpha env
      (@hm_cover_let_query B) 1 (@hm_cover_let_premise B)
      (@hm_cover_let_binding B) = Some (vs, a', d', matching))
    (Matcher : forall v, In v vs -> StoreImpl.lookup v matching = Some (LVar slot))
    (AlphaFactor : SI.symbolic_factor old mu alpha mu)
    (NamesBound : ids_below old (instantiate env v3))
    (Names : instance alpha (instantiate env v3) = hm_names names)
    (MuExpr : instance mu (instantiate env v5) = value)
    (Key : env (Some None) = EVar key)
    (Slot : instantiate env v0 = LVar slot)
    (ContextWF : RF.context_wf (fst slot) old_level ctx)
    (FactorBound : fst slot < factor_bound)
    (FactorRho : SI.symbolic_factor factor_bound rho pi delta)
    (FactorGamma : SI.symbolic_factor factor_bound pi mu gamma)
    (Principal : forall model, scoped_instance model -> guided_absorbs model alpha ->
      equations_model model ((instantiate env v5, value) :: hm_layout_work layout) ->
      exists epsilon, scoped_instance epsilon /\
        SI.symbolic_factor factor_bound model pi epsilon).

  Let beta := fun x => instance delta (gamma x).
  Let derived : marked_closure :=
    {| marked_binders := hm_cover_let_binders B;
       marked_body := marked_solution_clause beta
         (marked_translate_clause
           (SG.symbolic_derived mu (fun x => StoreImpl.lookup x matching) env
             (@hm_cover_let_query B) a' d' vs ctx));
       marked_env := solution_environment beta env |}.

  (** Каждая активная среда включена в полный стек, но её порядок не
      отождествляется с порядком стека. Мир и граница сохраняются точно;
      все семь случаев рассматривают фактический сфокусированный вывод. *)
  Theorem hm_cover_paired_typing_induction :
      forall h r n l keys prefix active F typ,
      hm_cover_lexical_prefix (key :: names) keys prefix ->
      incl active (keys ++ key :: names) ->
      old_level <= l -> guided_fresh_frame old 1 old_level mu ->
      context_wf n l (erase_context
        (prefix ++ law :: actual ++
          marked_solution_context rho (marked_translate_context hm_context))) ->
      closure_wf n l (erase_closure derived) ->
      hm_ground_expression F ->
      ranked_uniform h r n l
        (prefix ++ law :: actual ++
          marked_solution_context rho (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 F (hm_names active) typ)) ->
      exists h' r', r' <= r /\
        ranked_uniform h' r' n l
          (prefix ++ derived :: actual ++
            marked_solution_context rho (marked_translate_context hm_context))
          Empty_set closed_environment
          (MGAtom hm_typeof (args3 F (hm_names active) typ)).
  Proof.
    intros h. induction h as [h IH] using lt_wf_ind.
    intros r n l keys prefix active F typ Prefix Included Level MuFresh
      SourceWF DerivedWF Ground D.
    assert (LawAt : HMLexicalStack.hm_lexical_law_at names key value
      (marked_env law) (marked_body law)).
    { destruct law as [C body lawenv].
      destruct body; cbn [HMConstraintsExtraction.hm_lexical_law_at
        marked_env marked_body] in Law; try contradiction.
      change (hm_ground_expression value /\ forall w,
        hm_lexical_law_instance names key value w
          (extend_environment w lawenv) body). exact Law. }
    pose proof (hm_cover_prefix_source_lexical names keys prefix actual law key
      value Prefix Stack Fresh LawAt) as FullStack.
    assert (Focus : exists hb d, h = S hb /\ In d hm_typing_clauses /\
      ranked_uniform_back hb r n l
        (prefix ++ law :: actual ++
          marked_solution_context rho (marked_translate_context hm_context))
        Empty_set (solution_environment rho closed_environment)
        (marked_solution_clause rho (marked_translate_clause d))
        hm_typeof (instantiate closed_environment
          (args3 F (hm_names active) typ))).
    { pose proof (hm_lexical_incl_typeof_program_focus h r n l rho []
        (keys ++ key :: names) (prefix ++ law :: actual)
        Empty_set closed_environment (args3 F (hm_names active) typ)
        FullStack ltac:(intros c H; contradiction)) as Focus.
      cbn in Focus. rewrite <- app_assoc in Focus. now apply Focus. }
    destruct Focus as (hb & d & Height & Program & Back).
    subst h. unfold hm_typing_clauses in Program. simpl in Program.
    destruct Program as [Int|[Bool|Rules]].
    - subst d. exists (S hb), r. split; [lia|].
      change (ranked_uniform (S hb) r n l
        (prefix ++ (derived :: (actual ++
          marked_solution_context rho (marked_translate_context hm_context))))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 F (hm_names active) typ))).
      replace (prefix ++ derived :: actual ++
        marked_solution_context rho (marked_translate_context hm_context))
        with ((prefix ++ derived :: actual) ++
          marked_solution_context rho (marked_translate_context hm_context))
        by (rewrite <- app_assoc; reflexivity).
      eapply hm_cover_paired_static_fact with (d := type_int);
        [unfold hm_program; simpl; auto| |exact Back].
      simpl. exact I.
    - subst d. exists (S hb), r. split; [lia|].
      change (ranked_uniform (S hb) r n l
        (prefix ++ (derived :: (actual ++
          marked_solution_context rho (marked_translate_context hm_context))))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 F (hm_names active) typ))).
      replace (prefix ++ derived :: actual ++
        marked_solution_context rho (marked_translate_context hm_context))
        with ((prefix ++ derived :: actual) ++
          marked_solution_context rho (marked_translate_context hm_context))
        by (rewrite <- app_assoc; reflexivity).
      eapply hm_cover_paired_static_fact with (d := type_bool);
        [unfold hm_program; simpl; auto| |exact Back].
      simpl. exact I.
    - destruct Rules as [Var|[Lam|[App|[Pair|[Let|Impossible]]]]];
        try contradiction; subst d.
      + eapply hm_cover_paired_guarded_spine in Back.
        2: apply hm_type_var_guarded_spine.
        2: {
          intros C e g p head k Less Shape Predicate Head Body.
          destruct Shape as [idx [ns [ty [P [Goal HeadShape]]]]].
          subst p g head. rewrite instantiate_runtime in Head.
          destruct (hm_variable_head_decode C e idx ns ty F active typ
            Ground Head) as [index [Index Names']].
          unfold hm_open_variable_body in Body |- *.
          eapply hm_cover_paired_exists_step; [exact Body|].
          intros he w LessExists Witness Both.
          eapply hm_cover_paired_and_step; [exact Both| |].
          - intros branch rank LessBranch Lookup.
            exists branch, rank. split; [lia|].
            eapply (proj1 hm_lookup_replay_mutual _ _ _ _ _ _ _ _ Lookup
              (prefix ++ derived :: actual ++
                marked_solution_context rho (marked_translate_context hm_context))).
            + intros c Member.
              assert (Cases : In c (prefix ++ law :: actual) \/
                In c (marked_solution_context rho
                  (marked_translate_context hm_context))).
              { apply in_app_or. rewrite <- app_assoc. exact Member. }
              destruct Cases as [Local|Static].
              * destruct (hm_lexical_incl_stack_keyed _ _ FullStack c Local)
                  as [localkey [_ Keyed]].
                assert (NoLookup : ~ In hm_lookup (hm_marked_heads (marked_body c))).
                { eapply hm_keyed_tree_no_lookup_head. exact Keyed. }
                split; [now apply hm_lookup_replay_no_head|contradiction].
              * split.
                -- now apply hm_static_lookup_replay_shape with (rho := rho).
                -- intros _. apply in_or_app. right. simpl. right.
                   apply in_or_app. now right.
            + reflexivity.
          - intros branch rank LessBranch Binding.
            assert (ArgEq :
              instantiate (extend_environment w e)
                (Con (BVar None) (BVar (Some ty))) =
              instantiate closed_environment (Con w (e ty))).
            { simpl. now rewrite !instantiate_runtime. }
            assert (Closed : ranked_uniform branch rank n l
              (prefix ++ law :: actual ++
                marked_solution_context rho (marked_translate_context hm_context))
              Empty_set closed_environment
              (MGAtom hm_binding (Con w (e ty)))).
            { eapply hm_ranked_atom_instantiate_transport; eauto. }
            pose proof (hm_cover_paired_real_binding B env ctx prefix keys names
              actual frames law key value old old_level alpha rho pi delta mu gamma
              slot start layout vs a' d' matching factor_bound branch rank n l
              (Con w (e ty)) Prefix Stack Fresh Law SourceWF Scope Layout Level
              SlotLevel SlotStart SlotFresh Frames Scoped Canon Abs Observed
              ObservedWF Linear ExprBound RhoExpr Prepare Matcher MuFresh AlphaFactor
              NamesBound Names MuExpr Key Slot ContextWF FactorBound FactorRho
              FactorGamma Principal) as Cover.
            cbn zeta in Cover. fold beta derived in Cover.
            assert (LocalIH : forall captured, incl captured (keys ++ key :: names) ->
              forall F', hm_ground_expression F' -> forall w' k' rank', k' < branch ->
              ranked_uniform k' rank' n l
                (prefix ++ law :: actual ++
                  marked_solution_context rho (marked_translate_context hm_context))
                Empty_set closed_environment
                (MGAtom hm_typeof (args3 F' (hm_names captured) w')) ->
              exists k'' rank'', rank'' <= rank' /\
                ranked_uniform k'' rank'' n l
                  (prefix ++ derived :: actual ++
                    marked_solution_context rho (marked_translate_context hm_context))
                  Empty_set closed_environment
                  (MGAtom hm_typeof (args3 F' (hm_names captured) w'))).
            { intros captured Sub F' GF w' k' rank' Smaller Subproof.
              eapply (IH k' ltac:(lia) rank' n l keys prefix captured F' w');
                eauto. }
            destruct (Cover LocalIH Closed) as (height & rank' & Bound & Result).
            exists height, rank'. split; [exact Bound|].
            eapply hm_ranked_atom_instantiate_transport;
              [symmetry; exact ArgEq|exact Result].
        }
        destruct Back as (height & rank & Bound & Result).
        exists (S height), rank. split; [exact Bound|].
        eapply RU_atom with (c := hm_static_solved_closure rho type_var).
        * apply in_or_app. right. simpl. right. apply in_or_app. right.
          apply hm_static_solved_closure_member. unfold hm_program; simpl; tauto.
        * exact Result.
      + eapply hm_cover_paired_guarded_spine in Back.
        2: apply hm_type_lam_guarded_spine.
        2: {
          intros C e g p head k Less Shape Predicate Head Body.
          destruct Shape as [body [ns [result [P [Goal HeadShape]]]]].
          subst p g head. rewrite instantiate_runtime in Head.
          destruct (hm_lambda_head_decode C e body ns result F active typ
            Ground Head) as [GF Names'].
          unfold hm_open_lambda_body in Body |- *.
          eapply hm_cover_paired_exists_step; [exact Body|].
          intros h1 w1 Less1 Witness1 Body1.
          eapply hm_cover_paired_exists_step; [exact Body1|].
          intros h2 w2 Less2 Witness2 Body2.
          eapply hm_cover_paired_and_step; [exact Body2| |].
          - intros he rank LessEq Equal.
            exists he, rank. split; [lia|].
            eapply hm_ranked_eq_replay; exact Equal.
          - intros hf rank LessForall ForallProof.
            pose proof (hm_ranked_forall_view_valid hf rank n l
              (prefix ++ law :: actual ++
                marked_solution_context rho (marked_translate_context hm_context))
              _ _ _ ForallProof) as View.
            cbn [hm_ranked_forall_view] in View.
            destruct View as [ForallWF [ForallEnv [ForallGoal _]]].
            assert (TargetWF : context_wf n l (erase_context
              (prefix ++ derived :: actual ++
                marked_solution_context rho (marked_translate_context hm_context)))).
            { unfold erase_context in *.
              repeat rewrite map_app in ForallWF |- *.
              apply Forall_app in ForallWF as [PrefixWF TailWF].
              inversion TailWF; subst.
              apply Forall_app. split; [exact PrefixWF|].
              constructor; assumption. }
            eapply hm_cover_paired_forall_step; [exact ForallProof|exact TargetWF|].
            intros hi LessForallBody ImpliesProof.
            eapply hm_cover_paired_implies_step; [exact ImpliesProof|].
            intros ht LessImplies TypeProof.
            set (local := {| marked_binders := option (option (option C));
              marked_body :=
                MDAtom hm_binding (Con (BVar None) (BVar (Some (Some None))));
              marked_env := extend_environment (EVar (n, S l))
                (extend_environment w2 (extend_environment w1 e)) |}).
            assert (RootStack : hm_lexical_stack_incl (key :: names)
              (law :: actual)).
            { pose proof (hm_cover_prefix_source_lexical names [] [] actual law
                key value (hm_cover_prefix_empty _) Stack Fresh LawAt) as Root.
              exact Root. }
            assert (PrefixNew : hm_cover_lexical_prefix (key :: names)
              ((n, S l) :: keys) (local :: prefix)).
            { unfold local.
              eapply hm_cover_prefix_push_lambda
                with (root := law :: actual)
                  (suffix := marked_solution_context rho
                    (marked_translate_context hm_context)); eauto. }
            assert (NewSourceWF : context_wf (S n) (S l)
              (erase_context ((local :: prefix) ++ law :: actual ++
                marked_solution_context rho (marked_translate_context hm_context)))).
            { cbn [erase_context]. constructor.
              - unfold local, erase_closure, closure_wf. cbn.
                split.
                + intros [x|]; simpl.
                  * eapply (runtime_wf_mono _ n (S n) l (S l));
                      [lia|lia|apply ForallEnv].
                  * split; [unfold ids_below; simpl; intros i [E|[]]; subst; lia
                          |simpl; lia].
                + cbn [clause_wf formula_term_wf]. auto.
              - eapply (context_wf_mono _ n (S n) l (S l));
                  [lia|lia|exact ForallWF]. }
            assert (NewDerivedWF : closure_wf (S n) (S l) (erase_closure derived)).
            { eapply (closure_wf_mono (erase_closure derived) n (S n) l (S l));
                [lia|lia|exact DerivedWF]. }
            eapply hm_cover_paired_open_typeof with (h := ht)
              (F := e body) (names := (n, S l) :: active)
              (source := local :: prefix ++ law :: actual ++
                marked_solution_context rho (marked_translate_context hm_context))
              (target := local :: prefix ++ derived :: actual ++
                marked_solution_context rho (marked_translate_context hm_context)).
            + simpl. reflexivity.
            + simpl. now rewrite Names'.
            + intros Closed.
              eapply (IH ht ltac:(lia) rank (S n) (S l)
                ((n, S l) :: keys) (local :: prefix)
                ((n, S l) :: active) (e body)); eauto.
              intros x [Equal|Used]; [now left|right; now apply Included].
            + exact TypeProof.
        }
        destruct Back as (height & rank & Bound & Result).
        exists (S height), rank. split; [exact Bound|].
        eapply RU_atom with (c := hm_static_solved_closure rho type_lam).
        * apply in_or_app. right. simpl. right. apply in_or_app. right.
          apply hm_static_solved_closure_member. unfold hm_program; simpl; tauto.
        * exact Result.
      + destruct (hm_cover_paired_type_app_back hb r n l rho
          (prefix ++ law :: actual ++
            marked_solution_context rho (marked_translate_context hm_context))
          (prefix ++ derived :: actual ++
            marked_solution_context rho (marked_translate_context hm_context))
          active F typ Ground) as (height & rank & Bound & Result).
        * intros F' GF w k rank' Less Branch.
          eapply (IH k ltac:(lia) rank' n l keys prefix active F' w);
            eauto.
        * exact Back.
        * exists (S height), rank. split; [exact Bound|].
          eapply RU_atom with (c := hm_static_solved_closure rho type_app).
          -- apply in_or_app. right. simpl. right. apply in_or_app. right.
             apply hm_static_solved_closure_member. unfold hm_program; simpl; tauto.
          -- exact Result.
      + destruct (hm_cover_paired_type_pair_back hb r n l rho
          (prefix ++ law :: actual ++
            marked_solution_context rho (marked_translate_context hm_context))
          (prefix ++ derived :: actual ++
            marked_solution_context rho (marked_translate_context hm_context))
          active F typ Ground) as (height & rank & Bound & Result).
        * intros F' GF w k rank' Less Branch.
          eapply (IH k ltac:(lia) rank' n l keys prefix active F' w);
            eauto.
        * exact Back.
        * exists (S height), rank. split; [exact Bound|].
          eapply RU_atom with (c := hm_static_solved_closure rho type_pair).
          -- apply in_or_app. right. simpl. right. apply in_or_app. right.
             apply hm_static_solved_closure_member. unfold hm_program; simpl; tauto.
          -- exact Result.
      + eapply hm_cover_paired_guarded_spine in Back.
        2: apply hm_type_let_guarded_spine.
        2: {
          intros C e g p head k Less Shape Predicate Head Body.
          destruct Shape as [v [body [ns [result [P [Goal HeadShape]]]]]].
          subst p g head. rewrite instantiate_runtime in Head.
          destruct (hm_let_head_decode C e v body ns result F active typ
            Ground Head) as [GF [GX Names']].
          unfold hm_open_let_body in Body |- *.
          pose proof (hm_ranked_forall_view_valid k r n l
            (prefix ++ law :: actual ++
              marked_solution_context rho (marked_translate_context hm_context))
            _ _ _ Body) as View.
          cbn [hm_ranked_forall_view] in View.
          destruct View as [ForallWF [ForallEnv [ForallGoal _]]].
          assert (TargetWF : context_wf n l (erase_context
            (prefix ++ derived :: actual ++
              marked_solution_context rho (marked_translate_context hm_context)))).
          { unfold erase_context in *.
            repeat rewrite map_app in ForallWF |- *.
            apply Forall_app in ForallWF as [PrefixWF TailWF].
            inversion TailWF; subst.
            apply Forall_app. split; [exact PrefixWF|].
            constructor; assumption. }
          eapply hm_cover_paired_forall_step; [exact Body|exact TargetWF|].
          intros h1 LessForall ExistsProof.
          eapply hm_cover_paired_exists_step; [exact ExistsProof|].
          intros h2 w LessExists Witness Both.
          eapply hm_cover_paired_and_step; [exact Both| |].
          - intros hq rank LessQuery Query.
            eapply hm_cover_paired_open_typeof with (h := hq)
              (F := e v) (names := active)
              (source := prefix ++ law :: actual ++
                marked_solution_context rho (marked_translate_context hm_context))
              (target := prefix ++ derived :: actual ++
                marked_solution_context rho (marked_translate_context hm_context)).
            + simpl. reflexivity.
            + simpl. exact Names'.
            + intros Closed.
              eapply (IH hq ltac:(lia) rank (S n) (S l)
                keys prefix active (e v)).
              * exact Prefix.
              * exact Included.
              * lia.
              * exact MuFresh.
              * eapply (context_wf_mono _ n (S n) l (S l));
                  [lia|lia|exact ForallWF].
              * eapply (closure_wf_mono (erase_closure derived) n (S n) l (S l));
                  [lia|lia|exact DerivedWF].
              * exact GF.
              * exact Closed.
            + exact Query.
          - intros hk rank LessImplies ImpliesProof.
            eapply hm_cover_paired_implies_step; [exact ImpliesProof|].
            intros ht LessBody TypeProof.
            set (e2 := extend_environment w
              (extend_environment (EVar (n, S l)) e)).
            set (nestedlaw := marked_law 1
              (MGAtom hm_typeof
                (args3 (BVar (Some (Some (Some v))))
                  (BVar (Some (Some (Some ns)))) (BVar None)))
              (MDAtom hm_binding (Con (BVar (Some (Some None))) (BVar None)))).
            set (local := {| marked_binders := option (option C);
              marked_body := nestedlaw; marked_env := e2 |}).
            assert (NestedLaw : hm_lexical_law active (n, S l)
              (marked_env local) (marked_body local)).
            { unfold local, nestedlaw, e2.
              eapply hm_marked_rule_law_lexical
                with (value := BVar (Some (Some v)))
                     (names := BVar (Some (Some ns)))
                     (b := Some None) (F := e v); simpl; eauto. }
            assert (NewPrefix : hm_cover_lexical_prefix (key :: names)
              ((n, S l) :: keys) (local :: prefix)).
            { eapply hm_cover_prefix_law with (captured := active).
              - exact Prefix.
              - eapply hm_lexical_incl_stack_fresh_eigen
                  with (stack := prefix ++ law :: actual) (l := l).
                + exact FullStack.
                + unfold erase_context in *.
                  repeat rewrite map_app in ForallWF |- *.
                  apply Forall_app in ForallWF as [PW Tail].
                  cbn in Tail |- *. repeat rewrite map_app in Tail.
                  inversion Tail; subst.
                  match goal with
                  | H : Forall _ (map erase_closure actual ++ _) |- _ =>
                      apply Forall_app in H as [RW SW]
                  end.
                  apply Forall_app. split; [exact PW|]. constructor; assumption.
              - exact Included.
              - exact NestedLaw. }
            assert (NewSourceWF : context_wf (S n) (S l)
              (erase_context ((local :: prefix) ++ law :: actual ++
                marked_solution_context rho (marked_translate_context hm_context)))).
            { cbn [erase_context]. constructor.
              - unfold local, erase_closure, closure_wf. cbn.
                split.
                + unfold e2. intros [[x|]|]; simpl.
                  * eapply (runtime_wf_mono _ n (S n) l (S l));
                      [lia|lia|apply ForallEnv].
                  * split; [unfold ids_below; simpl; intros i [E|[]]; subst; lia
                          |simpl; lia].
                  * exact Witness.
                + unfold nestedlaw.
                  cbn [marked_law marked_guard_close marked_guard erase_clause
                    erase_goal clause_wf goal_wf formula_term_wf]. auto.
              - eapply (context_wf_mono _ n (S n) l (S l));
                  [lia|lia|exact ForallWF]. }
            assert (NewDerivedWF : closure_wf (S n) (S l) (erase_closure derived)).
            { eapply (closure_wf_mono (erase_closure derived) n (S n) l (S l));
                [lia|lia|exact DerivedWF]. }
            eapply hm_cover_paired_open_typeof with (h := ht)
              (F := e body) (names := (n, S l) :: active)
              (source := local :: prefix ++ law :: actual ++
                marked_solution_context rho (marked_translate_context hm_context))
              (target := local :: prefix ++ derived :: actual ++
                marked_solution_context rho (marked_translate_context hm_context)).
            + simpl. reflexivity.
            + simpl. now rewrite Names'.
            + intros Closed.
              eapply (IH ht ltac:(lia) rank (S n) (S l)
                ((n, S l) :: keys) (local :: prefix)
                ((n, S l) :: active) (e body)); eauto.
              intros x [Equal|Used]; [now left|right; now apply Included].
            + exact TypeProof.
        }
        destruct Back as (height & rank & Bound & Result).
        exists (S height), rank. split; [exact Bound|].
        eapply RU_atom with (c := hm_static_solved_closure rho type_let).
        * apply in_or_app. right. simpl. right. apply in_or_app. right.
          apply hm_static_solved_closure_member. unfold hm_program; simpl; tauto.
        * exact Result.
  Qed.
End PairedTyping.
