From Stdlib Require Import List Lia.
Import ListNotations.
Require Import Terms Kripke Streams Pure.PureFormulas Pure.PureSemantics
  Pure.Search.PureSearchInvariants Unification.Unification.
Require Export Substitution.SubstitutionSemantics.
Require Export Pure.PureUnificationSemantics.
Require Export Pure.PureStoreSemantics.

(** * Корректность чистого поиска

    В [PureSearch] мы описали переходы, а в [PureSearchProgress] построили
    исполнение корректного листа. Теперь спросим, что означает появившийся
    ответ. Сначала свяжем его с конечным префиксом, затем интерпретируем
    выходное хранилище в модели Крипке и перенесём денотацию назад к запросу.
    Проекция на наблюдаемые переменные рассматривается отдельно в
    [PureSearchProjection].
    Корректность не утверждает полноты, завершения поиска или существования ответа. *)


(** Появление ответа в потоке означает достижимость шага, выдавшего его;
    индукция по конечному свидетельству принадлежности не требует завершения
    всего исполнения. *)
Lemma executes_answer_reaches : forall trace out,
    in_stream (Answer out) trace -> forall tree,
    executes (Running tree) trace ->
    exists reached next, tree_reaches tree reached /\
      step reached (Answer out) next.
Proof.
  intros trace out In; induction In as [x rest|x head rest In IH];
    intros tree Ex.
  - inversion Ex; subst. exists tree, next. split; [constructor|assumption].
  - inversion Ex; subst. destruct next as [|tree'].
    + match goal with H : executes Stop _ |- _ => inversion H; subst end.
      inversion In.
    + match goal with H : executes (Running tree') rest |- _ =>
        destruct (IH tree' H) as [reached [next' [R S]]] end.
      exists reached, next'. split; [eapply Reaches_step; eauto|exact S].
Qed.


Section RelationalSemantics.
  Context (M : kripke_model).

  Local Notation update_eigen_at := (PureSemanticsCore.update_eigen_at M).
  Local Notation environment_valuation := (PureSemanticsContext.environment_valuation M).
  Local Notation closure_valuation := (PureSemanticsContext.closure_valuation M).
  Local Notation forces_closure := (PureSemanticsContext.forces_closure M).
  Local Notation forces_context := (PureSemanticsContext.forces_context M).
  Local Notation environment_valuation_agrees :=
    (PureSemanticsContext.environment_valuation_agrees M).
  Local Notation forces_context_future := (PureSemanticsContext.forces_context_future M).
  Local Notation formula_support_agrees := (PureSemanticsSupport.formula_support_agrees M).
  Local Notation formula_free_agrees_components :=
    (PureSemanticsSupport.formula_free_agrees_components M).
  Local Notation realizes := (SubstitutionSemantics.realizes M).
  Local Notation projection_holds := (SubstitutionSemantics.projection_holds M).
  Local Notation projection_represents_store :=
    (SubstitutionSemantics.projection_represents_store M).
  Local Notation unify_realizes := (PureUnificationSemantics.unify_realizes M).
  Local Notation equality_answer_sound :=
    (PureUnificationSemantics.equality_answer_sound M).
  Local Notation environment_cons_goal := (PureSemanticsContext.environment_cons_goal M).
  Local Notation environment_cons_clause :=
    (PureSemanticsContext.environment_cons_clause M).
  Local Notation supported_environment_values :=
    (PureSemanticsContext.supported_environment_values M).
  Local Notation supported_context_agrees :=
    (PureSemanticsContext.supported_context_agrees M).
  Local Notation realizes_environment_valuation :=
    (PureStoreSemantics.realizes_environment_valuation M).
  Local Notation supported_store_realizes :=
    (PureStoreSemantics.supported_store_realizes M).
  Local Notation lifted_valuation := (PureStoreSemantics.lifted_valuation M).
  Local Notation lifted_valuation_realizes :=
    (PureStoreSemantics.lifted_valuation_realizes M).
  Local Notation lifted_valuation_in := (PureStoreSemantics.lifted_valuation_in M).
  Local Notation lifted_runtime_low := (PureStoreSemantics.lifted_runtime_low M).
  Local Notation lifted_formula_agrees :=
    (PureStoreSemantics.lifted_formula_agrees M).
  Local Notation lifted_context := (PureStoreSemantics.lifted_context M).

  (** ** Денотации узлов поиска

      Денотация листа читается в обратном направлении: всякая допустимая
      реализация выхода реализует и вход; если при ней истинен контекст, то
      истинна и цель. Квантификация по мирам и оценкам понадобится при переходе
      под импликацию и универсальный квантор. *)
  Definition leaf_denotation {B} d (env : environment B) (g : goal B)
      s out : Prop :=
    forall w (rho : valuation M Empty_set), valuation_in M w rho ->
      realizes rho (store out) ->
      realizes rho (store s) /\
      (forces_context w rho d ->
       forces_goal M w (environment_valuation rho env) g).

  (** Денотация обратной цепочки дополнительно предполагает истинность
      выбранной программной формулы и заключает истинность целевого атома. *)
  Definition backchain_denotation {B} d (env : environment B)
      (clause : clause B) p target s out : Prop :=
    forall w (rho : valuation M Empty_set), valuation_in M w rho ->
      realizes rho (store out) ->
      realizes rho (store s) /\
      (forces_context w rho d ->
       forces_clause M w (environment_valuation rho env) clause ->
       predicate M p (eval_runtime M rho target) w).

  (** Денотация выбора требует истинности исходного и оставшегося контекстов;
      при реализации выхода она обеспечивает вход и целевой предикат. *)
  Definition select_denotation d remaining p target s out : Prop :=
    forall w (rho : valuation M Empty_set), valuation_in M w rho ->
      realizes rho (store out) ->
      realizes rho (store s) /\
      (forces_context w rho d -> forces_context w rho remaining ->
       predicate M p (eval_runtime M rho target) w).

  (** Продолжение интерпретируется как лист с сохранёнными контекстом,
      окружением и целью, начиная с переданного состояния. *)
  Definition continuation_denotation (k : continuation) s out : Prop :=
    leaf_denotation (cont_context k) (cont_env k) (cont_goal k) s out.


  (** Денотация дерева комбинирует локальные денотации: сумма означает выбор
      ветви, произведение — существование общего промежуточного состояния.
      Это интерпретация конструкторов дерева, а не определение исполнения. *)
  Fixpoint tree_denotation (tree : search_tree) (out : state) : Prop :=
    match tree with
    | Leaf d env _ g s => leaf_denotation d env g s out
    | Select d remaining _ p target s =>
        select_denotation d remaining p target s out
    | Backchain d env _ clause p target s =>
        backchain_denotation d env clause p target s out
    | Sum lhs rhs => tree_denotation lhs out \/ tree_denotation rhs out
    | Product lhs k => exists mid, tree_denotation lhs mid /\
        continuation_denotation k mid out
    end.

  (** Возобновлённое продолжение и само продолжение имеют одинаковую
      денотацию непосредственно по определению. *)
  Lemma resume_denotation : forall k s out,
      tree_denotation (resume k s) out <-> continuation_denotation k s out.
  Proof. reflexivity. Qed.

  (** Истинная цель выдаёт неизменённое состояние: её семантика тривиальна. *)
  Lemma true_answer_denotation : forall B d (env : environment B) s,
      leaf_denotation d env GTrue s s.
  Proof. intros B d env s w rho V R; split; [exact R|intros; exact I]. Qed.

  (** Успешный шаг равенства денотационно корректен при нормализуемости выхода;
      применяются корректность унификации и согласованность окружения. *)
  Lemma equality_step_denotation : forall B d (env : environment B) a b s out,
      unify [(instantiate env a, instantiate env b)] s (Some out) ->
      store_normalizes (store out) ->
      leaf_denotation d env (GEq a b) s out.
  Proof.
    intros B d env a b s out U N w rho V R.
    pose proof (proj2 (realizes_environment_valuation B rho env (store out)) R)
      as RE.
    destruct (equality_answer_sound B w (environment_valuation rho env)
      env a b s out (environment_valuation_agrees B rho env) U N RE)
      as [Old Eq].
    split; [apply (proj1 (realizes_environment_valuation B rho env _));
      exact Old|auto].
  Qed.

  (** Успешное сопоставление с фактом корректно как шаг обратной цепочки;
      равенство аргументов получается из корректности унификации. *)
  Lemma backchain_fact_step_denotation :
    forall B d (env : environment B) p head target s out,
      unify [(instantiate env head, target)] s (Some out) ->
      store_normalizes (store out) ->
      backchain_denotation d env (DAtom p head) p target s out.
  Proof.
    intros B d env p head target s out U N w rho V R.
    pose proof (proj2 (realizes_environment_valuation B rho env (store out)) R)
      as RE.
    destruct (unify_realizes Empty_set rho _ _ _ U N R) as [Old Eq].
    inversion Eq as [|ab rest Head Tail]; subst; simpl in Head.
    split; [exact Old|]. intros C Fact; simpl in Fact.
    rewrite (instantiate_semantics M B head env
      (environment_valuation rho env) (environment_valuation_agrees B rho env))
      in Fact.
    rewrite (eval_runtime_logical_agrees M _ _ (environment_valuation rho env)
      rho (instantiate env head) (fun _ => eq_refl) (fun _ => eq_refl)) in Fact.
    now rewrite <- Head.
  Qed.

  (** После унификации головы и корректного решения тела истинная импликация
      даёт целевой атом; импликация применяется в текущем мире. *)
  Lemma backchain_implies_step_denotation :
    forall B d (env : environment B) body p head target s mid out,
      unify [(instantiate env head, target)] s (Some mid) ->
      store_normalizes (store mid) ->
      leaf_denotation d env body mid out ->
      backchain_denotation d env (DImplies body p head) p target s out.
  Proof.
    intros B d env body p head target s mid out U N L w rho V R.
    destruct (L w rho V R) as [RM Body].
    destruct (unify_realizes Empty_set rho _ _ _ U N RM) as [Old Eq].
    inversion Eq as [|ab rest Head Tail]; subst; simpl in Head.
    split; [exact Old|]. intros C Clause; simpl in Clause.
    specialize (Clause w (future_refl M w) (Body C)).
    rewrite (instantiate_semantics M B head env
      (environment_valuation rho env) (environment_valuation_agrees B rho env))
      in Clause.
    rewrite (eval_runtime_logical_agrees M _ _ (environment_valuation rho env)
      rho (instantiate env head) (fun _ => eq_refl) (fun _ => eq_refl)) in Clause.
    now rewrite <- Head.
  Qed.

  (** Денотация левой ветви влечёт денотацию суммы по определению дизъюнкции. *)
  Lemma sum_denotation_left : forall lhs rhs out,
      tree_denotation lhs out -> tree_denotation (Sum lhs rhs) out.
  Proof. simpl; auto. Qed.

  (** Денотация правой ветви влечёт денотацию суммы по определению дизъюнкции. *)
  Lemma sum_denotation_right : forall lhs rhs out,
      tree_denotation rhs out -> tree_denotation (Sum lhs rhs) out.
  Proof. simpl; auto. Qed.

  (** Перестановка ветвей суммы сохраняет денотацию коммутативностью «или». *)
  Lemma sum_denotation_rotate : forall lhs rhs out,
      tree_denotation (Sum rhs lhs) out -> tree_denotation (Sum lhs rhs) out.
  Proof. simpl; tauto. Qed.

  (** Денотации первого множителя и возобновлённого продолжения дают денотацию
      произведения с тем же промежуточным состоянием. *)
  Lemma product_denotation_resume : forall lhs k mid out,
      tree_denotation lhs mid -> tree_denotation (resume k mid) out ->
      tree_denotation (Product lhs k) out.
  Proof. simpl; intros; exists mid; auto. Qed.

  (** Обратное включение денотаций первого множителя поднимается на всё
      произведение, не меняя промежуточного состояния и продолжения. *)
  Lemma product_denotation_map : forall lhs lhs' k out,
      (forall mid, tree_denotation lhs' mid -> tree_denotation lhs mid) ->
      tree_denotation (Product lhs' k) out ->
      tree_denotation (Product lhs k) out.
  Proof. simpl; intros lhs lhs' k out H [mid [L K]]; exists mid; auto. Qed.


  (** ** Структурная денотация и шаги

      Обычной денотации недостаточно для индукции по исполнению произведения:
      её промежуточный свидетель не обязан быть достижимым ответом. Поэтому
      усилим её, потребовав корректности промежуточного состояния и продолжения
      на его границе. Эти свидетельства затем можно забыть, но при обратном
      переносе денотации они позволяют применить индукционное предположение. *)
  Fixpoint structural_denotation (tree : search_tree) (out : state) : Prop :=
    match tree with
    | Leaf d env _ g s => leaf_denotation d env g s out
    | Select d remaining _ p target s =>
        select_denotation d remaining p target s out
    | Backchain d env _ clause p target s =>
        backchain_denotation d env clause p target s out
    | Sum lhs rhs => structural_denotation lhs out \/ structural_denotation rhs out
    | Product lhs k => exists mid, state_wf mid /\
        continuation_wf (next_id mid) k /\ structural_denotation lhs mid /\
        continuation_denotation k mid out
    end.

  (** Забывание структурных условий даёт обычную денотацию; индукция по дереву
      отбрасывает дополнительные свидетельства в произведении. *)
  Lemma structural_denotation_forget : forall t out,
      structural_denotation t out -> tree_denotation t out.
  Proof.
    induction t; simpl; intros out H; try exact H.
    - destruct H; [left; apply IHt1|right; apply IHt2]; assumption.
    - destruct H as [mid [_ [_ [L K]]]]. exists mid; split; auto.
  Qed.

  (** Ответ левого множителя с последующим ответом возобновлённого продолжения
      образует структурную денотацию произведения. Корректность промежуточного
      состояния и границы следует из структурного сохранения шага. *)
  Lemma structural_product_answer_resume : forall lhs k bound mid next out,
      tree_structural bound (Product lhs k) ->
      step lhs (Answer mid) next -> structural_denotation lhs mid ->
      structural_denotation (resume k mid) out ->
      structural_denotation (Product lhs k) out.
  Proof.
    intros lhs k bound mid next out [inner [B [T K]]] S L R.
    destruct (structural_step lhs (Answer mid) next inner T S)
      as [_ [W I]].
    simpl in R |- *. exists mid. split; [exact W|]. split.
    - eapply continuation_wf_mono; eauto.
    - split; assumption.
  Qed.

  (** Структурную денотацию множителя можно заменить обратным включением,
      применимым к корректным промежуточным состояниям и продолжению. *)
  Lemma structural_product_map : forall lhs lhs' k out,
      (forall mid, state_wf mid -> continuation_wf (next_id mid) k ->
        structural_denotation lhs' mid -> structural_denotation lhs mid) ->
      structural_denotation (Product lhs' k) out ->
      structural_denotation (Product lhs k) out.
  Proof.
    simpl; intros lhs lhs' k out H [mid [W [K [L R]]]].
    exists mid. split; [exact W|]. split; [exact K|]. split; auto.
  Qed.

  (** Семантика шага состоит из двух независимых обязательств. Если поиск
      продолжается, денотация корректного будущего ответа переносится назад;
      если метка содержит ответ, его денотация устанавливается непосредственно.
      Для остановки и метки [Tick] соответствующие обязательства тривиальны. *)
  Definition structural_semantic_step (t : search_tree) (l : label)
      (next : configuration) : Prop :=
    (match next with
     | Stop => True
     | Running u => forall out, state_wf out ->
         structural_denotation u out -> structural_denotation t out
     end) /\
    (match l with Tick => True
     | Answer out => structural_denotation t out end).

  (** Семантическая корректность шагов левого множителя поднимается на
      структурно корректное произведение; разбор шага использует корректность
      промежуточного ответа и отображение денотации множителя. *)
  Lemma structural_semantic_product_step : forall lhs k bound l next,
      tree_structural bound (Product lhs k) ->
      (forall a result, step lhs a result ->
        structural_semantic_step lhs a result) ->
      step (Product lhs k) l next ->
      structural_semantic_step (Product lhs k) l next.
  Proof.
    intros lhs k bound l next T IH S; inversion S; subst;
      unfold structural_semantic_step in *; simpl; split; try exact I.
    - intros out W R. eapply structural_product_answer_resume; eauto.
      match goal with H : step lhs (Answer s) Stop |- _ =>
        exact (proj2 (IH (Answer s) Stop H)) end.
    - intros out W R. eapply structural_product_map; [|exact R].
      intros mid MW K L.
      match goal with H : step lhs Tick (Running left') |- _ =>
        exact (proj1 (IH Tick (Running left') H) mid MW L) end.
    - intros out W [R|R].
      + eapply structural_product_answer_resume; eauto.
        match goal with H : step lhs (Answer s) (Running left') |- _ =>
          exact (proj2 (IH (Answer s) (Running left') H)) end.
      + eapply structural_product_map; [|exact R].
        intros mid MW K L.
        match goal with H : step lhs (Answer s) (Running left') |- _ =>
          exact (proj1 (IH (Answer s) (Running left') H) mid MW L) end.
  Qed.

  (** Семантическая корректность шага левой ветви переносится на сумму,
      включая перестановку ветвей при продолжении поиска. *)
  Lemma structural_semantic_sum_step : forall lhs rhs l next,
      (forall a result, step lhs a result ->
        structural_semantic_step lhs a result) ->
      step (Sum lhs rhs) l next ->
      structural_semantic_step (Sum lhs rhs) l next.
  Proof.
    intros lhs rhs l next IH S; inversion S; subst;
      unfold structural_semantic_step in *.
    - match goal with H : step lhs l Stop |- _ =>
        destruct (IH l Stop H) as [_ A] end.
      simpl in *; split; [intros; auto|].
      destruct l; simpl in *; auto.
    - match goal with H : step lhs l (Running left') |- _ =>
        destruct (IH l (Running left') H) as [P A] end.
      simpl in *; split.
      + intros out W [R|L]; [right; exact R|left; now apply P].
      + destruct l; simpl in *; auto.
  Qed.

  (** Структурная денотация последовательного решения двух целей влечёт
      денотацию их конъюнкции: реализация передаётся через общий промежуток. *)
  Lemma structural_conjunction_step_denotation :
    forall B d (env : environment B) level a b s out,
      structural_denotation
        (Product (Leaf d env level a s)
          {| cont_context := d; cont_binders := B; cont_env := env;
             cont_level := level; cont_goal := b |}) out ->
      leaf_denotation d env (GAnd a b) s out.
  Proof.
    intros B d env level a b s out [mid [_ [_ [Left Right]]]] w rho V R.
    destruct (Right w rho V R) as [RM HB].
    destruct (Left w rho V RM) as [RS HA].
    split; [exact RS|]. intro C; simpl; split; auto.
  Qed.

  (** То же для обычной денотации: обе цели истинны при одном контексте,
      а реализация входа восстанавливается через промежуточное состояние. *)
  Lemma conjunction_step_denotation :
    forall B d (env : environment B) level a b s out,
      tree_denotation
        (Product (Leaf d env level a s)
          {| cont_context := d; cont_binders := B; cont_env := env;
             cont_level := level; cont_goal := b |}) out ->
      leaf_denotation d env (GAnd a b) s out.
  Proof.
    intros B d env level a b s out [mid [Left Right]] w rho V R.
    destruct (Right w rho V R) as [RM HB].
    destruct (Left w rho V RM) as [RS HA].
    split; [exact RS|]. intro C; simpl; split; auto.
  Qed.

  (** Денотация любой ветви суммы даёт истинность соответствующей дизъюнкты
      и сохраняет реализацию входного состояния. *)
  Lemma disjunction_step_denotation :
    forall B d (env : environment B) level a b s out,
      tree_denotation (Sum (Leaf d env level a s) (Leaf d env level b s)) out ->
      leaf_denotation d env (GOr a b) s out.
  Proof.
    intros B d env level a b s out [Left|Right] w rho V R;
      [destruct (Left w rho V R) as [RS H]|
       destruct (Right w rho V R) as [RS H]];
      split; [exact RS|intros C; simpl; auto|exact RS|intros C; simpl; auto].
  Qed.

  (** Неусиленная семантика шага переносит будущие денотации назад и отдельно
      удостоверяет непосредственный ответ, без структурных ограничений. *)
  Definition semantic_step (t : search_tree) (l : label)
      (next : configuration) : Prop :=
    (match next with
     | Stop => True
     | Running u => forall out, tree_denotation u out -> tree_denotation t out
     end) /\
    (match l with Tick => True | Answer out => tree_denotation t out end).

  (** Непосредственный ответ истинной цели семантически корректен по её
      денотации. *)
  Lemma semantic_true_transition : forall B d (env : environment B) level s,
      semantic_step (Leaf d env level GTrue s) (Answer s) Stop.
  Proof. intros; simpl; split; [exact I|apply true_answer_denotation]. Qed.

  (** Успешный переход равенства семантически корректен, если результат
      унификации нормализуем; используется денотация шага равенства. *)
  Lemma semantic_equality_transition :
    forall B d (env : environment B) level a b s out,
      unify [(instantiate env a, instantiate env b)] s (Some out) ->
      store_normalizes (store out) ->
      semantic_step (Leaf d env level (GEq a b) s) (Answer out) Stop.
  Proof.
    intros; simpl; split; [exact I|]. eapply equality_step_denotation; eauto.
  Qed.

  (** Успешный переход по факту корректен при нормализуемом результате
      унификации, непосредственно по денотации обратной цепочки. *)
  Lemma semantic_backchain_fact_transition :
    forall B d (env : environment B) level p head target s out,
      unify [(instantiate env head, target)] s (Some out) ->
      store_normalizes (store out) ->
      semantic_step (Backchain d env level (DAtom p head) p target s)
        (Answer out) Stop.
  Proof.
    intros; simpl; split; [exact I|].
    eapply backchain_fact_step_denotation; eauto.
  Qed.

  (** Обычная семантическая корректность шага распространяется с левой ветви
      на сумму; случаи остановки и перестановки разбираются по правилу шага. *)
  Lemma semantic_sum_step : forall lhs rhs l next,
      (forall a result, step lhs a result -> semantic_step lhs a result) ->
      step (Sum lhs rhs) l next -> semantic_step (Sum lhs rhs) l next.
  Proof.
    intros lhs rhs l next IH S; inversion S; subst; unfold semantic_step in *.
    - match goal with H : step lhs l Stop |- _ =>
        destruct (IH l Stop H) as [_ A] end.
      simpl in *; split; [intros; auto|].
      destruct l; simpl in *; auto.
    - match goal with H : step lhs l (Running left') |- _ =>
        destruct (IH l (Running left') H) as [P A] end.
      simpl in *; split.
      + intros out [R|L]; [right; exact R|left; now apply P].
      + destruct l; simpl in *; auto.
  Qed.

  (** Обычная корректность шага левого множителя поднимается на произведение:
      ответ запускает продолжение, а продолжение поиска отображается назад. *)
  Lemma semantic_product_step : forall lhs k l next,
      (forall a result, step lhs a result -> semantic_step lhs a result) ->
      step (Product lhs k) l next -> semantic_step (Product lhs k) l next.
  Proof.
    intros lhs k l next IH S; inversion S; subst; unfold semantic_step in *;
      simpl; split; try exact I.
    - intros out R. eapply product_denotation_resume; [|exact R].
      match goal with H : step lhs (Answer s) Stop |- _ =>
        exact (proj2 (IH (Answer s) Stop H)) end.
    - intros out R. eapply product_denotation_map; [|exact R].
      match goal with H : step lhs Tick (Running left') |- _ =>
        exact (proj1 (IH Tick (Running left') H)) end.
    - intros out [R|R].
      + eapply product_denotation_resume; [|exact R].
        match goal with H : step lhs (Answer s) (Running left') |- _ =>
          exact (proj2 (IH (Answer s) (Running left') H)) end.
      + eapply product_denotation_map; [|exact R].
        match goal with H : step lhs (Answer s) (Running left') |- _ =>
          exact (proj1 (IH (Answer s) (Running left') H)) end.
  Qed.

  (** Решение тела с новой логической переменной даёт экзистенциальную цель:
      значение свежего терма служит свидетелем, а расширения окружения и
      оценки семантически согласованы. *)
  Lemma exists_step_denotation : forall B d (env : environment B) level g s out,
      leaf_denotation d (extend_environment (fst (fresh level s)) env) g
        (snd (fresh level s)) out ->
      leaf_denotation d env (GExists g) s out.
  Proof.
    intros B d env level g s out H w rho V R.
    destruct (H w rho V R) as [Old Body].
    split; [exact Old|]. intro C.
    apply forces_exists_runtime with (t := fst (fresh level s)).
    - destruct V as [L [E X]]; repeat split; simpl; auto.
      intro x; apply eval_runtime_in_domain; repeat split; auto.
    - apply (proj1 (environment_cons_goal B w rho env
        (fst (fresh level s)) g)); auto.
  Qed.

  (** Универсальную программную формулу можно использовать с новым термом:
      её семантика даёт нужный экземпляр при допустимой оценке окружения. *)
  Lemma backchain_forall_step_denotation :
    forall B d (env : environment B) level clause p t s out,
      backchain_denotation d (extend_environment (fst (fresh level s)) env)
        clause p t (snd (fresh level s)) out ->
      backchain_denotation d env (DForall clause) p t s out.
  Proof.
    intros B d env level clause p t s out H w rho V R.
    destruct (H w rho V R) as [Old Body]; split; [exact Old|].
    intros C All; apply Body; [exact C|].
    apply (proj2 (environment_cons_clause B w rho env
      (fst (fresh level s)) clause)).
    rewrite <- (eval_runtime_logical_agrees M _ _ (environment_valuation rho env)
      rho (fst (fresh level s)) (fun _ => eq_refl) (fun _ => eq_refl)).
    apply forces_forall_clause_runtime; [|exact All].
    destruct V as [L [E X]]; repeat split; simpl; auto.
    intro x; apply eval_runtime_in_domain; repeat split; auto.
  Qed.

  (** Обратная цепочка по любой ветви программной конъюнкции корректна, так как
      истинность конъюнкции обеспечивает истинность выбранного компонента. *)
  Lemma backchain_and_step_denotation : forall B d (env : environment B)
      level a b p t s out,
      tree_denotation (Sum (Backchain d env level a p t s)
        (Backchain d env level b p t s)) out ->
      backchain_denotation d env (DAnd a b) p t s out.
  Proof.
    intros B d env level a b p t s out [H|H] w rho V R;
      destruct (H w rho V R) as [Old Body]; split; try exact Old;
      intros C [A B']; eauto.
  Qed.

  (** При выборе из непустого контекста корректны обе альтернативы: применить
      голову либо продолжить выбор в хвосте; истинность головы и хвоста
      извлекается из истинности списка замыканий. *)
  Lemma select_cons_step_denotation : forall B d clause (env : environment B)
      rest level p t s out,
      tree_denotation (Sum (Backchain d env level clause p t s)
        (Select d rest level p t s)) out ->
      select_denotation d
        ({| closure_binders := B; closure_clause := clause;
            closure_env := env |} :: rest) p t s out.
  Proof.
    intros B d clause env rest level p t s out [H|H] w rho V R;
      destruct (H w rho V R) as [Old Body]; split; try exact Old;
      intros C Rem; inversion Rem; subst; eauto.
  Qed.

  (** Корректный выбор формулы для инстанцированного аргумента даёт денотацию
      атомарной цели благодаря семантике инстанцирования окружения. *)
  Lemma atom_step_denotation : forall B d (env : environment B) p t s out,
      select_denotation d d p (instantiate env t) s out ->
      leaf_denotation d env (GAtom p t) s out.
  Proof.
    intros B d env p t s out H w rho V R.
    destruct (H w rho V R) as [Old Body]; split; [exact Old|].
    intro C; simpl. rewrite (instantiate_semantics M B t env
      (environment_valuation rho env) (environment_valuation_agrees B rho env)).
    rewrite (eval_runtime_logical_agrees M _ _ (environment_valuation rho env)
      rho (instantiate env t) (fun _ => eq_refl) (fun _ => eq_refl)).
    auto.
  Qed.

  (** Решение цели в контексте, расширенном посылкой, доказывает импликацию:
      в произвольном будущем мире старый контекст сохраняется монотонностью. *)
  Lemma implies_step_denotation : forall B d (env : environment B) clause g s out,
      leaf_denotation
        ({| closure_binders := B; closure_clause := clause;
            closure_env := env |} :: d) env g s out ->
      leaf_denotation d env (GImplies clause g) s out.
  Proof.
    intros B d env clause g s out H w rho V R.
    destruct (H w rho V R) as [Old _]; split; [exact Old|].
    intros C v F Clause; destruct (H v rho
      (valuation_in_future M Empty_set w v rho F V) R) as [_ Body].
    apply Body; constructor.
    - exact Clause.
    - eapply forces_context_future; eauto.
  Qed.

  (** Шаг универсальной цели корректен при нормализуемом и корректно
      ограниченном выходе и корректности контекста, окружения и тела. Для
      произвольного будущего элемента поднятая оценка реализует выход,
      сохраняет низкие данные и придаёт свежей eigen-переменной этот элемент. *)
  Lemma forall_step_denotation : forall B d (env : environment B) level g s out
      (N : store_normalizes (store out)),
      scoped_store (store out) -> context_wf (next_id s) level d ->
      environment_wf (next_id s) level env -> goal_wf (next_id s) level g ->
      leaf_denotation d
        (extend_environment (EVar (next_id s, S level)) env) g
        {| store := store s; next_id := S (next_id s) |} out ->
      leaf_denotation d env (GForall g) s out.
  Proof.
    intros B d env level g s out N SS CW EW GW H w rho V R.
    destruct (H w rho V R) as [Old _]; split; [exact Old|].
    intros C v a F D.
    set (r := lifted_valuation rho (store out) N (next_id s, S level) a).
    assert (RV : valuation_in M v r).
    { unfold r; eapply lifted_valuation_in; eauto. }
    assert (RR : realizes r (store out)).
    { unfold r; apply lifted_valuation_realizes. }
    assert (RC : forces_context v r d).
    { unfold r; eapply lifted_context with (n := next_id s) (k := level);
        eauto; simpl; lia. }
    destruct (H v r RV RR) as [_ Body].
    specialize (Body RC).
    apply (proj1 (environment_cons_goal B v r env
      (EVar (next_id s, S level)) g)) in Body.
    assert (EV : eigen_value M r (next_id s, S level) = a).
    { unfold r, lifted_valuation, substituted_valuation; simpl.
      apply update_eigen_at. }
    change (forces_goal M v
      (extend M (eigen_value M r (next_id s, S level))
        (environment_valuation r env)) g) in Body.
    rewrite EV in Body.
    assert (A : goal_free_agrees M
      (extend M a (environment_valuation rho env))
      (extend M a (environment_valuation r env)) g).
    { apply (proj1 (formula_free_agrees_extend M)).
      eapply (proj1 formula_free_agrees_components) with
        (rho := environment_valuation rho env)
        (sigma := lifted_valuation (environment_valuation rho env)
          (store out) N (next_id s, S level) a);
        try solve [intro; reflexivity];
        try solve [intro; simpl; apply eval_runtime_logical_agrees; reflexivity].
      eapply (proj1 lifted_formula_agrees)
        with (n := next_id s) (k := level); eauto; simpl; try lia. }
    assert (Bnd : forall x,
      bound_value M (extend M a (environment_valuation rho env)) x =
      bound_value M (extend M a (environment_valuation r env)) x).
    { intros [x|]; [|reflexivity]. simpl. symmetry; unfold r.
      eapply lifted_runtime_low with (k := level); eauto; simpl; try lia.
      exact (proj2 (EW x)). }
    apply (proj2 (proj1 (free_support_semantics M) _ g v _ _ A Bnd)); exact Body.
  Qed.


  (** ** От одного шага к ответу потока

      Каждый шаг структурно корректного дерева семантически корректен в
      усиленном смысле. Индукция по выводу шага объединяет локальные леммы;
      структурное сохранение предоставляет нормализуемость выходов унификации,
      а случай универсальной цели использует построенную поднятую оценку.
      Сумма и произведение требуют отдельно рассмотреть выдачу ответа и
      продолжение поиска. *)
  Theorem structural_semantic_preservation : forall t l next bound,
      tree_structural bound t -> step t l next ->
      structural_semantic_step t l next.
  Proof.
    intros t l next bound T S; revert bound T.
    induction S; intros bound T;
      try (unfold structural_semantic_step; simpl; split; [exact I|exact I]).
    - simpl in T. unfold structural_semantic_step; simpl; split; [exact I|].
      apply true_answer_denotation.
    - subst a' b'. unfold structural_semantic_step; simpl; split; [exact I|].
      eapply equality_step_denotation; [eassumption|].
      destruct (structural_step _ _ _ bound T (Step_eq_success _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl H1))
        as [_ [W _]]. exact (proj1 (proj2 W)).
    - unfold structural_semantic_step; simpl; split; [|exact I].
      intros out W H.
      exact (disjunction_step_denotation B d env level a b s out H).
    - unfold structural_semantic_step; simpl; split; [|exact I].
      intros out W H. now apply structural_conjunction_step_denotation in H.
    - unfold structural_semantic_step; simpl; split; [|exact I].
      intros out W H. now apply exists_step_denotation in H.
    - simpl in T. destruct T as [[SW [CW [EW GW]]] Bound].
      unfold structural_semantic_step; simpl; split; [|exact I].
      intros out W H. destruct W as [_ [N SS]].
      eapply forall_step_denotation; eauto.
    - unfold structural_semantic_step; simpl; split; [|exact I].
      intros out W H. now apply implies_step_denotation in H.
    - subst t'. unfold structural_semantic_step; simpl; split; [|exact I].
      intros out W H. now apply atom_step_denotation in H.
    - unfold structural_semantic_step; simpl; split; [|exact I].
      intros out W H. now apply select_cons_step_denotation in H.
    - unfold structural_semantic_step; simpl; split; [|exact I].
      intros out W H. now apply backchain_and_step_denotation in H.
    - unfold structural_semantic_step; simpl; split; [|exact I].
      intros out W H. now apply backchain_forall_step_denotation in H.
    - subst h. unfold structural_semantic_step; simpl; split; [exact I|].
      eapply backchain_fact_step_denotation; [eassumption|].
      assert (S0 : step (Backchain d env level (DAtom p head) p t s)
        (Answer s') Stop) by (eapply Step_back_atom_success; eauto).
      destruct (structural_step _ _ _ bound T S0) as [_ [W _]].
      exact (proj1 (proj2 W)).
    - subst h. unfold structural_semantic_step; simpl; split; [|exact I].
      intros out W H. eapply backchain_implies_step_denotation; [eassumption| |exact H].
      assert (S0 : step (Backchain d env level (DImplies body p head) p t s)
        Tick (Running (Leaf d env level body s')))
        by (eapply Step_back_implies_success; eauto).
      pose proof (structural_step _ _ _ bound T S0) as [Next _].
      simpl in Next. exact (proj1 (proj2 (proj1 (proj1 Next)))).
    - destruct (IHS bound (proj1 T)) as [_ A].
      unfold structural_semantic_step in *; simpl in *; split; [intros; auto|].
      destruct l; simpl in *; auto.
    - destruct (IHS bound (proj1 T)) as [P A].
      unfold structural_semantic_step in *; simpl in *; split.
      + intros out W [R|L]; [right; exact R|left; now apply P].
      + destruct l; simpl in *; auto.
    - assert (A : structural_denotation left s).
      { destruct T as [inner [_ [L K]]]. exact (proj2 (IHS inner L)). }
      unfold structural_semantic_step; simpl; split; [|exact I].
      intros out W R.
      eapply (structural_product_answer_resume left k bound s Stop out); eauto.
    - assert (P : forall mid, state_wf mid -> structural_denotation left' mid ->
          structural_denotation left mid).
      { destruct T as [inner [_ [L K]]]. exact (proj1 (IHS inner L)). }
      unfold structural_semantic_step; simpl; split; [|exact I].
      intros out W R. eapply structural_product_map; [|exact R]. auto.
    - assert (P : structural_semantic_step left (Answer s) (Running left')).
      { destruct T as [inner [_ [L K]]]. exact (IHS inner L). }
      unfold structural_semantic_step in *; simpl in *; split; [|exact I].
      intros out W [R|R].
      + eapply (structural_product_answer_resume left k bound s
          (Running left') out); eauto. exact (proj2 P).
      + eapply structural_product_map; [|exact R]. intros mid MW K L.
        exact (proj1 P mid MW L).
  Qed.

  (** На конечном достижимом префиксе сохраняется структурная корректность,
      а денотация любого корректного ответа переносится к начальному дереву;
      доказательство индукцией по достижимости. *)
  Theorem structural_semantic_prefix : forall t u bound,
      tree_structural bound t -> tree_reaches t u ->
      tree_structural bound u /\
      (forall out, state_wf out -> structural_denotation u out ->
        structural_denotation t out).
  Proof.
    intros t u bound T R; revert bound T.
    induction R; intros bound T.
    - split; auto.
    - pose proof (structural_step _ _ _ bound T H) as [U _].
      destruct (IHR bound U) as [V P]. split; [exact V|].
      intros out W D. apply (proj1 (structural_semantic_preservation _ _ _
        bound T H) out W). now apply P.
  Qed.

  (** Ответ, выданный после достижимого префикса структурно корректного дерева,
      сам корректен и принадлежит его структурной денотации. Применяются
      сохранение шага и обратный перенос вдоль префикса. *)
  Theorem structural_answer_sound : forall t u bound out next,
      tree_structural bound t -> tree_reaches t u ->
      step u (Answer out) next ->
      state_wf out /\ structural_denotation t out.
  Proof.
    intros t u bound out next T R S.
    destruct (structural_semantic_prefix t u bound T R) as [U P].
    destruct (structural_step _ _ _ bound U S) as [_ [W _]].
    split; [exact W|]. apply P; [exact W|].
    exact (proj2 (structural_semantic_preservation _ _ _ bound U S)).
  Qed.

  (** Для корректного начального листа каждый достигнутый ответ корректен и
      удовлетворяет денотации листа; это специализация структурной теоремы. *)
  Corollary leaf_answer_sound : forall B d (env : environment B) level g s
      u out next,
      leaf_wf d env level g s ->
      tree_reaches (Leaf d env level g s) u ->
      step u (Answer out) next ->
      state_wf out /\ leaf_denotation d env g s out.
  Proof.
    intros B d env level g s u out next W R S.
    exact (structural_answer_sound (Leaf d env level g s) u (next_id s)
      out next (leaf_structural_initial d env level g s W) R S).
  Qed.

  (** При допустимой реализации достигнутого выхода и истинном контексте
      исходное хранилище реализовано и исходная цель истинна. Следует из
      денотации листа для произвольного мира и оценки. *)
  Corollary answer_sound : forall B d (env : environment B) level g s
      u out next w (rho : valuation M Empty_set),
      leaf_wf d env level g s ->
      tree_reaches (Leaf d env level g s) u ->
      step u (Answer out) next -> valuation_in M w rho ->
      realizes rho (store out) -> forces_context w rho d ->
      realizes rho (store s) /\
      forces_goal M w (environment_valuation rho env) g.
  Proof.
    intros B d env level g s u out next w rho W R S V Real C.
    destruct (leaf_answer_sound B d env level g s u out next W R S)
      as [_ Den].
    destruct (Den w rho V Real) as [Old Goal]. auto.
  Qed.


  (** Корректность сырого ответа потока: при допустимой реализации выходного
      хранилища и истинности контекста выход корректен, вход реализован, цель
      истинна. Принадлежность потоку сначала сводится к достижимому шагу. *)
  Theorem executes_answer_sound : forall B d (env : environment B) level g s
      trace out w (rho : valuation M Empty_set),
      leaf_wf d env level g s ->
      executes (Running (Leaf d env level g s)) trace ->
      in_stream (Answer out) trace -> valuation_in M w rho ->
      realizes rho (store out) -> forces_context w rho d ->
      state_wf out /\ realizes rho (store s) /\
      forces_goal M w (environment_valuation rho env) g.
  Proof.
    intros B d env level g s trace out w rho W Ex In V Real C.
    destruct (executes_answer_reaches trace out In _ Ex)
      as [u [next [R S]]].
    split.
    - exact (proj1 (leaf_answer_sound B d env level g s u out next W R S)).
    - eapply answer_sound; eauto.
  Qed.


End RelationalSemantics.
