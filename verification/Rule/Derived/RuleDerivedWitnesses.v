From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Substitution.SubstitutionNormal Matching.Matching
  Pure.Uniform.PureUniformLemmaReuse Rule.RuleTranslation Rule.Preparation.RulePreparation
  Rule.Preparation.RulePreparationDerive
  Rule.Search.RuleSearch Rule.Search.Freshness.RuleSearchFreshness Rule.Search.Freshness.RuleSearchFreshnessConnection
  Rule.Reduction.Syntactic.RuleReductionSyntacticBridge Rule.RuleTranslationContext
  Rule.Reduction.Syntactic.RuleReductionSyntacticMatching Rule.Reduction.Syntactic.RuleReductionSyntacticMatchTransport
  Rule.Reduction.Syntactic.RuleReductionSyntacticTrace Rule.Search.Invariants.RuleSearchInvariantsSupport
  Rule.Search.Freshness.RuleSearchFreshnessProof Pure.Search.PureSearchAnswerUniform.
Require Rule.Search.Invariants.RuleSearchInvariants.
Require Pure.Search.PureSearchCompleteness.
Require Import Pure.Uniform.PureUniformObservations.

Module RF := RuleFormulas.
Module RP := RulePreparation.
Module RD := RulePreparationDerive.
Module RT := RuleTranslation.

Require Export Rule.Derived.RuleDerivedGeneralization.

(** * Свидетели обобщения и сопоставления

    Обратная цепочка выбирает собственные свидетели для связанных
    переменных кванторов; их нельзя
    заменять каноническими образами без доказательства. Здесь они
    извлекаются в порядке закрытия и связываются с равенством
    сопоставления. Далее [RuleDerivedTelescope] переносит настоящую
    остаточную цепочку через параллельное раскрытие. Речь идёт о
    синтаксическом обратном выводе, а не непосредственно об истинности
    секвенции. *)

(** ** Единичное раскрытие и прозрачность нормализации *)

(** Первый слой обратного вывода фактического закрытия раскрывается
    некоторым допустимым свидетелем. Этот свидетель не отождествляется
    с канонической нормальной формой:
    дальнейший перенос обязан учитывать именно значение, выбранное в
    [uniform_back]. Достаточно применить устранение внешнего квантора к
    заданной обратной цепочке. *)
Lemma close_many_back_witness :
  forall n l D B (e : environment B) x xs (d : RF.clause B) p t,
    uniform_back n l D B e
      (RT.translate_clause (RD.close_many (x :: xs) d)) p t ->
    exists w, runtime_term_wf n l w /\
      uniform_back n l D (option B) (extend_environment w e)
        (RT.translate_clause (RD.close_body x (RD.close_many xs d))) p t.
Proof.
  intros n l D B e x xs d p t Back.
  change (uniform_back n l D B e
    (DForall (RT.translate_clause (RD.close_body x (RD.close_many xs d))))
    p t) in Back.
  exact (uniform_back_forall_elim n l D B e
    (RT.translate_clause (RD.close_body x (RD.close_many xs d))) p t Back).
Qed.


(** Модель хранилища не различает терм и его нормализацию. *)
Lemma rule_normal_term_model : forall B (t : term B) s
    (S : store_normalizes s) mu,
  store_model mu s -> solution_term mu (RP.norm_term s S t) = solution_term mu t.
Proof.
  intros B t s S mu Model.
  exact (RuleReductionSyntacticMatchTransport.solution_term_norm_model
    B s S mu t Model).
Qed.

(** Нормализация прозрачна в модели на полных формулах. *)
Lemma rule_normal_formulas_model :
  (forall B (g : RF.goal B), forall s (S : store_normalizes s) mu,
    store_model mu s ->
    RuleMatchingSyntaxFormulas.sigma_subst_goal mu (RP.norm_goal s S g) =
    RuleMatchingSyntaxFormulas.sigma_subst_goal mu g) /\
  (forall B (d : RF.clause B), forall s (S : store_normalizes s) mu,
    store_model mu s ->
    RuleMatchingSyntaxFormulas.sigma_subst_clause mu (RP.norm_clause s S d) =
    RuleMatchingSyntaxFormulas.sigma_subst_clause mu d).
Proof.
  unfold RP.norm_goal, RP.norm_clause.
  apply RF.formula_mutual_ind; intros; simpl;
    try reflexivity; try solve [f_equal; eauto using rule_normal_term_model].
Qed.

(** ** Внешние кванторы и извлечение списка свидетелей *)

(** Число идущих подряд внешних кванторов чистой программной формулы;
    обход прекращается на первом некванторном конструкторе. *)
Fixpoint clause_outer_foralls {B} (c : clause B) : nat :=
  match c with
  | DForall body => S (clause_outer_foralls body)
  | _ => 0
  end.

(** Обратный вывод после последовательного раскрытия внешних кванторов
    данным списком runtime-термов: каждый очередной терм расширяет
    окружение связанной переменной. Если список ещё не исчерпан, а
    внешний конструктор не является квантором, условие ложно. Базовый
    случай хранит реальную обратную цепочку оставшейся программной
    формулы, а не предположение о её голове или теле. Само определение
    не требует допустимости термов: она задаётся отдельно через [runtime_term_wf]. *)
Fixpoint backchain_open_many (n l : nat) (D : context) (p : nat)
    (t : runtime_term) (ws : list runtime_term) {B}
    (e : environment B) (c : clause B) : Prop :=
  match ws with
  | [] => uniform_back n l D B e c p t
  | w :: rest =>
      (match c in clause B0 return environment B0 -> Prop with
       | DForall body => fun e0 =>
           backchain_open_many n l D p t rest
             (extend_environment w e0) body
       | _ => fun _ => False
       end) e
  end.

(** Любые [k] внешних кванторов фактической обратной цепочки раскрываются
    списком ровно [k] допустимых свидетелей в порядке снятия кванторов.
    Индукция по [k] извлекает первый свидетель и продолжает в расширенном
    окружении; оценка числа кванторов исключает остальные конструкторы. *)
Lemma uniform_back_open_many :
  forall k n l D B (e : environment B) (c : clause B) p t,
    k <= clause_outer_foralls c ->
    uniform_back n l D B e c p t ->
    exists ws, length ws = k /\ Forall (runtime_term_wf n l) ws /\
      backchain_open_many n l D p t ws e c.
Proof.
  induction k as [|k IH]; intros n l D B e c p t Count Back.
  - exists []. repeat split; auto.
  - destruct c as [B q h|B g q h|B body|B left right];
      simpl in Count; try lia.
    apply uniform_back_forall_elim in Back.
    destruct Back as [w [W Back]].
    destruct (IH n l D (option B) (extend_environment w e) body p t
      ltac:(lia) Back) as [ws [Len [WF Open]]].
    exists (w :: ws). simpl. split; [now rewrite Len|].
    split; [constructor; assumption|exact Open].
Qed.

(** Закрытие свободной переменной не меняет число внешних кванторов
    программной формулы, даже когда оно выполняется под уже имеющимися
    кванторами и вложенными [GRule]. *)
Lemma close_cen_outer_foralls :
  forall B (c : RF.clause B) x (sh : B -> option B) (ms : RD.mstream B) rho,
    clause_outer_foralls
      (solution_clause rho (RT.translate_clause (RD.closeCen x sh ms c))) =
    clause_outer_foralls (solution_clause rho (RT.translate_clause c)).
Proof.
  intros B c; induction c as [B p h|B g p h|B body IH|B a IHa b IHb];
    intros x sh ms rho; simpl; auto.
Qed.

(** [close_many] добавляет как минимум столько внешних кванторов, сколько
    в нём переменных: существующие кванторы программной формулы также сохраняются. *)
Lemma close_many_outer_foralls :
  forall xs B (d : RF.clause B) rho,
    length xs <= clause_outer_foralls
      (solution_clause rho (RT.translate_clause (RD.close_many xs d))).
Proof.
  induction xs as [|x xs IH]; intros B d rho; simpl; [lia|].
  unfold RD.close_body.
  rewrite close_cen_outer_foralls.
  specialize (IH B d rho). lia.
Qed.

(** Полное раскрытие именно закрытия [close_many] с произвольной
    подстановкой: полученные свидетели — фактические аргументы каждого
    добавленного квантора, включая случай пустого телескопа. *)
Theorem close_many_back_witnesses :
  forall xs n l D B (e : environment B) (d : RF.clause B) rho p t,
    uniform_back n l D B e
      (solution_clause rho (RT.translate_clause (RD.close_many xs d))) p t ->
    exists ws, length ws = length xs /\ Forall (runtime_term_wf n l) ws /\
      backchain_open_many n l D p t ws e
        (solution_clause rho (RT.translate_clause (RD.close_many xs d))).
Proof.
  intros xs n l D B e d rho p t Back.
  eapply uniform_back_open_many; [apply close_many_outer_foralls|exact Back].
Qed.


(** ** Подстановка из списка свидетелей закрытия *)

(** Чтение свидетеля по имени из двух списков, сопоставленных по порядку.
    Возвращается терм первой найденной пары; если имя не найдено до
    исчерпания любого из списков, возвращается [Cst 0], допустимая при
    любых границах. Само определение не исключает повторов имён; их
    отсутствие требуется ниже для восстановления каждой пары. *)
Fixpoint quantified_witness_assignment (xs : list variable)
    (ws : list runtime_term) (x : variable) : runtime_term :=
  match xs, ws with
  | y :: ys, w :: rest =>
      if variable_eq_dec x y then w
      else quantified_witness_assignment ys rest x
  | _, _ => Cst 0
  end.

(** Все значения функции допустимы, если допустимы свидетели списка. *)
Lemma quantified_witness_assignment_wf : forall n l xs ws,
  Forall (runtime_term_wf n l) ws ->
  forall x, runtime_term_wf n l (quantified_witness_assignment xs ws x).
Proof.
  intros n l xs; induction xs as [|y ys IH]; intros ws W x;
    destruct ws as [|w rest]; simpl.
  - unfold runtime_term_wf, ids_below. simpl. split; firstorder.
  - unfold runtime_term_wf, ids_below. simpl. split; firstorder.
  - unfold runtime_term_wf, ids_below. simpl. split; firstorder.
  - inversion W as [|? ? Ww Wr]; subst.
    destruct (variable_eq_dec x y); [exact Ww|].
    apply IH. exact Wr.
Qed.

(** При отсутствии повторов чтение возвращает терм каждой пары из
    [combine xs ws]. Равенство длин списков и их происхождение из
    раскрытия кванторов для этой леммы не нужны. Индукция по спискам
    использует отсутствие повторов, чтобы исключить более раннее
    совпадение имени. *)
Lemma quantified_witness_assignment_pair : forall xs ws x w,
  NoDup xs -> In (x, w) (combine xs ws) ->
  quantified_witness_assignment xs ws x = w.
Proof.
  induction xs as [|y ys IH]; intros ws x w ND In;
    destruct ws as [|v rest]; simpl in *; try contradiction.
  inversion ND as [|? ? NotIn ND']; subst.
  destruct In as [Eq|In].
  - inversion Eq; subst. destruct (variable_eq_dec x x);
      [reflexivity|contradiction].
  - destruct (variable_eq_dec x y) as [Eq|Ne].
    + subst y. exfalso. apply NotIn.
      apply in_combine_l in In. exact In.
    + apply IH; assumption.
Qed.

(** Для фактического обратного вывода и бесповторного списка закрытия
    существует допустимая подстановка, которая на каждом закрытом имени
    возвращает выбранный соответствующим квантором свидетель. Этот результат
    не утверждает пока переноса посылки или применимости исходного закона.
    Свидетели извлекаются из цепочки, а корректность и значения подстановки
    следуют из предыдущих лемм и свойств ограниченного продолжения. *)
Theorem close_many_witness_substitution :
  forall xs n l D B (e : environment B) (d : RF.clause B) rho p t,
    NoDup xs ->
    uniform_back n l D B e
      (solution_clause rho (RT.translate_clause (RD.close_many xs d))) p t ->
    exists ws,
      length ws = length xs /\
      Forall (runtime_term_wf n l) ws /\
      backchain_open_many n l D p t ws e
        (solution_clause rho (RT.translate_clause (RD.close_many xs d))) /\
      substitution_wf n l
        (generalization_substitution n l xs
          (quantified_witness_assignment xs ws)) /\
      forall x w, In (x, w) (combine xs ws) ->
        generalization_substitution n l xs
          (quantified_witness_assignment xs ws) x = w.
Proof.
  intros xs n l D B e d rho p t ND Back.
  destruct (close_many_back_witnesses xs n l D B e d rho p t Back)
    as [ws [Len [WF Open]]].
  exists ws. split; [exact Len|]. split; [exact WF|].
  split; [exact Open|]. split.
  - apply generalization_substitution_wf. intros x _.
    exact (quantified_witness_assignment_wf n l xs ws WF x).
  - intros x w In.
    rewrite generalization_substitution_selected.
    + exact (quantified_witness_assignment_pair xs ws x w ND In).
    + eapply in_combine_l. exact In.
Qed.


(** ** Свидетели фактической производной и перенос вывода запроса *)

(** Специализация извлечения на результат [derive_ctx]. Список [captured]
    содержит свободные после нормализации имена посылки и заключения за
    вычетом [vs]; из свободных имён запроса исключаются список имён
    контекста и [captured], образуя [general]. В [remain] остаются имена
    из [vs], для которых [sigma] не задаёт образа. Закрываются имена из
    объединения [general] и [remain] после удаления повторов.
    Открытое тело вычисляется тем же выражением, что и в определении
    производной программной формулы. Ограничений на форму заключения или
    вложенные [GRule] здесь нет. *)
Theorem derive_ctx_back_witness_substitution :
  forall B (out : state) (Sout : store_normalizes (store out))
    (env : environment B) (q a : RF.goal B) (d : RF.clause B)
    vs sigma ctx n l D (use_env : environment B) rho p t,
  let captured := RD.list_minus
    (RD.goal_free_norm (store out) Sout env a ++
     RD.clause_free_norm (store out) Sout env d) vs in
  let general := RD.list_minus
    (RD.list_minus (RD.goal_free_norm (store out) Sout env q)
      (RD.context_free_support (store out) Sout ctx)) captured in
  let remain := filter
    (fun x => match StoreImpl.lookup x sigma with
              | None => true | Some _ => false end) vs in
  let quantified := nodup variable_eq_dec (general ++ remain) in
  uniform_back n l D B use_env
    (solution_clause rho
      (RT.translate_clause (RD.derive_ctx out Sout env q a d vs sigma ctx)))
    p t ->
  exists ws,
    length ws = length quantified /\
    Forall (runtime_term_wf n l) ws /\
    backchain_open_many n l D p t ws use_env
      (solution_clause rho
        (RT.translate_clause (RD.derive_ctx out Sout env q a d vs sigma ctx))) /\
    substitution_wf n l
      (generalization_substitution n l quantified
        (quantified_witness_assignment quantified ws)) /\
    forall x w, In (x, w) (combine quantified ws) ->
      generalization_substitution n l quantified
        (quantified_witness_assignment quantified ws) x = w.
Proof.
  intros B out Sout env q a d vs sigma ctx n l D use_env rho p t
    captured general remain quantified Back.
  change (uniform_back n l D B use_env
    (solution_clause rho (RT.translate_clause
      (RD.close_many quantified
        (RP.norm_clause (store out) Sout
          (RD.sigma_subst_clause
            (fun x => match StoreImpl.lookup x sigma with
                      | Some u => u | None => LVar x end) d))))) p t) in Back.
  change (exists ws,
    length ws = length quantified /\
    Forall (runtime_term_wf n l) ws /\
    backchain_open_many n l D p t ws use_env
      (solution_clause rho (RT.translate_clause
        (RD.close_many quantified
          (RP.norm_clause (store out) Sout
            (RD.sigma_subst_clause
              (fun x => match StoreImpl.lookup x sigma with
                        | Some u => u | None => LVar x end) d))))) /\
    substitution_wf n l
      (generalization_substitution n l quantified
        (quantified_witness_assignment quantified ws)) /\
    forall x w, In (x, w) (combine quantified ws) ->
      generalization_substitution n l quantified
        (quantified_witness_assignment quantified ws) x = w).
  eapply close_many_witness_substitution; [|exact Back].
  unfold quantified. apply NoDup_nodup.
Qed.


(** Свидетели произвольной обратной цепочки фактической производной формулы
    задают допустимую подстановку, которой можно инстанцировать конечный
    чистый вывод исходного запроса, не меняя решённую программу. Свежесть
    используемого списка имён программы выводится из фактического [prepare] и
    конечного ответа, а не принимается отдельной предпосылкой. При этом
    сам чистый вывод запроса и корректность его решённых контекста,
    окружения и цели явно предполагаются. Контекст [D] обратной цепочки
    не отождествляется с контекстом [C] переносимого вывода.

    Это ещё не перенос открытой посылки закона: для него нужно сопоставить
    открытие телескопа и результат matching с полученной подстановкой. *)
Theorem derive_ctx_witnesses_transport_query :
  forall B level (s : state) (S : store_normalizes (store s))
    (env : environment B) (ctx : RF.context) (q : RF.goal B) arity
    (a : RF.goal (RF.binders arity B))
    (d : RF.clause (RF.binders arity B))
    (k : RF.goal B) vs (a' : RF.goal B) (d' : RF.clause B)
    sigma s' u out next (Sout : store_normalizes (store out))
    bound lev D (use_env : environment B) rho p t,
  RP.prepare level s S env q arity a d =
    Some (vs, a', d', sigma, s') ->
  fresh_state s ->
  RF.goal_wf (next_id s) level q ->
  @PureFormulas.environment_wf B (next_id s) level env ->
  RF.context_wf (next_id s) level ctx ->
  RuleSearch.tree_reaches (RuleSearch.RLeaf ctx env level q s') u ->
  RuleSearch.step u (RuleSearch.RAnswer out) next ->
  let theta := normal_substitution (store out) Sout in
  let C := solution_context theta (RuleTranslationContext.translate_context ctx) in
  context_wf bound lev C ->
  environment_wf bound lev (solution_environment theta env) ->
  goal_wf bound lev (solution_goal theta (RT.translate_goal q)) ->
  uniform bound lev C B (solution_environment theta env)
    (solution_goal theta (RT.translate_goal q)) ->
  let captured := RD.list_minus
    (RD.goal_free_norm (store out) Sout env a' ++
     RD.clause_free_norm (store out) Sout env d') vs in
  let general := RD.list_minus
    (RD.list_minus (RD.goal_free_norm (store out) Sout env q)
      (RD.context_free_support (store out) Sout ctx)) captured in
  let remain := filter
    (fun x => match StoreImpl.lookup x sigma with
              | None => true | Some _ => false end) vs in
  let quantified := nodup variable_eq_dec (general ++ remain) in
  uniform_back bound lev D B use_env
    (solution_clause rho
      (RT.translate_clause (RD.derive_ctx out Sout env q a' d' vs sigma ctx)))
    p t ->
  exists ws,
    length ws = length quantified /\
    Forall (runtime_term_wf bound lev) ws /\
    backchain_open_many bound lev D p t ws use_env
      (solution_clause rho
        (RT.translate_clause
          (RD.derive_ctx out Sout env q a' d' vs sigma ctx))) /\
    (forall x w, In (x, w) (combine quantified ws) ->
      generalization_substitution bound lev quantified
        (quantified_witness_assignment quantified ws) x = w) /\
    uniform bound lev C B
      (solution_environment
        (generalization_substitution bound lev quantified
          (quantified_witness_assignment quantified ws))
        (solution_environment theta env))
      (solution_goal
        (generalization_substitution bound lev quantified
          (quantified_witness_assignment quantified ws))
        (solution_goal theta (RT.translate_goal q))).
Proof.
  intros B level s S env ctx q arity a d k vs a' d' sigma s' u out next Sout
    bound lev D use_env rho p t P FS Wq We Wc R St theta C CW EW GW U
    captured general remain quantified Back.
  destruct (derive_ctx_back_witness_substitution B out Sout env q a' d'
    vs sigma ctx bound lev D use_env rho p t Back)
    as [ws [Len [WF [Open [SW Pairs]]]]].
  exists ws. split; [exact Len|]. split; [exact WF|].
  split; [exact Open|]. split; [exact Pairs|].
  eapply uniform_generalization_transport; [exact U|exact CW|exact EW|exact GW| |].
  - intros x X.
    exact (quantified_witness_assignment_wf bound lev quantified ws WF x).
  - intros pc I.
    unfold C, solution_context, RuleTranslationContext.translate_context in I.
    apply in_map_iff in I. destruct I as [pc0 [Eq I]].
    apply in_map_iff in I. destruct I as [rc [Eq0 Irc]].
    subst pc0 pc.
    pose proof (query_answer_quantified_pure_context_fresh B level s S env
      ctx q arity a d k vs a' d' sigma s' u out next Sout
      P FS Wq We Wc R St rc Irc) as Fresh.
    cbn [solution_closure RuleTranslationContext.translate_closure].
    split.
    + intros x In Xq. exact (proj1 (Fresh x Xq) In).
    + intros b Ib x In Xq.
      change (List.In b (clause_binder_support
        (solution_clause theta (RT.translate_clause (RF.closure_clause rc)))))
        in Ib.
      rewrite (proj2 solution_formulas_binder_support) in Ib.
      exact (proj2 (Fresh x Xq) b Ib In).
Qed.


(** ** Совместимость открытия и сопоставления с подстановкой *)

(** Открытие одного закрытого слоя произвольным runtime-термом согласуется с
    чистым переводом и подстановкой этого терма вместо закрытой логической
    переменной; остальные логические переменные остаются без изменения. Фузия
    [RD.close_body_open] обрабатывает и вложенные [GRule]. *)
Lemma translate_close_body_open :
  forall B (x : variable) (w : runtime_term) (d : RF.clause B),
    RT.translate_clause
      (RuleInstantiation.open_clause w (RD.close_body x d)) =
    solution_clause
      (fun y => if variable_eq_dec y x then w else LVar y)
      (RT.translate_clause d).
Proof.
  intros B x w d.
  rewrite RD.close_body_open.
  apply (proj2 RuleReductionSyntacticBridge.bridge_translate_sigma_subst).
Qed.

(** Нормальная подстановка ответа остаётся моделью после произвольного
    последующего инстанцирования. Это относится и к подстановке свидетелей,
    извлечённой из обратной цепочки, без требования её тождественности
    на всей области хранилища. *)
Lemma answer_normal_model_postcompose :
  forall (out : state) (S : store_normalizes (store out))
    (tau : variable -> runtime_term),
  store_model (fun x => subst_logical tau (normal_substitution (store out) S x))
    (store out).
Proof.
  intros out S tau x t L.
  change (subst_logical tau (normal_substitution (store out) S x) =
    subst_logical (fun y => subst_logical tau (normal_substitution (store out) S y)) t).
  rewrite <- subst_logical_compose.
  rewrite (normal_substitution_is_model (store out) S x t L).
  reflexivity.
Qed.

(** Равенство полных нормализованных формул сохраняется после произвольной
    последующей подстановки, в том числе под всеми связующими операторами. *)
Theorem prepare_answer_match_postcompose :
  forall B (ctx : RF.context) level (s : state)
    (S : store_normalizes (store s)) (env : environment B)
    (q : RF.goal B) arity (a : RF.goal (RF.binders arity B))
    (d : RF.clause (RF.binders arity B))
    vs (a' : RF.goal B) (d' : RF.clause B) sigma s' u out next
    (Sout : store_normalizes (store out)) (tau : variable -> runtime_term),
  RP.prepare level s S env q arity a d = Some (vs, a', d', sigma, s') ->
  RuleSearch.tree_reaches (RuleSearch.RLeaf ctx env level q s') u ->
  RuleSearch.step u (RuleSearch.RAnswer out) next ->
   RuleMatchingSyntaxFormulas.sigma_subst_goal
       (fun x => subst_logical tau (normal_substitution (store out) Sout x))
       (RuleMatchingSyntaxFormulas.sigma_subst_goal
         (Matching.Matching.match_image vs sigma)
         (RP.norm_goal (store s) S (RP.close_goal env a'))) =
   RuleMatchingSyntaxFormulas.sigma_subst_goal
     (fun x => subst_logical tau (normal_substitution (store out) Sout x))
     (RP.norm_goal (store s) S (RP.close_goal env q)).
Proof.
  intros B ctx level s S env q arity a d vs a' d' sigma s' u out next
    Sout tau P R St.
  now rewrite (RP.prepare_match_image B level s S env q arity a d
    vs a' d' sigma s' P).
Qed.


(** ** Прозрачность входной нормализации на свежих именах *)

(** Если выделенные имена отсутствуют в исходном хранилище и в его образах,
    то после сопоставления и применения модели этого хранилища нормализация
    одной переменной прозрачна. Для выделенной переменной нормализация
    тождественна; для остальных её нормальная форма свежа относительно [vs],
    поэтому сопоставление на ней действует тождественно. *)
Lemma match_after_normal_variable :
  forall s (S : store_normalizes s) vs sigma mu,
    store_absent vs s -> store_model mu s ->
    forall x,
      subst_logical mu
        (subst_logical (Matching.Matching.match_image vs sigma)
          (normal_form s S (LVar x))) =
      subst_logical mu (Matching.Matching.match_image vs sigma x).
Proof.
  intros s S vs sigma mu Absent Model x.
  destruct (in_dec variable_eq_dec x vs) as [X|X].
  - assert (N : normal_form s S (LVar x) = LVar x).
    { apply normal_iff_normal_form. apply Normal_variable, Walk_free.
      exact (proj1 Absent x X). }
    rewrite N. reflexivity.
  - assert (F : rt_absent vs (normal_form s S (LVar x))).
    { eapply RuleSearchFreshness.normal_absent.
      - apply normal_form_correct.
      - intros z Z O. inversion O; subst. contradiction.
      - exact Absent. }
    assert (E :
      subst_logical (Matching.Matching.match_image vs sigma)
        (normal_form s S (LVar x)) = normal_form s S (LVar x)).
    { transitivity (subst_logical (fun y => LVar y) (normal_form s S (LVar x))).
      - apply RuleReductionSyntacticMatchTransport.instance_fresh_insensitive
          with (vs := vs).
        + intros y Y. apply RuleReductionSyntacticMatching.match_image_outside. exact Y.
        + exact F.
      - apply subst_logical_identity. }
    rewrite E, (RuleReductionSyntacticMatching.match_image_outside vs sigma x X).
    simpl. symmetry. exact (normal_instance s (LVar x)
      (normal_form s S (LVar x)) mu (normal_form_correct s S (LVar x)) Model).
Qed.

(** Термовая форма прозрачности старой нормализации при отсутствии
    выделенных имён в хранилище и его образах и при условии, что [mu] —
    модель этого хранилища. Порядок фиксирован: сопоставление, затем
    [mu]; утверждение не предполагает их перестановочности. *)
Lemma match_after_normal_term :
  forall B (t : term B) s (S : store_normalizes s) vs sigma mu,
    store_absent vs s -> store_model mu s ->
    solution_term mu
      (solution_term (Matching.Matching.match_image vs sigma)
        (RP.norm_term s S t)) =
    solution_term mu (solution_term (Matching.Matching.match_image vs sigma) t).
Proof.
  unfold RP.norm_term.
  intros B t; induction t as [x|x|b|c|a IHa b IHb];
    intros s S vs sigma mu Absent Model; simpl; try reflexivity.
  - rewrite !RuleReductionSyntacticMatchTransport.solution_term_lift_runtime.
    f_equal. exact (match_after_normal_variable s S vs sigma mu Absent Model x).
  - now rewrite IHa, IHb.
Qed.

(** При тех же условиях отсутствия имён и модельности [mu] прозрачность
    переносится взаимной индукцией на все чистые цели и программные
    формулы, включая чистый перевод произвольных вложенных [GRule]. *)
Lemma match_after_normal_formulas :
  (forall B (g : goal B), forall s (S : store_normalizes s) vs sigma mu,
    store_absent vs s -> store_model mu s ->
    solution_goal mu
      (solution_goal (Matching.Matching.match_image vs sigma)
         (solution_goal (normal_substitution s S) g)) =
    solution_goal mu (solution_goal (Matching.Matching.match_image vs sigma) g)) /\
  (forall B (d : clause B), forall s (S : store_normalizes s) vs sigma mu,
    store_absent vs s -> store_model mu s ->
    solution_clause mu
      (solution_clause (Matching.Matching.match_image vs sigma)
         (solution_clause (normal_substitution s S) d)) =
    solution_clause mu
      (solution_clause (Matching.Matching.match_image vs sigma) d)).
Proof.
  pose proof match_after_normal_term as Term.
  unfold RP.norm_term in Term.
  apply formula_mutual_ind; intros; simpl.
  - now rewrite Term.
  - now rewrite !Term.
  - reflexivity.
  - reflexivity.
  - now rewrite H, H0.
  - now rewrite H, H0.
  - now rewrite H.
  - now rewrite H.
  - now rewrite H, H0.
  - now rewrite Term.
  - now rewrite H, Term.
  - now rewrite H.
  - now rewrite H, H0.
Qed.

(** Прозрачность старой нормализации для полного синтаксиса FOHH. *)
Lemma rule_match_after_normal_formulas :
  (forall B (g : RF.goal B), forall s (S : store_normalizes s) vs sigma mu,
    store_absent vs s -> store_model mu s ->
    RuleMatchingSyntaxFormulas.sigma_subst_goal mu
      (RuleMatchingSyntaxFormulas.sigma_subst_goal
        (Matching.Matching.match_image vs sigma) (RP.norm_goal s S g)) =
    RuleMatchingSyntaxFormulas.sigma_subst_goal mu
      (RuleMatchingSyntaxFormulas.sigma_subst_goal
        (Matching.Matching.match_image vs sigma) g)) /\
  (forall B (d : RF.clause B), forall s (S : store_normalizes s) vs sigma mu,
    store_absent vs s -> store_model mu s ->
    RuleMatchingSyntaxFormulas.sigma_subst_clause mu
      (RuleMatchingSyntaxFormulas.sigma_subst_clause
        (Matching.Matching.match_image vs sigma) (RP.norm_clause s S d)) =
    RuleMatchingSyntaxFormulas.sigma_subst_clause mu
      (RuleMatchingSyntaxFormulas.sigma_subst_clause
        (Matching.Matching.match_image vs sigma) d)).
Proof.
  unfold RP.norm_goal, RP.norm_clause.
  apply RF.formula_mutual_ind; intros; simpl;
    try reflexivity;
    try solve [f_equal; eauto using match_after_normal_term].
Qed.

(** Свежесть выделенных имён и модель исходного хранилища позволяют
    удалить нормализацию с обеих сторон полного формульного равенства. *)
Lemma prepare_match_in_model : forall B level (s : state)
    (S : store_normalizes (store s)) (env : environment B)
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) vs a' d' sigma s' mu,
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, s') ->
  fresh_state s -> store_model mu (store s) ->
  RuleMatchingSyntaxFormulas.sigma_subst_goal mu
    (RuleMatchingSyntaxFormulas.sigma_subst_goal
      (Matching.Matching.match_image vs sigma) (RP.close_goal env a')) =
  RuleMatchingSyntaxFormulas.sigma_subst_goal mu (RP.close_goal env q).
Proof.
  intros B level s S env q n a d vs a' d' sigma s' mu P FS Model.
  assert (Same : store s' = store s).
  { destruct (RP.prepare_spec B level s S env q n a d vs a' d' sigma s' P)
      as [_ [_ [_ [Same _]]]]. exact Same. }
  assert (Absent : store_absent vs (store s)).
  { pose proof (RuleSearchFreshness.prepare_store_absent B level s S env q
      n a d vs a' d' sigma s' P FS) as A.
    now rewrite Same in A. }
  pose proof (f_equal (RuleMatchingSyntaxFormulas.sigma_subst_goal mu)
    (RP.prepare_match_image B level s S env q n a d vs a' d' sigma s' P))
    as Eq.
  rewrite (proj1 rule_match_after_normal_formulas Empty_set
    (RP.close_goal env a') (store s) S vs sigma mu Absent Model) in Eq.
  rewrite (proj1 rule_normal_formulas_model Empty_set
    (RP.close_goal env q) (store s) S mu Model) in Eq.
  exact Eq.
Qed.


(** ** Сопоставление на фактических свидетелях ответа *)

(** Для фактических подготовки и ответа совпадение инстанцированных
    посылки и запроса сохраняется после произвольной подстановки
    свидетелей; старая нормализация снята также с посылки. Свежесть
    выделенных имён и модель исходного хранилища выводятся из [prepare]
    и конечной трассы, а не предъявляются отдельно. Доказательство
    ограничивает модель конечного хранилища исходным и применяет к посылке
    лемму о прозрачности нормализации. *)
Theorem prepare_answer_match_witnesses :
  forall B (ctx : RF.context) level (s : state)
    (S : store_normalizes (store s)) (env : environment B)
    (q : RF.goal B) arity (a : RF.goal (RF.binders arity B))
    (d : RF.clause (RF.binders arity B))
    vs (a' : RF.goal B) (d' : RF.clause B) sigma s' u out next
    (Sout : store_normalizes (store out)) (tau : variable -> runtime_term),
  RP.prepare level s S env q arity a d = Some (vs, a', d', sigma, s') ->
  fresh_state s ->
  RuleSearch.tree_reaches (RuleSearch.RLeaf ctx env level q s') u ->
  RuleSearch.step u (RuleSearch.RAnswer out) next ->
   RuleMatchingSyntaxFormulas.sigma_subst_goal
       (fun x => subst_logical tau (normal_substitution (store out) Sout x))
       (RuleMatchingSyntaxFormulas.sigma_subst_goal
         (Matching.Matching.match_image vs sigma) (RP.close_goal env a')) =
   RuleMatchingSyntaxFormulas.sigma_subst_goal
     (fun x => subst_logical tau (normal_substitution (store out) Sout x))
     (RP.close_goal env q).
Proof.
  intros B ctx level s S env q arity a d vs a' d' sigma s' u out next
    Sout tau P FS R St.
  eapply prepare_match_in_model; [exact P|exact FS|].
  assert (Ext : lookup_extends (store s) (store out)).
  { pose proof (RuleSearchInvariantsStore.leaf_answer_lookup_extends B ctx env
      level q s' u out next R St) as E.
    destruct (RP.prepare_spec B level s S env q arity a d vs a' d' sigma s' P)
      as [_ [_ [_ [Same _]]]].
    now rewrite Same in E. }
  eapply store_model_restrict; [exact Ext|].
  apply answer_normal_model_postcompose.
Qed.


(** Сопоставление для промежуточного состояния [mid] и состояния [out]
    с расширяющим его хранилищем: запрос выдаёт [mid], а связь хранилищ
    задаётся отдельно.
    После произвольной последующей подстановки результат сопоставления
    открытой посылки и инстанцированный запрос совпадают при канонической
    подстановке именно [out]. Нормализация на входе подготовки устранена
    с обеих сторон. Свежесть и расширение от исходного хранилища до [mid]
    следуют из подготовки и трассы; расширение от [mid] до [out] явно
    предполагается, а не выводится из трассы.

    Эта теорема не утверждает пока равенства раскрытой обратной цепочки
    производной программной формулы с применением закона. *)
Theorem prepare_mid_final_match_witnesses :
  forall B (ctx : RF.context) level (s : state)
    (S : store_normalizes (store s)) (env : environment B)
    (q : RF.goal B) arity (a : RF.goal (RF.binders arity B))
    (d : RF.clause (RF.binders arity B))
    vs (a' : RF.goal B) (d' : RF.clause B) sigma prepared mid out
    (Sout : store_normalizes (store out)) (tau : variable -> runtime_term),
  RP.prepare level s S env q arity a d =
    Some (vs, a', d', sigma, prepared) ->
  fresh_state s ->
  RuleReductionSyntacticTrace.emits (RuleSearch.RLeaf ctx env level q prepared) mid ->
  lookup_extends (store mid) (store out) ->
   RuleMatchingSyntaxFormulas.sigma_subst_goal
       (fun x => subst_logical tau (normal_substitution (store out) Sout x))
       (RuleMatchingSyntaxFormulas.sigma_subst_goal
         (Matching.Matching.match_image vs sigma) (RP.close_goal env a')) =
   RuleMatchingSyntaxFormulas.sigma_subst_goal
     (fun x => subst_logical tau (normal_substitution (store out) Sout x))
     (RP.close_goal env q).
Proof.
  intros B ctx level s S env q arity a d vs a' d' sigma prepared mid out
    Sout tau P FS Emits Ext.
  destruct (RuleReductionSyntacticTrace.emits_reaches _ _ Emits) as [u [next [R St]]].
  eapply prepare_match_in_model; [exact P|exact FS|].
  assert (Ext0 : lookup_extends (store s) (store out)).
  { pose proof (RuleSearchInvariantsStore.leaf_answer_lookup_extends B ctx env
      level q prepared u mid next R St) as E.
    destruct (RP.prepare_spec B level s S env q arity a d vs a' d' sigma
      prepared P) as [_ [_ [_ [Same _]]]].
    rewrite Same in E.
    eapply lookup_extends_trans; eauto. }
  eapply store_model_restrict; [exact Ext0|].
  apply answer_normal_model_postcompose.
Qed.


(** Фактические свидетели производной, построенной по [mid], одновременно
    задают подстановку для синтаксического совпадения matching при
    окончательном [out]. Состояния и их нормальные подстановки не
    отождествляются. Свежесть выделенных имён и успешное сопоставление
    следуют из данных подготовки; трасса даёт ответ [mid], а расширение
    его хранилища до хранилища [out] является явной предпосылкой.
    Для совпадения сначала применяется нормальная подстановка [out],
    затем подстановка, определённая извлечёнными свидетелями.

    Полученное равенство относится к раскрытым формульным образам посылки
    и запроса. Само применение закона и перенос оставшейся обратной цепочки
    из него ещё не следуют автоматически. Доказательство соединяет
    извлечение свидетелей для [mid] с равенством сопоставления для [out]. *)
Theorem derive_mid_witnesses_matching :
  forall B (ctx : RF.context) level (s : state)
    (S : store_normalizes (store s)) (env : environment B)
    (q : RF.goal B) arity (a : RF.goal (RF.binders arity B))
    (d : RF.clause (RF.binders arity B))
    vs (a' : RF.goal B) (d' : RF.clause B) sigma prepared mid
    (Smid : store_normalizes (store mid)) out
    (Sout : store_normalizes (store out)) bound lev D p t,
  RP.prepare level s S env q arity a d =
    Some (vs, a', d', sigma, prepared) ->
  fresh_state s ->
  RuleReductionSyntacticTrace.emits (RuleSearch.RLeaf ctx env level q prepared) mid ->
  lookup_extends (store mid) (store out) ->
  let theta := normal_substitution (store out) Sout in
  let captured := RD.list_minus
    (RD.goal_free_norm (store mid) Smid env a' ++
     RD.clause_free_norm (store mid) Smid env d') vs in
  let general := RD.list_minus
    (RD.list_minus (RD.goal_free_norm (store mid) Smid env q)
      (RD.context_free_support (store mid) Smid ctx)) captured in
  let remain := filter
    (fun x => match StoreImpl.lookup x sigma with
              | None => true | Some _ => false end) vs in
  let quantified := nodup variable_eq_dec (general ++ remain) in
  uniform_back bound lev D B (solution_environment theta env)
    (solution_clause theta
      (RT.translate_clause (RD.derive_ctx mid Smid env q a' d' vs sigma ctx)))
    p t ->
   exists ws,
    length ws = length quantified /\
    Forall (runtime_term_wf bound lev) ws /\
    backchain_open_many bound lev D p t ws (solution_environment theta env)
      (solution_clause theta
        (RT.translate_clause
          (RD.derive_ctx mid Smid env q a' d' vs sigma ctx))) /\
    (forall x w, In (x, w) (combine quantified ws) ->
      generalization_substitution bound lev quantified
        (quantified_witness_assignment quantified ws) x = w) /\
     RuleMatchingSyntaxFormulas.sigma_subst_goal
       (fun x => subst_logical
         (generalization_substitution bound lev quantified
           (quantified_witness_assignment quantified ws)) (theta x))
       (RuleMatchingSyntaxFormulas.sigma_subst_goal
         (Matching.Matching.match_image vs sigma) (RP.close_goal env a')) =
     RuleMatchingSyntaxFormulas.sigma_subst_goal
       (fun x => subst_logical
         (generalization_substitution bound lev quantified
           (quantified_witness_assignment quantified ws)) (theta x))
       (RP.close_goal env q).
Proof.
  intros B ctx level s S env q arity a d vs a' d' sigma prepared mid Smid
    out Sout bound lev D p t P FS Emits Ext theta captured general remain
    quantified Back.
  destruct (derive_ctx_back_witness_substitution B mid Smid env q a' d'
    vs sigma ctx bound lev D (solution_environment theta env) theta p t Back)
    as [ws [Len [WF [Open [SW Pairs]]]]].
  pose proof (prepare_mid_final_match_witnesses B ctx level s S env q arity
     a d vs a' d' sigma prepared mid out Sout
     (generalization_substitution bound lev quantified
       (quantified_witness_assignment quantified ws)) P FS Emits Ext) as Eq.
  exists ws. split; [exact Len|].
  split; [exact WF|]. split; [exact Open|]. split; [exact Pairs|].
  exact Eq.
Qed.
