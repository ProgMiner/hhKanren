From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Substitution.SubstitutionNormal Unification.Unification
  Unification.UnificationSoundness Unification.UnificationTermination Streams
  Pure.PureFormulas Rule.RuleFormulas Rule.RuleInstantiation
  Rule.Preparation.RulePreparation Rule.Preparation.RulePreparationDerive.

Module RF := RuleFormulas.
Module RI := RuleInstantiation.
Module RP := RulePreparation.
Module RD := RulePreparationDerive.

(** * Переходная система поиска для FOHH с конструкцией [GRule]

    Правила переходов задают поиск непосредственно по формулам Rule,
    без обращения к чистому переводу. Узел [RPrepare] выполняет
    сопоставление. После успеха [RRuleProduct] запускает запрос; для
    каждого его ответа вычисляется своя [derive_ctx], которая попадает
    только в лексический контекст соответствующего продолжения.

    При открытии квантора существования создаётся свежая логическая
    переменная [LVar] текущего уровня; всеобщая цель создаёт свежую
    eigen-переменную [EVar] следующего уровня. Связанная переменная [BVar]
    получает соответствующий runtime-терм через окружение. Обратный вывод
    по всеобщей программной формуле также создаёт свежую [LVar].

    Как и в чистом поиске, суммы чередуют ветви, а произведения сохраняют
    остаток левой ветви и создают продолжение на каждом ответе. Потоки могут
    быть бесконечными. Метка [RPrepareReject] означает лишь конечный отказ
    синтаксического сопоставления при вызове [prepare]; она не
    является доказательством семантической ложности правила. Отсутствие
    шага в произвольном, некорректном дереве также не считается отказом.
    Наблюдение ответа требует только конечного числа шагов до его метки.
    При сведении к равномерному выводу из этого префикса можно выделить
    ответ запроса и ветвь с соответствующей производной. *)

(** ** Деревья, метки и возобновление продолжений *)

(** Продолжение конъюнкции хранит настоящий контекст, окружение, уровень
    и остаток цели; состояние будет передано от левой ветви. *)
Record continuation := {
  rcont_context : RF.context;
  rcont_binders : Type;
  rcont_env : environment rcont_binders;
  rcont_level : nat;
  rcont_goal : RF.goal rcont_binders
}.

(** Сохранённые данные применения [GRule]. Свежие имена и sigma относятся
    к фазе подготовки; [q] решается в исходных [ctx] и [env]. *)
Record rule_continuation := {
  rr_context : RF.context;
  rr_binders : Type;
  rr_env : environment rr_binders;
  rr_level : nat;
  rr_query : RF.goal rr_binders;
  rr_open_premise : RF.goal rr_binders;
  rr_open_conclusion : RF.clause rr_binders;
  rr_fresh : list variable;
  rr_match_store : StoreImpl.t;
  rr_continuation : RF.goal rr_binders
}.

(** Узлы сохраняют типы связанных имён и настоящие лексические окружения.
    [RPrepare] — отдельная промежуточная фаза до запуска запроса. *)
Inductive search_tree : Type :=
| RLeaf : forall {B}, RF.context -> environment B -> nat -> RF.goal B ->
    state -> search_tree
| RSelect : RF.context -> RF.context -> nat -> nat -> runtime_term -> state ->
    search_tree
| RBackchain : forall {B}, RF.context -> environment B -> nat ->
    RF.clause B -> nat -> runtime_term -> state -> search_tree
| RPrepare : forall {B}, RF.context -> environment B -> nat ->
    RF.goal B -> forall n : nat, RF.goal (RF.binders n B) ->
    RF.clause (RF.binders n B) -> RF.goal B -> state -> search_tree
| RSum : search_tree -> search_tree -> search_tree
| RProduct : search_tree -> continuation -> search_tree
| RRuleProduct : search_tree -> rule_continuation -> search_tree.

(** Внешняя конфигурация останавливается либо содержит активное дерево. *)
Inductive configuration : Type :=
| RStop : configuration
| RRunning : search_tree -> configuration.

(** Внутренний такт, конечный тупик, ответ и отказ подготовки различимы.
    Ни [RDeadEnd], ни [RPrepareReject] сами по себе не говорят о семантике. *)
Inductive label : Type :=
| RTick : label
| RDeadEnd : label
| RAnswer : state -> label
| RPrepareReject : label.

(** В обычном произведении продолжение возобновляется с ответом слева. *)
Definition resume (k : continuation) (s : state) : search_tree :=
  RLeaf (rcont_context k) (rcont_env k) (rcont_level k)
    (rcont_goal k) s.

(** Возобновление строит производную из выданного состояния запроса
    и сохранённого контекста, а затем добавляет её к контексту [K].
    Продолжение получает хранилище именно этого ответа. *)
Definition resume_rule (k : rule_continuation) (s : state)
    (S : store_normalizes (store s)) : search_tree :=
  let derived := RD.derive_ctx s S (rr_env k) (rr_query k)
      (rr_open_premise k) (rr_open_conclusion k) (rr_fresh k)
      (rr_match_store k) (rr_context k) in
  let local_clause : RF.closure :=
    {| RF.closure_binders := rr_binders k;
       RF.closure_clause := derived;
       RF.closure_env := rr_env k |} in
  RLeaf (local_clause :: rr_context k) (rr_env k) (rr_level k)
    (rr_continuation k) s.

(** ** Переходы поиска и наблюдаемый поток *)

(** Один шаг поиска задаётся отношением; существование шага для всех
    синтаксически произвольных узлов не предполагается. *)
Inductive step : search_tree -> label -> configuration -> Prop :=
| Step_true : forall B ctx (env : environment B) level s,
    step (RLeaf ctx env level RF.GTrue s) (RAnswer s) RStop
| Step_false : forall B ctx (env : environment B) level s,
    step (RLeaf ctx env level RF.GFalse s) RDeadEnd RStop
| Step_eq_success : forall B ctx (env : environment B) level a b a' b' s s',
    apply_bound_env env a = a' -> apply_bound_env env b = b' ->
    unify [(a', b')] s (Some s') ->
    step (RLeaf ctx env level (RF.GEq a b) s) (RAnswer s') RStop
| Step_eq_failure : forall B ctx (env : environment B) level a b a' b' s,
    apply_bound_env env a = a' -> apply_bound_env env b = b' ->
    unify [(a', b')] s None ->
    step (RLeaf ctx env level (RF.GEq a b) s) RDeadEnd RStop
| Step_or : forall B ctx (env : environment B) level a b s,
    step (RLeaf ctx env level (RF.GOr a b) s) RTick
      (RRunning (RSum (RLeaf ctx env level a s)
                      (RLeaf ctx env level b s)))
| Step_and : forall B ctx (env : environment B) level a b s,
    step (RLeaf ctx env level (RF.GAnd a b) s) RTick
      (RRunning (RProduct (RLeaf ctx env level a s)
        {| rcont_context := ctx; rcont_binders := _; rcont_env := env;
           rcont_level := level; rcont_goal := b |}))
| Step_exists : forall B ctx (env : environment B) level g s,
    step (RLeaf ctx env level (RF.GExists g) s) RTick
      (RRunning (RLeaf ctx (extend_environment (fst (fresh level s)) env)
        level g (snd (fresh level s))))
| Step_forall : forall B ctx (env : environment B) level g s,
    step (RLeaf ctx env level (RF.GForall g) s) RTick
      (RRunning (RLeaf ctx
        (extend_environment (EVar (next_id s, S level)) env) (S level) g
        {| store := store s; next_id := S (next_id s) |}))
| Step_implies : forall B ctx (env : environment B) level d g s,
    step (RLeaf ctx env level (RF.GImplies d g) s) RTick
      (RRunning (RLeaf
        ({| RF.closure_binders := B; RF.closure_clause := d;
            RF.closure_env := env |} :: ctx) env level g s))
| Step_atom : forall B ctx (env : environment B) level p t t' s,
    apply_bound_env env t = t' ->
    step (RLeaf ctx env level (RF.GAtom p t) s) RTick
      (RRunning (RSelect ctx ctx level p t' s))
| Step_rule_enter : forall B ctx (env : environment B) level q n a d k s,
    step (RLeaf ctx env level (RF.GRule q n a d k) s) RTick
      (RRunning (RPrepare ctx env level q n a d k s))
| Step_prepare_success : forall B ctx (env : environment B) level q n a d k s
    (vs : list variable) (a' : RF.goal B) (d' : RF.clause B)
    (sigma : StoreImpl.t) (s' : state)
    (S : store_normalizes (store s)),
    RP.prepare level s S env q n a d = Some (vs, a', d', sigma, s') ->
    step (RPrepare ctx env level q n a d k s) RTick
      (RRunning (RRuleProduct (RLeaf ctx env level q s')
        {| rr_context := ctx; rr_binders := B; rr_env := env;
           rr_level := level; rr_query := q; rr_open_premise := a';
           rr_open_conclusion := d'; rr_fresh := vs;
           rr_match_store := sigma; rr_continuation := k |}))
| Step_prepare_reject : forall B ctx (env : environment B) level q n a d k s
    (S : store_normalizes (store s)),
    RP.prepare level s S env q n a d = None ->
    step (RPrepare ctx env level q n a d k s) RPrepareReject RStop
| Step_select_nil : forall ctx level p t s,
    step (RSelect ctx [] level p t s) RDeadEnd RStop
| Step_select_cons : forall B ctx d (env : environment B) rest level p t s,
    step (RSelect ctx
      ({| RF.closure_binders := B; RF.closure_clause := d;
          RF.closure_env := env |} :: rest) level p t s) RTick
      (RRunning (RSum (RBackchain ctx env level d p t s)
                      (RSelect ctx rest level p t s)))
| Step_back_and : forall B ctx (env : environment B) level a b p t s,
    step (RBackchain ctx env level (RF.DAnd a b) p t s) RTick
      (RRunning (RSum (RBackchain ctx env level a p t s)
                      (RBackchain ctx env level b p t s)))
| Step_back_forall : forall B ctx (env : environment B) level d p t s,
    step (RBackchain ctx env level (RF.DForall d) p t s) RTick
      (RRunning (RBackchain ctx
        (extend_environment (fst (fresh level s)) env) level d p t
        (snd (fresh level s))))
| Step_back_atom_other : forall B ctx (env : environment B) level q head p t s,
    q <> p ->
    step (RBackchain ctx env level (RF.DAtom q head) p t s) RDeadEnd RStop
| Step_back_atom_success : forall B ctx (env : environment B) level p head
    h t s s',
    apply_bound_env env head = h -> unify [(h, t)] s (Some s') ->
    step (RBackchain ctx env level (RF.DAtom p head) p t s)
      (RAnswer s') RStop
| Step_back_atom_failure : forall B ctx (env : environment B) level p head
    h t s,
    apply_bound_env env head = h -> unify [(h, t)] s None ->
    step (RBackchain ctx env level (RF.DAtom p head) p t s) RDeadEnd RStop
| Step_back_implies_other : forall B ctx (env : environment B) level body q
    head p t s,
    q <> p ->
    step (RBackchain ctx env level (RF.DImplies body q head) p t s)
      RDeadEnd RStop
| Step_back_implies_success : forall B ctx (env : environment B) level body
    p head h t s s',
    apply_bound_env env head = h -> unify [(h, t)] s (Some s') ->
    step (RBackchain ctx env level (RF.DImplies body p head) p t s) RTick
      (RRunning (RLeaf ctx env level body s'))
| Step_back_implies_failure : forall B ctx (env : environment B) level body
    p head h t s,
    apply_bound_env env head = h -> unify [(h, t)] s None ->
    step (RBackchain ctx env level (RF.DImplies body p head) p t s)
      RDeadEnd RStop
| Step_sum_stop : forall left right l,
    step left l RStop -> step (RSum left right) l (RRunning right)
| Step_sum_more : forall left right left' l,
    step left l (RRunning left') ->
    step (RSum left right) l (RRunning (RSum right left'))
| Step_product_nonanswer_stop : forall left k l,
    (match l with RAnswer _ => False | _ => True end) ->
    step left l RStop -> step (RProduct left k) RTick RStop
| Step_product_nonanswer_more : forall left left' k l,
    (match l with RAnswer _ => False | _ => True end) ->
    step left l (RRunning left') ->
    step (RProduct left k) RTick (RRunning (RProduct left' k))
| Step_product_answer_stop : forall left k s,
    step left (RAnswer s) RStop ->
    step (RProduct left k) RTick (RRunning (resume k s))
| Step_product_answer_more : forall left left' k s,
    step left (RAnswer s) (RRunning left') ->
    step (RProduct left k) RTick
      (RRunning (RSum (resume k s) (RProduct left' k)))
| Step_rule_product_nonanswer_stop : forall left k l,
    (match l with RAnswer _ => False | _ => True end) ->
    step left l RStop -> step (RRuleProduct left k) RTick RStop
| Step_rule_product_nonanswer_more : forall left left' k l,
    (match l with RAnswer _ => False | _ => True end) ->
    step left l (RRunning left') ->
    step (RRuleProduct left k) RTick
      (RRunning (RRuleProduct left' k))
| Step_rule_product_answer_stop : forall left k s
    (S : store_normalizes (store s)),
    step left (RAnswer s) RStop ->
    step (RRuleProduct left k) RTick
      (RRunning (resume_rule k s S))
| Step_rule_product_answer_more : forall left left' k s
    (S : store_normalizes (store s)),
    step left (RAnswer s) (RRunning left') ->
    step (RRuleProduct left k) RTick
      (RRunning (RSum (resume_rule k s S) (RRuleProduct left' k))).

(** Коиндуктивное отношение связывает исполнение с потоком наблюдаемых
    меток. Пустой поток соответствует остановке. *)
CoInductive executes : configuration -> @stream label -> Prop :=
| Executes_stop : executes RStop Nil
| Executes_step : forall tree l next rest,
    step tree l next -> executes next rest ->
    executes (RRunning tree) (Cons l rest).

(** Безопасность ответа проверяется общим для обоих поисков инвариантом. *)
Notation state_wf := search_state_wf (only parsing).

(** ** Локальная корректность узлов и достижимость *)

(** Корректность листа включает его фактический лексический контекст,
    окружение и формулу при текущих границе идентификаторов и уровне. *)
Definition leaf_wf {B} (ctx : RF.context) (env : environment B)
    (level : nat) (g : RF.goal B) (s : state) : Prop :=
  state_wf s /\ RF.context_wf (next_id s) level ctx /\
  @PureFormulas.environment_wf B (next_id s) level env /\
  RF.goal_wf (next_id s) level g.

(** Корректность узла подготовки проверяет исходный [GRule], в частности
    его query, continuation, предпосылку и заключение. *)
Definition prepare_wf {B} (ctx : RF.context) (env : environment B)
    (level : nat) (q : RF.goal B) (n : nat)
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    (k : RF.goal B) (s : state) : Prop :=
  leaf_wf ctx env level (RF.GRule q n a d k) s.

(** Корректность обратного вывода дополнительно проверяет выбранную
    программную формулу и цель атома. *)
Definition backchain_wf {B} (ctx : RF.context) (env : environment B)
    (level : nat) (d : RF.clause B) (target : runtime_term)
    (s : state) : Prop :=
  state_wf s /\ RF.context_wf (next_id s) level ctx /\
  @PureFormulas.environment_wf B (next_id s) level env /\
  RF.clause_wf (next_id s) level d /\
  Terms.runtime_term_wf (next_id s) level target.

(** Корректность выбора правила включает полный и оставшийся контексты. *)
Definition select_wf (ctx remaining : RF.context) (level : nat)
    (target : runtime_term) (s : state) : Prop :=
  state_wf s /\ RF.context_wf (next_id s) level ctx /\
  RF.context_wf (next_id s) level remaining /\
  Terms.runtime_term_wf (next_id s) level target.

(** Все сконструированные узлы поиска локально пригодны к следующему шагу.
    Для произведений проверяется активная левая ветвь: возобновление будет
    отдельной ветвью суммы и проверяется при следующем такте. *)
Fixpoint tree_ready (tree : search_tree) : Prop :=
  match tree with
  | RLeaf ctx env level g s => leaf_wf ctx env level g s
  | RSelect ctx rest level _ target s => select_wf ctx rest level target s
  | RBackchain ctx env level d _ target s =>
      backchain_wf ctx env level d target s
  | RPrepare ctx env level q n a d k s =>
      prepare_wf ctx env level q n a d k s
  | RSum lhs rhs => tree_ready lhs /\ tree_ready rhs
  | RProduct lhs _ => tree_ready lhs
  | RRuleProduct lhs _ => tree_ready lhs
  end.

(** Каждый конечный продолжающийся префикс задаёт достижимое дерево. *)
Inductive tree_reaches : search_tree -> search_tree -> Prop :=
| Reaches_refl : forall t, tree_reaches t t
| Reaches_step : forall t l u v,
    step t l (RRunning u) -> tree_reaches u v -> tree_reaches t v.

(** Достижимость транзитивна: конечные продолжающиеся префиксы можно
    склеить. *)
Lemma tree_reaches_trans : forall a b c,
    tree_reaches a b -> tree_reaches b c -> tree_reaches a c.
Proof.
  intros a b c H. revert c.
  induction H; intros c Hbc.
  - exact Hbc.
  - eapply Reaches_step; [exact H|]. eapply IHtree_reaches; exact Hbc.
Qed.

(** Для бесконечной трассы требуется готовность каждого конечного
    продолжения. Это явный сертификат трассы, а не обещание завершения. *)
Definition future_ready (t : search_tree) : Prop :=
  forall u, tree_reaches t u -> tree_ready u.

(** ** Корректность унификации и подготовки *)

(** Нормализуемость хранилища сохраняется при успешном корректном вызове
    унификации; остальные части [state_wf] также наследуются. *)
Lemma unify_state_wf : forall work s out,
    state_wf s -> equations_below (next_id s) work ->
    unify work s (Some out) -> state_wf out /\ next_id s <= next_id out.
Proof.
  intros work s out [FS [SN SC]] B U.
  destruct (unify_preserves_store_normalization work s out U FS B SN)
    as [FS' [Bound [SN' Norm]]].
  split; [|exact Bound]. split; [exact FS'|]. split; [exact SN'|].
  eapply unify_preserves_scoped_store; eauto.
Qed.

(** Увеличение счётчика при неизменном хранилище сохраняет корректность
    состояния. Это, в частности, относится к свежим именам [GRule]. *)
Lemma state_wf_grow : forall s n,
    state_wf s -> state_wf
      {| store := store s; next_id := next_id s + n |}.
Proof.
  intros s n [FS [SN SC]]. unfold state_wf; simpl. split.
  - unfold fresh_state, store_below in FS.
    unfold fresh_state, store_below; simpl. intros x t L.
    destruct (FS x t L) as [X T]. split; [lia|].
    change (ids_below (next_id s + n) t).
    eapply (ids_below_mono (next_id s) (next_id s + n) t).
    + apply Nat.le_add_r.
    + exact T.
  - split; assumption.
Qed.

(** Если локально готовая [GRule]-цель успешно подготовлена, новое состояние
    сохраняет все три компонента [state_wf]: свежесть, нормализуемость и
    ограниченность уровней хранилища. [prepare_spec] фиксирует, что меняется
    только счётчик и увеличивается ровно на число связанных имён. *)
Theorem prepare_state_invariant : forall B level (s : state)
    (S : store_normalizes (store s)) (env : environment B)
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B))
    (vs : list variable) (a' : RF.goal B) (d' : RF.clause B)
    (sigma : StoreImpl.t) (s' : state),
  state_wf s ->
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, s') ->
  state_wf s' /\ next_id s' = next_id s + n /\ store s' = store s.
Proof.
  intros B level s S env q n a d vs a' d' sigma s' SW Prepared.
  destruct (RP.prepare_spec B level s S env q n a d vs a' d' sigma s'
      Prepared) as [_ [_ [Next [StoreSame _]]]].
  assert (StateEq : s' =
      {| store := store s; next_id := next_id s + n |}).
  { destruct s' as [st id]. simpl in *. subst st id. reflexivity. }
  split.
  - rewrite StateEq. apply state_wf_grow. exact SW.
  - split; assumption.
Qed.

(** Успешная подготовка открывает предпосылку и заключение корректными
    относительно новой границы идентификаторов; это использует ровно
    входные проверки формул, нужные телескопическому открытию. *)
Theorem prepare_opened_formulas_wf : forall B (ctx : RF.context) level
    (s : state)
    (S : store_normalizes (store s)) (env : environment B)
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) (k : RF.goal B)
    (vs : list variable) (a' : RF.goal B) (d' : RF.clause B)
    (sigma : StoreImpl.t) (s' : state),
  prepare_wf ctx env level q n a d k s ->
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, s') ->
  RF.goal_wf (next_id s + n) level a' /\
  RF.clause_wf (next_id s + n) level d'.
Proof.
  intros B ctx level s S env q n a d k vs a' d' sigma s' W Prepared.
  destruct W as [_ [_ [_ [Q [A [D K]]]]]].
  exact (RP.prepare_opened_wf B level s S env q n a d vs a' d' sigma s'
    Prepared A D).
Qed.

(** ** Прогресс готового дерева *)

(** Один локально готовый лист имеет конечный следующий такт либо ответ.
    Завершимость отдельной унификации берётся из сертифицированного
    [unify_terminates]; это не утверждает завершимость дерева поиска. *)
Definition leaf_progress {B} ctx (env : environment B) level
    (g : RF.goal B) s (W : leaf_wf ctx env level g s) :
    {l : label & {next : configuration &
      step (RLeaf ctx env level g s) l next /\
      (match l with RAnswer out => state_wf out | _ => True end)}}.
Proof.
  destruct W as [[FS [SN SC]] [CW [EW GW]]].
  destruct g; simpl in GW.
  - exists RTick, (RRunning (RSelect ctx ctx level n (apply_bound_env env t) s)).
    split; [now apply Step_atom|exact I].
  - destruct GW as [Wa Wb].
    set (a' := apply_bound_env env t).
    set (b' := apply_bound_env env t0).
    assert (Bnd : equations_below (next_id s) [(a', b')]).
    { constructor; [simpl; split|constructor].
      - exact (proj1 (instantiate_wf t env (next_id s) level a' Wa EW
          eq_refl)).
      - exact (proj1 (instantiate_wf t0 env (next_id s) level b' Wb EW
          eq_refl)). }
    destruct (unify_terminates [(a', b')] s FS SN Bnd) as [out U].
    destruct out as [s'|].
    + exists (RAnswer s'), RStop. split.
      * eapply Step_eq_success; eauto.
      * exact (proj1 (unify_state_wf _ _ _ (conj FS (conj SN SC)) Bnd U)).
    + exists RDeadEnd, RStop. split.
      * eapply Step_eq_failure; eauto.
      * exact I.
  - exists (RAnswer s), RStop. split; [constructor|].
    exact (conj FS (conj SN SC)).
  - exists RDeadEnd, RStop. split; [constructor|exact I].
  - exists RTick, (RRunning (RProduct (RLeaf ctx env level g1 s)
      {| rcont_context := ctx; rcont_binders := B; rcont_env := env;
         rcont_level := level; rcont_goal := g2 |})).
    split; [apply Step_and|exact I].
  - exists RTick, (RRunning (RSum (RLeaf ctx env level g1 s)
      (RLeaf ctx env level g2 s))). split; [apply Step_or|exact I].
  - exists RTick, (RRunning (RLeaf ctx
      (extend_environment (fst (fresh level s)) env) level g
      (snd (fresh level s)))). split; [apply Step_exists|exact I].
  - exists RTick, (RRunning (RLeaf ctx
      (extend_environment (EVar (next_id s, S level)) env) (S level) g
      {| store := store s; next_id := S (next_id s) |})).
    split; [apply Step_forall|exact I].
  - exists RTick, (RRunning (RLeaf
      ({| RF.closure_binders := B; RF.closure_clause := c;
          RF.closure_env := env |} :: ctx) env level g s)).
    split; [apply Step_implies|exact I].
  - exists RTick, (RRunning (RPrepare ctx env level g1 n g2 c g3 s)).
    split; [apply Step_rule_enter|exact I].
Defined.

(** Локально готовый узел обратного вывода также может сделать следующий
    шаг. Сопоставление головы с целью завершается отдельным сертификатом
    унификации и конечный отказ остаётся только тупиком данной ветви. *)
Definition backchain_progress {B} ctx (env : environment B) level
    (d : RF.clause B) p target s
    (W : backchain_wf ctx env level d target s) :
    {l : label & {next : configuration &
      step (RBackchain ctx env level d p target s) l next /\
      (match l with RAnswer out => state_wf out | _ => True end)}}.
Proof.
  destruct W as [[FS [SN SC]] [CW [EW [DW TW]]]].
  destruct d; simpl in DW.
  - destruct (Nat.eq_dec n p) as [Eq|Ne].
    + subst n. set (h := apply_bound_env env t).
      assert (Bnd : equations_below (next_id s) [(h, target)]).
      { constructor; [simpl; split|constructor].
        - exact (proj1 (instantiate_wf t env (next_id s) level h DW EW
            eq_refl)).
        - exact (proj1 TW). }
      destruct (unify_terminates [(h, target)] s FS SN Bnd) as [out U].
      destruct out as [s'|].
      * exists (RAnswer s'), RStop. split.
        -- eapply Step_back_atom_success; eauto.
        -- exact (proj1 (unify_state_wf _ _ _ (conj FS (conj SN SC))
             Bnd U)).
      * exists RDeadEnd, RStop. split.
        -- eapply Step_back_atom_failure; eauto.
        -- exact I.
    + exists RDeadEnd, RStop. split.
      * now apply Step_back_atom_other.
      * exact I.
  - destruct DW as [BodyW HeadW].
    destruct (Nat.eq_dec n p) as [Eq|Ne].
    + subst n. set (h := apply_bound_env env t).
      assert (Bnd : equations_below (next_id s) [(h, target)]).
      { constructor; [simpl; split|constructor].
        - exact (proj1 (instantiate_wf t env (next_id s) level h HeadW EW
            eq_refl)).
        - exact (proj1 TW). }
      destruct (unify_terminates [(h, target)] s FS SN Bnd) as [out U].
      destruct out as [s'|].
      * exists RTick, (RRunning (RLeaf ctx env level g s')). split.
        -- eapply Step_back_implies_success; eauto.
        -- exact I.
      * exists RDeadEnd, RStop. split.
        -- eapply Step_back_implies_failure; eauto.
        -- exact I.
    + exists RDeadEnd, RStop. split.
      * now apply Step_back_implies_other.
      * exact I.
  - exists RTick, (RRunning (RBackchain ctx
      (extend_environment (fst (fresh level s)) env) level d p target
      (snd (fresh level s)))). split; [apply Step_back_forall|exact I].
  - exists RTick, (RRunning (RSum (RBackchain ctx env level d1 p target s)
      (RBackchain ctx env level d2 p target s))).
    split; [apply Step_back_and|exact I].
Defined.

(** Каждый готовый узел дерева поиска имеет следующий такт или ответ.
    Метка и преемник вычислимы, а сертификаты шага и ответа образуют
    конъюнкцию в [Prop] и стираются при экстракции.
    Сумма шагает по левой ветви; произведение скрывает ответы и запускает
    продолжение; [RRuleProduct] отдельно обобщает каждый ответ query. *)
Fixpoint tree_progress (tree : search_tree) : tree_ready tree ->
    {l : label & {next : configuration &
      step tree l next /\
      (match l with RAnswer out => state_wf out | _ => True end)}}.
Proof.
  destruct tree as [B ctx env level g s|ctx rem level p target s|
      B ctx env level d p target s|B ctx env level q n a d k s|
      lhs rhs|lhs k|lhs k]; simpl; intro W.
  - exact (leaf_progress ctx env level g s W).
  - destruct rem as [|[B d env] rest].
    + exists RDeadEnd, RStop. split; [constructor|exact I].
    + exists RTick, (RRunning (RSum
        (RBackchain ctx env level d p target s)
        (RSelect ctx rest level p target s))).
      split; [apply Step_select_cons|exact I].
  - exact (backchain_progress ctx env level d p target s W).
  - destruct W as [[FS [SN SC]] [CW [EW [QW [AW [DW KW]]]]]].
    destruct (RP.prepare level s SN env q n a d) as
      [[[[[vs a'] d'] sigma] s']|] eqn:Prepared.
    + exists RTick, (RRunning (RRuleProduct (RLeaf ctx env level q s')
        {| rr_context := ctx; rr_binders := B; rr_env := env;
           rr_level := level; rr_query := q; rr_open_premise := a';
           rr_open_conclusion := d'; rr_fresh := vs;
           rr_match_store := sigma; rr_continuation := k |})).
      split.
      * eapply Step_prepare_success with (S := SN); exact Prepared.
      * exact I.
    + exists RPrepareReject, RStop. split.
      * eapply Step_prepare_reject with (S := SN).
        exact Prepared.
      * exact I.
  - destruct W as [WL WR].
    destruct (tree_progress lhs WL) as [l [[|left'] [S A]]].
    + exists l, (RRunning rhs). split; [now apply Step_sum_stop|exact A].
    + exists l, (RRunning (RSum rhs left')).
      split; [now apply Step_sum_more|exact A].
  - destruct (tree_progress lhs W) as [l [[|left'] [S A]]].
    + destruct l as [| |s'|].
      * exists RTick, RStop. split.
         -- eapply Step_product_nonanswer_stop with (l := RTick);
              [exact I|exact S].
        -- exact I.
      * exists RTick, RStop. split.
         -- eapply Step_product_nonanswer_stop with (l := RDeadEnd);
              [exact I|exact S].
        -- exact I.
      * exists RTick, (RRunning (resume k s')). split.
        -- now apply Step_product_answer_stop.
        -- exact I.
      * exists RTick, RStop. split.
         -- eapply Step_product_nonanswer_stop with (l := RPrepareReject);
              [exact I|exact S].
        -- exact I.
    + destruct l as [| |s'|].
      * exists RTick, (RRunning (RProduct left' k)). split.
         -- eapply Step_product_nonanswer_more with (l := RTick);
              [exact I|exact S].
        -- exact I.
      * exists RTick, (RRunning (RProduct left' k)). split.
         -- eapply Step_product_nonanswer_more with (l := RDeadEnd);
              [exact I|exact S].
        -- exact I.
      * exists RTick, (RRunning (RSum (resume k s')
          (RProduct left' k))). split.
        -- now apply Step_product_answer_more.
        -- exact I.
      * exists RTick, (RRunning (RProduct left' k)). split.
         -- eapply Step_product_nonanswer_more with (l := RPrepareReject);
              [exact I|exact S].
        -- exact I.
  - destruct (tree_progress lhs W) as [l [[|left'] [S A]]].
    + destruct l as [| |s'|].
      * exists RTick, RStop. split.
         -- eapply Step_rule_product_nonanswer_stop with (l := RTick);
              [exact I|exact S].
        -- exact I.
      * exists RTick, RStop. split.
         -- eapply Step_rule_product_nonanswer_stop with (l := RDeadEnd);
              [exact I|exact S].
        -- exact I.
      * exists RTick, (RRunning (resume_rule k s'
          (proj1 (proj2 A)))). split.
        -- apply Step_rule_product_answer_stop with (S := proj1 (proj2 A)).
           exact S.
        -- exact I.
      * exists RTick, RStop. split.
         -- eapply Step_rule_product_nonanswer_stop with
              (l := RPrepareReject); [exact I|exact S].
        -- exact I.
    + destruct l as [| |s'|].
      * exists RTick, (RRunning (RRuleProduct left' k)). split.
         -- eapply Step_rule_product_nonanswer_more with (l := RTick);
              [exact I|exact S].
        -- exact I.
      * exists RTick, (RRunning (RRuleProduct left' k)). split.
         -- eapply Step_rule_product_nonanswer_more with (l := RDeadEnd);
              [exact I|exact S].
        -- exact I.
      * exists RTick, (RRunning (RSum
          (resume_rule k s' (proj1 (proj2 A))) (RRuleProduct left' k))). split.
        -- apply Step_rule_product_answer_more with (S := proj1 (proj2 A)).
           exact S.
        -- exact I.
      * exists RTick, (RRunning (RRuleProduct left' k)). split.
         -- eapply Step_rule_product_nonanswer_more with
              (l := RPrepareReject); [exact I|exact S].
        -- exact I.
Defined.

(** ** Построение исполнения из будущей готовности *)

(** Готовность всех конечных продолжений даёт следующий такт. *)
Lemma future_ready_progress : forall t,
    future_ready t ->
    {l : label & {next : configuration &
      step t l next /\
      (match l with RAnswer out => state_wf out | _ => True end)}}.
Proof.
  intros t H. apply tree_progress. apply H. constructor.
Defined.

(** Будущая готовность наследуется живым преемником. *)
Lemma future_ready_after : forall t l u,
    future_ready t -> step t l (RRunning u) -> future_ready u.
Proof.
  intros t l u H S v R. apply H.
  eapply Reaches_step; eauto.
Qed.

(** Из явного сертификата будущей готовности строится коиндуктивный поток
    меток; остановка даёт пустой поток, а бесконечная трасса может не иметь
    ответов. *)
CoFixpoint ready_trace (c : configuration)
    (H : match c with RStop => True | RRunning t => future_ready t end)
    : @stream label :=
  match c as c0 return
    (match c0 with RStop => True | RRunning t => future_ready t end) ->
      @stream label with
  | RStop => fun _ => Nil
  | RRunning t => fun W =>
      match future_ready_progress t W with
      | existT _ l (existT _ RStop (conj _ _)) =>
          Cons l (ready_trace RStop I)
      | existT _ l (existT _ (RRunning u) (conj St _)) =>
          Cons l (ready_trace (RRunning u)
            (future_ready_after t l u W St))
      end
  end H.

(** Коиндуктивно построенный поток удовлетворяет отношению исполнения. *)
Theorem ready_trace_executes : forall c H,
    executes c (ready_trace c H).
Proof.
  cofix CIH. intros [|t] H.
  - rewrite (helper_eq (ready_trace RStop H)). simpl. constructor.
  - rewrite (helper_eq (ready_trace (RRunning t) H)). simpl.
    destruct (future_ready_progress t H) as [l [[|u] [S A]]]; simpl.
    + eapply Executes_step; [exact S|apply CIH].
    + eapply Executes_step; [exact S|apply CIH].
Qed.

(** ** Эквивалентность ответов на исходной границе *)

(** Семантическое наблюдение ответа на исходной границе сравнивает множества
    допустимых моделей только по старым переменным. Счётчики и конкретные имена
    с идентификаторами не ниже [bound] не сравниваются; они влияют на ответ,
    только если ограничивают возможные значения старых переменных. Это
    определение наблюдения, а не утверждение soundness или полноты поиска. *)
Definition answer_equiv_below (bound : nat) (s t : state) : Prop :=
  (forall rho, scoped_instance rho -> store_model rho (store s) ->
     exists sigma, scoped_instance sigma /\ store_model sigma (store t) /\
       same_below bound rho sigma) /\
  (forall sigma, scoped_instance sigma -> store_model sigma (store t) ->
     exists rho, scoped_instance rho /\ store_model rho (store s) /\
       same_below bound sigma rho).

(** Наблюдательная эквивалентность ответа рефлексивна: модель сопоставляется
    сама с собой и тождественные подстановки совпадают ниже границы. *)
Lemma answer_equiv_below_refl : forall bound s,
    answer_equiv_below bound s s.
Proof.
  intros bound s; split.
  - intros rho Scoped Model. exists rho. split; [exact Scoped|].
    split; [exact Model|]. unfold same_below. intros x Below.
    reflexivity.
  - intros rho Scoped Model. exists rho. split; [exact Scoped|].
    split; [exact Model|]. unfold same_below. intros x Below.
    reflexivity.
Qed.

(** Наблюдательная эквивалентность симметрична: две части определения
    меняются местами, а [same_below] симметрично по равенству. *)
Lemma answer_equiv_below_sym : forall bound s t,
    answer_equiv_below bound s t -> answer_equiv_below bound t s.
Proof.
  intros bound s t [Forward Backward]. split; [exact Backward|].
  intros rho Scoped Model.
  destruct (Forward rho Scoped Model) as [sigma [Scoped' [Model' Equal]]].
  exists sigma; split; [exact Scoped'|]. split; [exact Model'|].
  intros x Below. exact (Equal x Below).
Qed.

(** Далее один и тот же переход рассматривается с двух сторон: конечный
    префикс можно вычислить по бюджету шагов, а конкретную выдачу —
    разложить по ветвям составного дерева для доказательства корректности. *)
