Require TermBinders Rule.RuleClosing Rule.RuleClosingOpening Utils.
From Stdlib Require Import List Arith Lia Setoid.
Import ListNotations.
Require Import Terms Store Substitution.Substitution Substitution.SubstitutionNormal
  Matching.Matching Matching.MatchingSoundness
  Rule.RuleFormulas Rule.RuleInstantiation Rule.Preparation.RulePreparation
  Rule.MatchingSyntax.RuleMatchingSyntaxFullInvariant.
Require Rule.MatchingSyntax.RuleMatchingSyntaxFormulas.
Require Pure.PureFormulas.
Require Rule.RuleSupport.

Module RF := RuleFormulas.
Module RI := RuleInstantiation.
Module M := Matching.
Module MS := MatchingSoundness.
Module RP := RulePreparation.
Module FI := RuleMatchingSyntaxFullInvariant.

(** * Производная формула по ответу запроса

    Подготовка определяет, какие имена телескопа связал сопоставитель, но
    ещё не определяет, какие имена можно обобщить. Для этого нужны сам
    ответ запроса и лексический контекст. Обобщаются свободные логические
    имена нормализованного запроса за вычетом имён образа программы и имён,
    захваченных законом. Последнее ограничение отличает рассматриваемое
    обобщение от правила Dietzen и Pfenning (§3.1), где вычитаются имена
    только образа программы.

    К обобщаемым именам добавляются выделенные имена телескопа, не связанные
    сопоставлением. Результат закрывается без захвата старых связанных имён.
    В поиске эта формула доступна исключительно в продолжении,
    возобновлённом по данному ответу запроса. *)

(** Операции телескопического закрытия логических имён. *)
Notation binders_map :=
  RuleClosing.binders_map (only parsing).
Notation fresh_nameD :=
  RuleClosing.fresh_nameD (only parsing).
Notation markerN :=
  RuleClosing.markerN (only parsing).
Notation swapRep :=
  RuleClosing.swapRep (only parsing).
Notation shTele :=
  RuleClosing.shTele (only parsing).
Notation mstream :=
  RuleClosing.mstream (only parsing).
Notation ms_lift :=
  RuleClosing.ms_lift (only parsing).
Notation teleOpt :=
  RuleClosing.teleOpt (only parsing).
Notation ms_tele :=
  RuleClosing.ms_tele (only parsing).
Notation closeTerm :=
  RuleClosing.closeTerm (only parsing).
Notation closeGen :=
  RuleClosing.closeGen (only parsing).
Notation closeCen :=
  RuleClosing.closeCen (only parsing).
Notation peelToOption :=
  RuleClosing.peelToOption (only parsing).
Notation peelToOption_marker :=
  RuleClosing.peelToOption_marker (only parsing).
Notation peelToOption_some :=
  RuleClosing.peelToOption_some (only parsing).
Notation subst0Gen :=
  RuleClosing.subst0Gen (only parsing).
Notation subst0Cen :=
  RuleClosing.subst0Cen (only parsing).
Notation subst0Cen_O :=
  RuleClosing.subst0Cen_O (only parsing).
Notation unswapN :=
  RuleClosing.unswapN (only parsing).
Notation close_body :=
  RuleClosing.close_body (only parsing).
Notation close_many :=
  RuleClosing.close_many (only parsing).
Notation closeTerm_wf :=
  RuleClosing.closeTerm_wf (only parsing).
Notation close_wf :=
  RuleClosing.close_wf (only parsing).
Notation close_many_wf :=
  RuleClosing.close_many_wf (only parsing).
Notation reassoc :=
  RuleClosing.reassoc (only parsing).
Notation peel :=
  RuleClosing.peel (only parsing).
Notation peel_fresh :=
  RuleClosing.peel_fresh (only parsing).

(** Открытие после закрытия возвращает подстановку свидетеля. *)
Notation shLift_pmap :=
  Utils.lift_pmap_option_map (only parsing).
Notation ms_lift_pmap :=
  RuleClosingOpening.ms_lift_pmap (only parsing).
Notation shTele_swapRep_pmap :=
  RuleClosingOpening.shTele_swapRep_pmap (only parsing).
Notation teleOpt_swapRep_pmap :=
  RuleClosingOpening.teleOpt_swapRep_pmap (only parsing).
Notation closeTerm_subst :=
  RuleClosingOpening.closeTerm_subst (only parsing).
Notation ms_tele_marker :=
  RuleClosingOpening.ms_tele_marker (only parsing).
Notation close_subst_fusion :=
  RuleClosingOpening.close_subst_fusion (only parsing).
Notation close_body_open :=
  RuleClosingOpening.close_body_open (only parsing).

(** Термовые правила переноса подстановки под связующие. *)
Notation rename_open_term_agree :=
  TermBinders.rename_open_term_agree (only parsing).
Notation rename_open_term_comp :=
  TermBinders.rename_open_term_comp (only parsing).
Notation rename_open_term_default_irrel :=
  TermBinders.rename_open_term_default_irrel (only parsing).

(** Формульные правила согласия и композиции открытий. *)
Notation binders_pmap_agree :=
  RuleInstantiation.binders_pmap_agree (only parsing).
Notation rename_open_agree :=
  RuleInstantiation.rename_open_agree (only parsing).
Notation binders_pmap_some :=
  RuleInstantiation.binders_pmap_some (only parsing).
Notation binders_pmap_comp :=
  RuleInstantiation.binders_pmap_comp (only parsing).
Notation rename_open_default_irrel :=
  RuleInstantiation.rename_open_default_irrel (only parsing).
Notation rename_open_comp :=
  RuleInstantiation.rename_open_comp (only parsing).
Notation env_binders :=
  RuleInstantiation.env_binders (only parsing).

(** ** Списки свободных логических переменных образов

    Списки свободных логических имён вычисляются по образам при нормальной
    подстановке [θ]. Обход совмещает нормализацию и сбор имён:
    лист [LVar x] даёт список переменных нормальной
    формы [θ(x)], лист [BVar b] — список переменных образа лексического
    значения [env b], также нормализованного по [θ];
    под встречными кванторами окружение продолжается безвредной
    константой (связанные имена свободных переменных не дают), а имена
    телескопов вложенных [GRule] связаны этими телескопами и дают пустой
    вклад. Вложенные программные формулы и вложенные [GRule]
    учитываются целиком. Списки могут содержать повторы
    и соединяются конкатенацией; проверка принадлежности не
    зависит от кратности. *)
(** Конкретная поддержка специализирует общий обход: нормализуются
    сам логический лист и лексическое значение связанного имени. *)
Definition term_free_norm (s : StoreImpl.t) (S : store_normalizes s)
    {B} (env : environment B) : term B -> list variable :=
  RuleSupport.term_support_by (fun x => normal_form s S (LVar x))
    (normal_form s S) env.

(** Поддержка нормализованной цели в заданном окружении. *)
Definition goal_free_norm (s : StoreImpl.t) (S : store_normalizes s) {B}
    : environment B -> RF.goal B -> list variable :=
  RuleSupport.goal_support_by (fun x => normal_form s S (LVar x))
    (normal_form s S).

(** Поддержка нормализованной программной формулы в заданном окружении. *)
Definition clause_free_norm (s : StoreImpl.t) (S : store_normalizes s) {B}
    : environment B -> RF.clause B -> list variable :=
  RuleSupport.clause_support_by (fun x => normal_form s S (LVar x))
    (normal_form s S).

(** Вычитание списков логических имён и его характеристика — специализации
    общих списочных операций на разрешимом равенстве имён. *)
Notation list_minus := (Utils.list_minus variable_eq_dec) (only parsing).
Notation list_minus_spec :=
  (Utils.list_minus_spec variable_eq_dec) (only parsing).

(** Подстановка образов сопоставления использует общий обход целей. *)
Notation sigma_subst_goal :=
  RuleInstantiation.sigma_subst_goal (only parsing).

(** Подстановка в заключение использует общий обход программных формул. *)
Notation sigma_subst_clause :=
  RuleInstantiation.sigma_subst_clause (only parsing).

(** Нормализация термов [θ] совпадает с подстановкой канонической
    нормальной подстановки: обе заменяют лист [LVar x] вставкой
    [lift_runtime] нормальной формы [θ(x)] = [θ̂ x]. *)
Lemma bridge_norm_term_solution : forall (s : StoreImpl.t)
    (S : store_normalizes s) B (t : term B),
  RP.norm_term s S t =
  Terms.solution_term (normal_substitution s S) t.
Proof.
  reflexivity.
Qed.

(** Нормализация целей и программных формул [θ] есть подстановка образов
    канонической нормальной подстановки [θ̂]. Равенство выполняется
    по определению обозначений. *)
Lemma bridge_norm_sigma_subst :
  (forall B (g : RF.goal B), forall s S,
    RP.norm_goal s S g =
    sigma_subst_goal (normal_substitution s S) g) /\
  (forall B (d : RF.clause B), forall s S,
    RP.norm_clause s S d =
    sigma_subst_clause (normal_substitution s S) d).
Proof.
  split; reflexivity.
Qed.

(** ** Производная программная формула

    [derive] по промежуточному состоянию [s_mid] (хранилище [θ]) и
    результатам фазы сопоставления [vs], [sigma] (и исходным открытым
    заключению [d']) вычисляет закрытие нормализованной производной:

    - [free(θG)] — список переменных нормализованного инстанцированного запроса;
    - [captured] — список переменных нормализованных образов открытых посылки и
      заключения без выделенных [vs];
    - [general] — [(free(θG) − free(θP)) − captured] по [prog_support]
      — списку переменных образа программы [P], предъявляемому вызывающим кодом;
    - [remain] — [X′ = X − dom σX]: выделенные, не связанные сопоставлением;
    - [quantified] — [nodup (general ++ remain)];
    - производная программная формула: нормализация [θ] от [sigma_subst σX d'];
    - закрытие [∀] по [quantified] типизированными связанными именами.

    Голова [quantified] становится внешним квантором. При непересечении
    [general] и [remain] это закрытие сначала по [general], затем по
    [remain]; при пересечении общие имена после [nodup] встречаются лишь
    один раз, и порядок определяется полученным списком.

    Для [captured] берутся открытые посылка и заключение с учётом
    лексического окружения и нормализации по ответу, но без применения
    [sigma]. Само тело строится иначе: к [d'] применяются [sigma] и затем
    нормализация по ответу. Исходное окружение остаётся в замыкании
    производной, с которым запускается продолжение. *)
Definition derive {B} (s_mid : state)
    (S_mid : store_normalizes (store s_mid)) (env : environment B)
    (q : RF.goal B) (a' : RF.goal B) (d' : RF.clause B)
    (vs : list variable) (sigma : StoreImpl.t)
    (prog_support : list variable) : RF.clause B :=
  let theta_g := goal_free_norm (store s_mid) S_mid env q in
  let captured := list_minus
    (goal_free_norm (store s_mid) S_mid env a' ++
     clause_free_norm (store s_mid) S_mid env d') vs in
  let general := list_minus (list_minus theta_g prog_support) captured in
  let remain := filter
    (fun x => match StoreImpl.lookup x sigma with
              | None => true | Some _ => false end) vs in
  let quantified := nodup variable_eq_dec (general ++ remain) in
  let sigma_x := store_lookup_instance sigma in
  let derived := RP.norm_clause (store s_mid) S_mid
    (sigma_subst_clause sigma_x d') in
  close_many quantified derived
.

(** ** Свойства вычисления производной программной формулы *)

(** Все переменные из остаточного списка [remain] — выделенные переменные
    [vs], не связанные сопоставлением [sigma] (шаг 4: [X′ = X − dom σX]). *)
Lemma derive_remain_spec : forall (vs : list variable) (sigma : StoreImpl.t) x,
  In x (filter (fun y => match StoreImpl.lookup y sigma with
                         | None => true | Some _ => false end) vs) ->
  In x vs /\ StoreImpl.lookup x sigma = None.
Proof.
  intros vs sigma x H. rewrite filter_In in H. destruct H as [X L].
  split; [exact X|]. destruct (StoreImpl.lookup x sigma) as [t|]; auto.
  discriminate.
Qed.

(** Структура результата [derive]: производная программная формула есть закрытие
    [∀] по списку [quantified], каждый элемент которого — либо обобщаемая
    переменная [general] (свободна в образе цели, не связана программой
    и не захвачена), либо несвязанная сопоставлением выделенная переменная
    [remain]; список без повторов. Это прямая расшифровка определения. *)
Lemma derive_structure : forall B (s_mid : state)
    (S_mid : store_normalizes (store s_mid)) (env : environment B)
    (q a' : RF.goal B) (d' : RF.clause B)
    (vs : list variable) (sigma : StoreImpl.t) (prog_support : list variable),
  let theta_g := goal_free_norm (store s_mid) S_mid env q in
  let captured := list_minus
    (goal_free_norm (store s_mid) S_mid env a' ++
     clause_free_norm (store s_mid) S_mid env d') vs in
  let general := list_minus (list_minus theta_g prog_support) captured in
  let remain := filter
    (fun x => match StoreImpl.lookup x sigma with
              | None => true | Some _ => false end) vs in
  let quantified := nodup variable_eq_dec (general ++ remain) in
  let sigma_x := fun x => match StoreImpl.lookup x sigma with
                         | Some t => t | None => LVar x end in
  let derived := RP.norm_clause (store s_mid) S_mid
    (sigma_subst_clause sigma_x d') in
  derive s_mid S_mid env q a' d' vs sigma prog_support =
    close_many quantified derived /\
  (forall x, In x quantified -> In x general \/ In x remain) /\
  NoDup quantified.
Proof.
  intros B s_mid S_mid env q a' d' vs sigma prog_support
    theta_g captured general remain quantified sigma_x derived.
  split; [reflexivity|]. split.
  - intros x X. apply nodup_In in X. apply in_app_or in X. auto.
  - apply NoDup_nodup.
Qed.

(** ** Корректность образов сопоставления для производной формулы

    Действующее обязательство [RuleSearchInvariants.derive_clause_wf_obligation]
    получает корректность образов [σ] из инварианта продолжения.
    Контрпример относится только к прежней формулировке без этой гарантии:
    подстановка [(0,0) ↦ LVar (100,0)] в незакрываемый лист [LVar (0,0)]
    нарушает границу [1]. Свежесть [vs] для [clause_wf] не требуется:
    закрываемые переменные связываются маркером и не проходят проверку
    идентификаторов. *)

(** Инвариант хранилища образов: каждая видимая связь корректна на
    заданных границе и уровне. *)
Definition store_wf_invariant (bound level : nat) (s : StoreImpl.t) : Prop :=
  forall x t, StoreImpl.lookup x s = Some t ->
              Terms.runtime_term_wf bound level t.

(** Пустое хранилище удовлетворяет инварианту тривиально. *)
Lemma store_wf_invariant_empty : forall bound level,
  store_wf_invariant bound level StoreImpl.empty.
Proof.
  intros bound level x t L. rewrite StoreImpl.lookup_empty in L.
  discriminate.
Qed.

(** Сопоставление сохраняет wf-инвариант: каждая новая связь выхода
    есть либо наследованная связь входа, либо сам субъект [b] (при
    связывании листа-переменной), либо его часть (рекурсия [Con]); при
    корректном субъекте и корректном входе выход корректен. Доказательство
    зеркалит рекурсию [match_term] по образцу. *)
Lemma match_term_preserves_wf : forall bindable (a b : runtime_term)
    (s out : StoreImpl.t) n level,
  M.match_term bindable a b s = Some out ->
  Terms.runtime_term_wf n level b ->
  store_wf_invariant n level s ->
  store_wf_invariant n level out.
Proof.
  induction a as [x|x|z|c|a1 IH1 a2 IH2]; intros b s out n level M Wb Ws;
    cbn [M.match_term] in M; try discriminate.
  - destruct (in_dec variable_eq_dec x bindable) as [X|X].
    + destruct (StoreImpl.lookup x s) as [c0|] eqn:E.
      * destruct (runtime_term_eq_dec c0 b) as [Ecb|Ecb]; try discriminate.
        subst c0. inversion M; subst. exact Ws.
      * inversion M; subst out; clear M.
        intros y t Ly. destruct (variable_eq_dec y x) as [->|N].
        -- rewrite StoreImpl.lookup_set_eq in Ly.
           inversion Ly; subst t. exact Wb.
        -- rewrite (StoreImpl.lookup_set_neq y x b s N) in Ly.
           exact (Ws y t Ly).
    + destruct (runtime_term_eq_dec (LVar x) b) as [E|E]; try discriminate.
      inversion M; subst. exact Ws.
  - destruct (runtime_term_eq_dec (EVar x) b) as [E|E]; try discriminate.
    inversion M; subst. exact Ws.
  - destruct z.
  - destruct (runtime_term_eq_dec (Cst c) b) as [E|E]; try discriminate.
    inversion M; subst. exact Ws.
  - destruct b as [x'|x'|z'|c'|b1 b2]; try discriminate.
    destruct (M.match_term bindable a1 b1 s) as [s'|] eqn:E1; try discriminate.
    destruct Wb as [Wb1 [Ws1 Ws2]].
    apply (IH2 b2 s').
    + exact M.
    + split.
      * intros i Hi. apply Wb1. apply in_or_app. right. exact Hi.
      * exact Ws2.
    + apply (IH1 b1 s).
      * exact E1.
      * split.
        -- intros i Hi. apply Wb1. apply in_or_app. left. exact Hi.
        -- exact Ws1.
      * exact Ws.
Qed.

(** Корректность листьев дерева целей: все его термы-атомы и обе
    стороны равенств корректны на заданных границе и уровне. *)
Definition tree_wf_leaves (n l : nat) : RP.goal_tree Empty_set -> Prop :=
  RP.goal_tree_fold
    (fun _ t => Terms.runtime_term_wf n l t)
    (fun a b => Terms.runtime_term_wf n l a /\ Terms.runtime_term_wf n l b)
    True True and and.

(** Полный формульный matcher выдаёт корректные образы для произвольного
    типа внешних имён. Внутренние связующие операторы сохраняются при
    закрытии и не могут попасть в runtime-образы. *)
Lemma prepare_match_store_wf_any : forall B level (s : state)
    (S : store_normalizes (store s)) (env : environment B)
    (q : RF.goal B) (n : nat)
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    vs a' d' sigma s',
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, s') ->
  store_below (next_id s) (store s) ->
  scoped_store (store s) ->
  RF.goal_wf (next_id s) level q ->
  PureFormulas.environment_wf (next_id s) level env ->
  store_wf_invariant (next_id s) level sigma.
Proof.
  intros B level s S env q n a d vs a' d' sigma s' Prep SB SS W Env.
  assert (Query : RF.goal_wf (next_id s) level
    (RP.norm_goal (store s) S (RP.close_goal env q))).
  { apply (proj1 RP.norm_wf Empty_set); auto.
    unfold RP.close_goal.
    eapply (proj1 FI.subst_binders_formulas_wf B q); eauto.
    intros b. apply (proj2 (FI.runtime_formula_wf _ _ (env b))).
    apply Env. }
  unfold RP.prepare in Prep.
  destruct (RP.allocate_fresh level n s) as [allocated state'] eqn:Alloc.
  destruct (RP.match_closed_goals (store s) S env allocated
    (RI.open_telescope_goal (Cst 0) (map (fun v => LVar v) allocated) n a) q)
    as [result|] eqn:Match; try discriminate.
  inversion Prep; subst.
  unfold RP.match_closed_goals in Match.
  assert (Good : FI.store_good
    (fun x => fst x < next_id s /\ snd x <= level)
    (fun x => fst x < next_id s /\ snd x <= level) sigma).
  { eapply FI.match_closed_goal_good; [exact Match| |].
    - apply (proj2 (proj1 FI.formula_good_wf _ _ _ _)). exact Query.
    - intros x t Lookup. rewrite StoreImpl.lookup_empty in Lookup.
      discriminate. }
  intros x t Lookup.
  apply (proj1 (FI.runtime_formula_wf _ _ t)).
  apply (proj1 (FI.term_good_wf _ t _ _)).
  eapply Good; exact Lookup.
Qed.

(** Частный случай корректности образов для замкнутой цели. *)
Lemma prepare_match_store_wf : forall level (s : state)
    (S : store_normalizes (store s)) (env : environment Empty_set)
    (q : RF.goal Empty_set) (n : nat)
    (a : RF.goal (RF.binders n Empty_set))
    (d : RF.clause (RF.binders n Empty_set)) vs a' d' sigma s',
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, s') ->
  store_below (next_id s) (store s) ->
  scoped_store (store s) ->
  RF.goal_wf (next_id s) level q ->
  PureFormulas.environment_wf (next_id s) level env ->
  store_wf_invariant (next_id s) level sigma.
Proof. intros; eapply prepare_match_store_wf_any; eassumption. Qed.

(** ** Корректность закрытия: сохранение корректности

    Производная программная формула корректна на тех же границе и уровне, что и
    открытое заключение: подстановка [σX] сохраняет корректность
    (образы выделенных переменных корректны по условию), нормализация
    [θ] сохраняет корректность при ограниченном охваченном хранилище,
    а закрытие [∀] не меняет условий корректности. *)
Lemma derive_wf : forall B (s_mid : state)
    (S_mid : store_normalizes (store s_mid)) (env : environment B)
    (q a' : RF.goal B) (d' : RF.clause B)
    (vs : list variable) (sigma : StoreImpl.t) (prog_support : list variable)
    bound level,
  store_below bound (store s_mid) ->
  scoped_store (store s_mid) ->
  (forall x t, StoreImpl.lookup x sigma = Some t ->
                Terms.runtime_term_wf bound level t) ->
  RF.clause_wf bound level d' ->
  RF.clause_wf bound level (derive s_mid S_mid env q a' d' vs sigma prog_support).
Proof.
  intros B s_mid S_mid env q a' d' vs sigma prog_support bound level
    SB SS HSigma W.
  unfold derive, store_lookup_instance. apply close_many_wf.
  apply (proj2 RP.norm_wf).
  - exact SB.
  - exact SS.
  - apply (proj2 RI.sigma_subst_wf).
    + intros y Wy. destruct (StoreImpl.lookup y sigma) as [t | ] eqn:E.
      * eapply HSigma. exact E.
      * simpl. split.
        -- intros i Hi. simpl in Hi. destruct Hi as [E' | []].
           rewrite <- E'. exact (proj1 Wy).
        -- exact (proj2 Wy).
    + exact W.
Qed.

(** Лемма [derive_wf] доказана при явно указанных условиях на хранилища
    и исходное заключение; она не утверждает семантическую правильность
    производной программной формулы. *)

(** ** Список переменных программы по контексту замыканий

    [free(θP)] вычисляется реально — по контексту программы: для каждого
    замыкания список переменных его программной формулы вычисляется по образу при
    [θ] в его лексическом окружении [closure_env]; список переменных контекста —
    конкатенация списков замыканий с возможными повторами. Это снимает
    параметр: вызывающий код передаёт контекст, а не произвольный список. *)

(** Список переменных образа замыкания при [θ]: программная формула замыкания
    инстанцируется его лексическим окружением и нормализуется [θ]. *)
Definition closure_free_support (s : StoreImpl.t) (S : store_normalizes s)
    (c : RF.closure) : list variable :=
  clause_free_norm s S (RF.closure_env c) (RF.closure_clause c).

(** Список переменных образа контекста программы при [θ]. *)
Definition context_free_support (s : StoreImpl.t) (S : store_normalizes s)
    (ctx : list RF.closure) : list variable :=
  flat_map (closure_free_support s S) ctx.

(** Производная программная формула по контексту программы: [free(θP)] вычисляется по
    замыканиям контекста, а не предъявляется списком. *)
Definition derive_ctx {B} (s_mid : state)
    (S_mid : store_normalizes (store s_mid)) (env : environment B)
    (q a' : RF.goal B) (d' : RF.clause B)
    (vs : list variable) (sigma : StoreImpl.t)
    (ctx : list RF.closure) : RF.clause B :=
  derive s_mid S_mid env q a' d' vs sigma
    (context_free_support (store s_mid) S_mid ctx).

(** Характеристика списка переменных замыкания: его элементы — логические
    переменные образа программной формулы замыкания при его окружении. *)
Lemma closure_free_support_spec : forall s (S : store_normalizes s)
    (c : RF.closure) x,
  In x (closure_free_support s S c) ->
  In x (clause_free_norm s S (RF.closure_env c) (RF.closure_clause c)).
Proof. intros s S c x H. exact H. Qed.

(** Характеристика списка переменных контекста: каждый его элемент принадлежит
    списку переменных образа одного из замыканий контекста. *)
Lemma context_free_support_spec : forall s (S : store_normalizes s)
    (ctx : list RF.closure) x,
  In x (context_free_support s S ctx) ->
  exists c, In c ctx /\
    In x (closure_free_support s S c).
Proof.
  intros s S ctx x H. unfold context_free_support in H.
  apply in_flat_map in H. exact H.
Qed.

(** Эти характеристики выражают принадлежность спискам переменных и не
    устанавливают семантической корректности обобщения. *)
