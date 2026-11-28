Require TermBinders Rule.RuleClosing Rule.RuleClosingOpening.
From Stdlib Require Import List Arith Lia Setoid.
Import ListNotations.
Require Import Terms Store Substitution.Substitution Substitution.SubstitutionNormal
  Matching.Matching Matching.MatchingSoundness
  Rule.RuleFormulas Rule.RuleInstantiation Rule.Preparation.RulePreparation
  Rule.MatchingSyntax.RuleMatchingSyntaxFullInvariant.
Require Rule.MatchingSyntax.RuleMatchingSyntaxFormulas.
Require Pure.PureFormulas.

Module RF := RuleFormulas.
Module RI := RuleInstantiation.
Module M := Matching.
Module MS := MatchingSoundness.
Module RP := RulePreparation.
Module FI := RuleMatchingSyntaxFullInvariant.

(** * Подготовка производной программной формулы после промежуточного ответа

    Этот слой реализует проектный вариант фаз 3–5 операционной интерпретации
    конструкции rule по первичному описанию: Dietzen и Pfenning, «A Declarative
    Alternative to assert in Logic Programming» (ILPS 1991), §3.1
    ([sources/ilps91.pdf]). После того как фаза сопоставления
    ([RulePreparation.prepare]) нашла [σX] и поиск решил запрос [G] с ответом
    [θ] (промежуточное состояние [s_mid] с хранилищем [θ]), статья задаёт:

    - [Y = free(θG) − free(θP)] — свободные переменные образа цели без
      свободных переменных образа программы (шаг 3 статьи);
    - [X′ = X − dom σX] — несвязанные сопоставлением выделенные переменные
      (шаг 4 статьи);
    - производная программная формула [θσX DX] с закрытием [∀X′∀Y] —
      добавляется к программе на время продолжения [K] (шаг 5 статьи).

    В реализации список закрытия равен [nodup (general ++ remain)],
    где [general] — проектный вариант [Y], а [remain] соответствует [X′].
    Голова полученного списка даёт внешний квантор. Если списки не
    пересекаются, это порядок [∀general.∀remain], то есть [∀Y∀X′]
    для соответствующих множеств имён. При пересечении [nodup] оставляет
    каждое имя лишь один раз; точный порядок задаётся полученным списком,
    а не двумя независимо закрываемыми блоками.

    Исключение захваченных переменных. Проектное исполняемое описание
    ([python/README.md], «Локальное forward-правило rule») уточняет шаг 3
    консервативным вычитанием свободных переменных образа локальной
    forward-формулы [L = ∀X. GX ⇒ DX] с сохранением связанных [X]:
    [general = free(θG) − free(θP) − free(θL)]. Это уточнение проекта,
    а не статьи (в §3.1 вычитается только [free(θP)]): оно даёт менее
    общие следствия для произвольного [rule], но не требует доказывать
    саму [L] и не меняет HM-пример. Здесь оно воспроизведено и в
    документации прямо обозначено как проектное.

    Что считается переменной после раскрытия binders — по первичному
    описанию и Python-ориентиру ([python/fohh/engine.py], [_execute_rule]):
    формулы над first-order термами текущего состояния (логические
    переменные, eigen-переменные, константы, пары); списки свободных имён
    вычисляются по образам при [θ], а выделенные [X] сохраняются связанными
    при вычислении [free(θL)]. Составление подстановок: [σX] (хранилище
    сопоставления) применяется к заключению первым, затем нормализация
    текущим хранилищем [θ]. Одно лишь непересечение областей не гарантирует
    совпадения этого порядка с одновременной подстановкой. Закрытие [∀]
    выполняется типизированными
    связанными именами ([RF.DForall]) и заведомо без захвата: слой
    связывает новое имя [None], а прежние имена сдвигаются под [Some]. *)

(** Имена прежнего интерфейса; новые константы здесь не вводятся. *)
Notation binders_map :=
  RuleClosing.binders_map (only parsing).
Notation fresh_nameD :=
  RuleClosing.fresh_nameD (only parsing).
Notation markerN :=
  RuleClosing.markerN (only parsing).
Notation swapRep :=
  RuleClosing.swapRep (only parsing).
Notation shLift :=
  RuleClosing.shLift (only parsing).
Notation shTele :=
  RuleClosing.shTele (only parsing).
Notation mstream :=
  RuleClosing.mstream (only parsing).
Notation ms_lift :=
  RuleClosing.ms_lift (only parsing).
Notation iterSome :=
  RuleClosing.iterSome (only parsing).
Notation iterTele :=
  RuleClosing.iterTele (only parsing).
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
Notation ms_root :=
  RuleClosing.ms_root (only parsing).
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

(** Имена прежнего интерфейса; новые константы здесь не вводятся. *)
Notation shLift_pmap :=
  RuleClosingOpening.shLift_pmap (only parsing).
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

(** Имена прежнего интерфейса; новые константы здесь не вводятся. *)
Notation lift_name_map :=
  TermBinders.lift_name_map (only parsing).
Notation solution_term_wf :=
  TermBinders.solution_term_wf (only parsing).
Notation rename_open_term_agree :=
  TermBinders.rename_open_term_agree (only parsing).
Notation rename_open_term_lift :=
  TermBinders.rename_open_term_lift (only parsing).
Notation rename_open_term_comp :=
  TermBinders.rename_open_term_comp (only parsing).
Notation rename_open_term_default_irrel :=
  TermBinders.rename_open_term_default_irrel (only parsing).

(** Имена прежнего интерфейса; новые константы здесь не вводятся. *)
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

    После раскрытия binders формулы над first-order термами состояния;
    списки свободных логических переменных вычисляются по образам при [θ] ([free(θG)],
    [free(θL)] шагов 3 и 3-проект). Обход складывает два прохода
    ориентира ([_map_formula(·, s)] и [_free(·, θ)] в
    [python/fohh/formula.py]): лист [LVar x] даёт список переменных нормальной
    формы [θ(x)], лист [BVar b] — список переменных образа лексического
    значения [env b], также нормализованного по [θ];
    под встречными кванторами окружение продолжается безвредной
    константой (связанные имена свободных переменных не дают), а имена
    телескопов вложенных [GRule] связаны этими телескопами и дают пустой
    вклад. Вложенные программные формулы и вложенные [GRule]
    учитываются целиком, как в [_free]. Списки могут содержать повторы
    и соединяются конкатенацией; проверка принадлежности не
    зависит от кратности. *)
(** Термовый лист: связанное имя даёт список переменных образа значения,
    логическая переменная — список переменных своей нормальной формы по [θ]. Обход
    самостоятелен (термы не содержат формул). *)
Fixpoint term_free_norm (s : StoreImpl.t) (S : store_normalizes s)
    {B} (env : environment B) (t : term B) {struct t} : list variable :=
  match t with
  | LVar x => term_logical_support (normal_form s S (LVar x))
  | EVar _ => []
  | BVar b => term_logical_support (normal_form s S (env b))
  | Cst _ => []
  | Con a b => term_free_norm s S env a ++ term_free_norm s S env b
  end.

(** Список переменных образа цели после нормализации учитывает окружение и все подформулы,
    скрывая связанные имена под кванторами и телескопами. *)
Fixpoint goal_free_norm (s : StoreImpl.t) (S : store_normalizes s)
    {B} (env : environment B) (g : RF.goal B) {struct g} : list variable :=
  (match g in RF.goal B0
   return environment B0 -> list variable with
  | RF.GAtom _ t => fun e => term_free_norm s S e t
  | RF.GEq a b => fun e =>
      term_free_norm s S e a ++ term_free_norm s S e b
  | RF.GTrue | RF.GFalse => fun _ => []
  | RF.GAnd a b | RF.GOr a b => fun e =>
      goal_free_norm s S e a ++ goal_free_norm s S e b
  | RF.GExists a | RF.GForall a => fun e =>
      goal_free_norm s S
        (fun x => match x with None => Cst 0 | Some b => e b end) a
  | RF.GImplies d a => fun e =>
      clause_free_norm s S e d ++ goal_free_norm s S e a
  | RF.GRule q n a d k => fun e =>
      goal_free_norm s S e q ++
      goal_free_norm s S (env_binders n e) a ++
      clause_free_norm s S (env_binders n e) d ++
      goal_free_norm s S e k
  end) env
(** Программные формулы обходятся взаимно с целями. *)
with clause_free_norm (s : StoreImpl.t) (S : store_normalizes s)
    {B} (env : environment B) (d : RF.clause B) {struct d} : list variable :=
  (match d in RF.clause B0
   return environment B0 -> list variable with
  | RF.DAtom _ t => fun e => term_free_norm s S e t
  | RF.DImplies g _ t => fun e =>
      goal_free_norm s S e g ++ term_free_norm s S e t
  | RF.DForall d => fun e =>
      clause_free_norm s S
        (fun x => match x with None => Cst 0 | Some b => e b end) d
  | RF.DAnd d e => fun e0 =>
      clause_free_norm s S e0 d ++ clause_free_norm s S e0 e
  end) env.

(** Вычитание списков по разрешимому равенству: результат — элементы
    первого списка, не входящие во второй; их порядок и повторы сохраняются. *)
Definition list_minus (xs ys : list variable) : list variable :=
  filter (fun x => if in_dec variable_eq_dec x ys then false else true) xs.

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
  intros s S B t; induction t as [x|x|b|c|a IHa b0 IHb]; simpl;
    try reflexivity.
  - now rewrite IHa, IHb.
Qed.

(** Нормализация целей и программных формул [θ] есть подстановка образов
    канонической нормальной подстановки [θ̂]. Следствие совпадения
    определений на листьях. *)
Lemma bridge_norm_sigma_subst :
  (forall B (g : RF.goal B), forall s S,
    RP.norm_goal s S g =
    sigma_subst_goal (normal_substitution s S) g) /\
  (forall B (d : RF.clause B), forall s S,
    RP.norm_clause s S d =
    sigma_subst_clause (normal_substitution s S) d).
Proof.
  apply RF.formula_mutual_ind; intros; simpl.
  - now rewrite bridge_norm_term_solution.
  - now rewrite !bridge_norm_term_solution.
  - reflexivity.
  - reflexivity.
  - now rewrite H, H0.
  - now rewrite H, H0.
  - now rewrite H.
  - now rewrite H.
  - now rewrite H, H0.
  - now rewrite H, H0, H1, H2.
  - now rewrite bridge_norm_term_solution.
  - now rewrite H, bridge_norm_term_solution.
  - now rewrite H.
  - now rewrite H, H0.
Qed.

(** ** Производная программная формула

    [derive] по промежуточному состоянию [s_mid] (хранилище [θ]) и
    результатам фазы сопоставления [vs], [sigma] (и исходным открытым
    заключению [d']) вычисляет закрытие нормализованной производной:

    - [free(θG)] — список переменных нормализованного инстанцированного запроса;
    - [captured] — список переменных нормализованных образов открытых посылки и
      заключения без выделенных [vs] (проектное уточнение шага 3);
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

    Функция тотальна: все шаги вычислимы, нормализация — по предъявленному
    [store_normalizes]. *)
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

(** Характеристика вычитания списков: элемент результата лежит в первом
    списке и не лежит во втором. Раскрываем [filter] и разбор [in_dec]. *)
Lemma list_minus_spec : forall x xs ys,
  In x (list_minus xs ys) <-> In x xs /\ ~ In x ys.
Proof.
  intros x xs ys. unfold list_minus.
  rewrite filter_In. destruct (in_dec variable_eq_dec x ys) as [X|X];
    intuition congruence.
Qed.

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

(** ** Достаточные свойства сопоставления для wf производной программной формулы

    Обязательство [RuleSearchInvariants.derive_clause_wf_obligation]
    квантифицирует произвольное [rr_match_store]: без гипотезы на
    образы [σ] оно ложно. Контрпример (проверен вычислением):
    граница [1], пустое нормализуемое охваченное хранилище,
    заключение [DAtom 0 (LVar (0,0))] (корректно на границе 1),
    [σ] ставит [(0,0) ↦ LVar (100,0)], [vs = []] — [derive_ctx]
    вычисляется в [DAtom 0 (LVar (100,0))], и [clause_wf 1 0] ложно.
    Достаточная для [derive_wf] гарантия — wf-инвариант
    хранилища образов ниже. Свежесть [vs] для [clause_wf] не требуется:
    закрываемые переменные связываются маркером и не проходят проверку
    идентификаторов. *)

(** Wf-инвариант хранилища: каждая видимая связь корректна на
    заданных границе и уровне. Ровно это условие образов [σ]
    отсутствует в формулировке обязательства. *)
Definition store_wf_invariant (bound level : nat) (s : StoreImpl.t) : Prop :=
  forall x t, StoreImpl.lookup x s = Some t ->
              PureFormulas.runtime_wf bound level t.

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
  PureFormulas.runtime_wf n level b ->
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
Fixpoint tree_wf_leaves (n l : nat) (y : RP.goal_tree Empty_set) : Prop :=
  match y with
  | RP.GTAtom _ t => PureFormulas.runtime_wf n l t
  | RP.GTEq a b => PureFormulas.runtime_wf n l a /\
                     PureFormulas.runtime_wf n l b
  | RP.GTTrue => True
  | RP.GTFalse => True
  | RP.GTAnd y1 y2 => tree_wf_leaves n l y1 /\ tree_wf_leaves n l y2
  | RP.GTOr y1 y2 => tree_wf_leaves n l y1 /\ tree_wf_leaves n l y2
  end.

(** Деревное сопоставление сохраняет wf-инвариант: на атомах и
    равенствах — по лемме для термов, на ветвях — по гипотезе индукции
    с корректными листьями противного дерева. *)
Lemma match_tree_preserves_wf : forall bindable (x y : RP.goal_tree Empty_set)
    (s out : StoreImpl.t) n level,
  RP.match_tree bindable x y s = Some out ->
  tree_wf_leaves n level y ->
  store_wf_invariant n level s ->
  store_wf_invariant n level out.
Proof.
  induction x as [p t|a1 a2| | |x1 IH1 x2 IH2|x1 IH1 x2 IH2];
    intros y s out n level M Wy Ws; cbn [RP.match_tree] in M;
    destruct y; cbn [RP.match_tree] in M; try discriminate;
    try (destruct (Nat.eq_dec p _); try discriminate; cbn in M;
         apply (match_term_preserves_wf _ _ _ _ _ _ _ M); [exact Wy | exact Ws]);
    try (inversion M; subst; exact Ws);
    try destruct (M.match_term _ _ _ _) as [s'|] eqn:E1 in M;
    try destruct (RP.match_tree _ _ _ _) as [s'|] eqn:E1 in M;
    try discriminate;
    try (destruct Wy as [Wb1 Wb2];
         apply (match_term_preserves_wf _ _ _ _ _ _ _ M);
         [exact Wb2 |
          apply (match_term_preserves_wf _ _ _ _ _ _ _ E1);
          [exact Wb1 | exact Ws]]);
    try (destruct Wy as [Wy1 Wy2];
         apply (IH2 y2 s' out n level M Wy2);
         apply (IH1 y1 s s' n level E1 Wy1); exact Ws).
Qed.

(** Подстановка образов сопоставления сохраняет корректность формул. *)
Theorem sigma_subst_wf :
  (forall B (g : RF.goal B), forall n l (sig : variable -> runtime_term),
    (forall y, PureFormulas.formula_term_wf n l (@LVar Empty_set y) ->
               PureFormulas.runtime_wf n l (sig y)) ->
    RF.goal_wf n l g -> RF.goal_wf n l (sigma_subst_goal sig g)) /\
  (forall B (d : RF.clause B), forall n l (sig : variable -> runtime_term),
    (forall y, PureFormulas.formula_term_wf n l (@LVar Empty_set y) ->
               PureFormulas.runtime_wf n l (sig y)) ->
    RF.clause_wf n l d -> RF.clause_wf n l (sigma_subst_clause sig d)).
Proof.
  apply RF.formula_mutual_ind.
  - intros B p u n l sig Hs W. simpl. apply solution_term_wf; auto.
  - intros B a b n l sig Hs [Wa Wb]. simpl. split;
      apply solution_term_wf; auto.
  - intros B n l sig Hs _. exact I.
  - intros B n l sig Hs _. exact I.
  - intros B a Ha b Hb n l sig Hs [Wa Wb]. simpl. split; auto.
  - intros B a Ha b Hb n l sig Hs [Wa Wb]. simpl. split; auto.
  - intros B a Ha n l sig Hs W. simpl. auto.
  - intros B a Ha n l sig Hs W. simpl. auto.
  - intros B d Hd a Ha n l sig Hs [Wd Wa]. simpl. split; auto.
  - intros B q Hq n a Ha d Hd k0 Hk0 n0 l sig Hs [Wq [Wa [Wd Wk0]]].
    simpl. repeat split; auto.
  - intros B p u n l sig Hs W. simpl. apply solution_term_wf; auto.
  - intros B g Hg p u n l sig Hs [Wg Wu]. simpl. split.
    + auto.
    + apply solution_term_wf; auto.
  - intros B d Hd n l sig Hs W. simpl. auto.
  - intros B d Hd e He n l sig Hs [Wd We]. simpl. split; auto.
Qed.

(** Нормализация термов [θ] сохраняет корректность: образ логической
    переменной ограничен и охвачен по доказанным свойствам нормальной
    формы ([normal_ids_below], [normal_preserves_scope]). *)
Lemma norm_term_wf : forall s S n l B (t : term B),
  store_below n s -> scoped_store s ->
  PureFormulas.formula_term_wf n l t ->
  PureFormulas.formula_term_wf n l (RP.norm_term s S t).
Proof.
  intros s S n l B t;
    induction t as [x|x|b|c|a IHa b IHb]; intros SB SS W;
    simpl in W |- *.
  - apply PureFormulas.lift_runtime_wf. split.
    + apply (normal_ids_below _ _ _ _ (normal_form_correct s S (LVar x)));
        auto.
      intros i Hi. simpl in Hi. destruct Hi as [E | []].
      rewrite <- E. exact (proj1 W).
    + apply (normal_preserves_scope _ _ _ (normal_form_correct s S (LVar x)));
        auto.
      exact (proj2 W).
  - exact W.
  - exact W.
  - exact W.
  - destruct W as [Wa Wb]. split; [apply IHa | apply IHb]; auto.
Qed.

(** Нормализация [θ] сохраняет корректность целей и программных формул:
    под кванторами — по гипотезе индукции, под телескопами [GRule] —
    теми же аргументами для типа [binders n B]. *)
Theorem norm_wf :
  (forall B (g : RF.goal B), forall s S n l,
    store_below n s -> scoped_store s ->
    RF.goal_wf n l g -> RF.goal_wf n l (RP.norm_goal s S g)) /\
  (forall B (d : RF.clause B), forall s S n l,
    store_below n s -> scoped_store s ->
    RF.clause_wf n l d -> RF.clause_wf n l (RP.norm_clause s S d)).
Proof.
  apply RF.formula_mutual_ind.
  - intros B p u s S n l SB SS W. simpl. apply norm_term_wf; auto.
  - intros B a b s S n l SB SS [Wa Wb]. simpl. split; apply norm_term_wf; auto.
  - intros B s S n l SB SS _. exact I.
  - intros B s S n l SB SS _. exact I.
  - intros B a Ha b Hb s S n l SB SS [Wa Wb]. simpl. split; auto.
  - intros B a Ha b Hb s S n l SB SS [Wa Wb]. simpl. split; auto.
  - intros B a Ha s S n l SB SS W. simpl. auto.
  - intros B a Ha s S n l SB SS W. simpl. auto.
  - intros B d Hd a Ha s S n l SB SS [Wd Wa]. simpl. split; auto.
  - intros B q Hq n a Ha d Hd k0 Hk0 s S n0 l SB SS [Wq [Wa [Wd Wk0]]].
    simpl. repeat split; auto.
  - intros B p u s S n l SB SS W. simpl. apply norm_term_wf; auto.
  - intros B g Hg p u s S n l SB SS [Wg Wu]. simpl. split.
    + auto.
    + apply norm_term_wf; auto.
  - intros B d Hd s S n l SB SS W. simpl. auto.
  - intros B d Hd e He s S n l SB SS [Wd We]. simpl. split; auto.
Qed.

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
  { apply (proj1 norm_wf Empty_set); auto.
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
               PureFormulas.runtime_wf bound level t) ->
  RF.clause_wf bound level d' ->
  RF.clause_wf bound level (derive s_mid S_mid env q a' d' vs sigma prog_support).
Proof.
  intros B s_mid S_mid env q a' d' vs sigma prog_support bound level
    SB SS HSigma W.
  unfold derive, store_lookup_instance. apply close_many_wf.
  apply (proj2 norm_wf).
  - exact SB.
  - exact SS.
  - apply (proj2 sigma_subst_wf).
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
