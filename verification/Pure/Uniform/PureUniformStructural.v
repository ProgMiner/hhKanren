From Stdlib Require Import List Arith Lia.
From Stdlib Require Import Sorting.Permutation.
Import ListNotations.
Require Export Pure.Uniform.PureUniformObservations.
Require Export Pure.Uniform.PureUniformTransport.

(** * Структурные свойства чистых равномерных выводов

    В этом файле изучаются метасвойства уже построенных конечных выводов
    [uniform] и [uniform_back] из [Pure.Uniform.PureUniform] — без обращения к
    модели Крипке, семантической полноте или алгоритму поиска. Нас интересует
    только синтаксис правил: форма секвенции, список замыканий, окружение
    связанных имён, граница идентификаторов [n] и уровень [l].

    Такие свойства нужны, чтобы производная программная формула (результат
    отдельной процедуры вывода, изучаемой в других файлах) могла быть
    добавлена в контекст уже существующего вывода. Здесь закладывается ровно
    та часть, которая не зависит от устройства этой процедуры:

    - замена окружения поточечно равным (раздел «Окружения»);
    - ослабление контекста добавлением корректных замыканий, включая
      перестановку (раздел «Ослабление контекста»);
    - гипотетическая цель как локальный контекст: [GImplies] эквивалентна
      выводу в расширенном контексте (раздел «Локальный контекст»);
    - свежесть eigen-переменной правила всеобщности (раздел «Свежесть
      eigen-переменной»).

    Конкретные контрпримеры к ослаблению без проверки корректности, удалению
    программной формулы без условия избыточности и одновременному понижению
    границы и уровня находятся в tests/PureUniformStructuralExamples.v.
    Здесь доказываются структурные свойства при указанных условиях;
    последующие главы развивают условное сечение контекста.

    Два предупреждения, существенные для чтения дальнейших файлов.

    Во-первых, сам вывод [uniform] не влечёт корректности своей цели:
    невыбранная ветвь дизъюнкции может содержать недопустимую
    eigen-переменную (см. [uniform_not_implies_goal_wf] в
    [Pure.Uniform.PureUniformRenaming]). Поэтому «ослабление наугад» ложно,
    и ниже ослаблять разрешено только корректными замыканиями.

    Во-вторых, правило [U_forall] — единственное, которое проверяет
    корректность контекста, окружения и цели. Именно эти проверки и создают
    необходимое условие ослабления; они же объясняют, почему добавленная
    программная формула обязана быть корректной.

    Терминология: «корректность» — это [closure_wf]/[context_wf] из
    [Pure.PureFormulas]; «уровень» — [l], «граница» — [n]. *)

(** ** Окружения: поточечная замена

    Для замены окружения нет нужды доказывать равенство функций: равенства
    хранятся как равенства раскрытых термов. Достаточно поточечного
    равенства, и это уже
    доказано в [Pure.Uniform.PureUniformTransport] как
    [lifting_uniform_pointwise_mutual] при тождественном отношении контекстов.
    Здесь это оформлено отдельными леммами, чтобы дальнейшие доказательства
    не разбирали внутреннее устройство отношения [lifting_context_rel]. *)

(** Рефлексивность поточечного отношения замыканий: каждое замыкание
    сопоставляется само себе, а окружения совпадают поточечно. *)
Lemma lifting_context_rel_refl : forall d : context,
    lifting_context_rel d d.
Proof.
  intros d. split.
  - intros [B q e] I.
    exists {| closure_binders := B; closure_clause := q; closure_env := e |}.
    split; [exact I|]. constructor. intros x; reflexivity.
  - intros [B q e] I.
    exists {| closure_binders := B; closure_clause := q; closure_env := e |}.
    split; [exact I|]. constructor. intros x; reflexivity.
Qed.

(** Замена окружения на поточечно равное сохраняет прямой вывод; контекст,
    границы и цель не меняются. *)
Lemma uniform_env_pointwise : forall n l d B (e e' : environment B) g,
    uniform n l d B e g ->
    (forall x, e x = e' x) -> uniform n l d B e' g.
Proof.
  intros n l d B e e' g U E.
  eapply (proj1 lifting_uniform_pointwise_mutual);
    [exact U | apply lifting_context_rel_refl | exact E].
Qed.

(** То же для обратного вывода: замена окружения не влияет на обратную
    цепочку, поскольку её собственные параметры типа и окружения хранятся
    в самой секвенции. *)
Lemma uniform_back_env_pointwise : forall n l d B (e e' : environment B)
    c p t,
    uniform_back n l d B e c p t ->
    (forall x, e x = e' x) -> uniform_back n l d B e' c p t.
Proof.
  intros n l d B e e' c p t U E.
  eapply (proj2 lifting_uniform_pointwise_mutual);
    [exact U | apply lifting_context_rel_refl | exact E].
Qed.

(** Инстанцирование runtime-терма не зависит от окружения: связанных имён в
    нём нет, поэтому раскрытие ничего не меняет. *)
Lemma instantiate_runtime : forall (env : environment Empty_set)
    (t : runtime_term),
    instantiate env t = t.
Proof.
  intros env t. induction t as [x|x|x|c|a IHa b IHb]; simpl;
    try reflexivity.
  - destruct x.
  - now rewrite IHa, IHb.
Qed.

(** Вложение runtime-терма в формулу с произвольным типом имён не меняет
    самих термов: при [B = Empty_set] операция [lift_runtime] — тождество. *)
Lemma lift_runtime_runtime : forall (t : runtime_term),
    @lift_runtime Empty_set t = t.
Proof.
  intros t. induction t as [x|x|x|c|a IHa b IHb]; simpl;
    try reflexivity.
  - destruct x.
  - now rewrite IHa, IHb.
Qed.

(** Вложение корректного runtime-терма даёт корректный терм формулы.
    Ограничения на идентификаторы и уровни переносятся по структуре терма. *)
Lemma lift_runtime_formula_wf : forall n l B (t : runtime_term),
    ids_below n t -> scoped_term l t ->
    formula_term_wf n l (@lift_runtime B t).
Proof.
  intros n l B t. induction t as [x|x|x|c|a IHa b IHb];
    intros I S; simpl in *.
  - split; [apply I; simpl; auto|exact S].
  - split; [apply I; simpl; auto|exact S].
  - destruct x.
  - trivial.
  - apply ids_below_pair in I as [IA IB]. destruct S as [SA SB].
    split; [apply IHa|apply IHb]; auto.
Qed.

(** Раскрытие корректного терма в корректном окружении не превосходит
    уровень [l]: в раскрытии именно корректного терма в корректном
    окружении нет переменных выше этого уровня. *)
Lemma instantiate_scoped_below : forall B (t : term B) (e : environment B)
    n l u,
    formula_term_wf n l t -> environment_wf n l e ->
    instantiate e t = u -> scoped_term l u.
Proof.
  intros B t. induction t as [x|x|x|c|a IHa b IHb];
    intros e n l u W E I; simpl in *.
  - inversion I; subst. destruct W as [_ L]. exact L.
  - inversion I; subst. destruct W as [_ L]. exact L.
  - subst u. apply (proj2 (E x)).
  - inversion I; subst. exact I.
  - destruct W as [WA WB]. subst u. split.
    + exact (IHa e n l (instantiate e a) WA E eq_refl).
    + exact (IHb e n l (instantiate e b) WB E eq_refl).
Qed.

(** ** Свежесть eigen-переменной правила всеобщности

    Правило [U_forall] вводит параметр [EVar (n, S l)], уровень которого на
    единицу больше уровня объемлющей секвенции. Проверим, что такой параметр
    действительно отсутствует во всей объемлющей секвенции: в корректных
    цели, программе и окружении уровни всех переменных не превосходят [l].
    Это и есть синтаксическое содержание eigen-условия.

    Вхождение задаётся отдельно для термов, целей и программных формул:
    учитываются только [EVar], поскольку логические переменные и связанные
    переменные с eigen-переменными не отождествляются. *)

(** Вхождение eigen-переменной [EVar x] в терм; логические и связанные
    переменные при этом не считаются её вхождениями. *)
Fixpoint eigen_occurs_term {B} (x : variable) (t : term B) : Prop :=
  match t with
  | LVar _ => False
  | EVar y => y = x
  | BVar _ => False
  | Cst _ => False
  | Con a b => eigen_occurs_term x a \/ eigen_occurs_term x b
  end.

(** Вхождение в цель рекурсивно учитывает все её подформулы, в том числе
    тело гипотетической цели и программную формулу в ней. *)
Fixpoint goal_eigen_occurs {B} (x : variable) (g : goal B) : Prop :=
  match g with
  | GAtom _ t => eigen_occurs_term x t
  | GEq a b => eigen_occurs_term x a \/ eigen_occurs_term x b
  | GTrue | GFalse => False
  | GAnd a b | GOr a b => goal_eigen_occurs x a \/ goal_eigen_occurs x b
  | GExists a | GForall a => goal_eigen_occurs x a
  | GImplies d a => clause_eigen_occurs x d \/ goal_eigen_occurs x a
  end
(** Вхождение в программную формулу: головы, тела, кванторы и конъюнкции. *)
with clause_eigen_occurs {B} (x : variable) (c : clause B) : Prop :=
  match c with
  | DAtom _ t => eigen_occurs_term x t
  | DImplies g _ t => goal_eigen_occurs x g \/ eigen_occurs_term x t
  | DForall a => clause_eigen_occurs x a
  | DAnd a b => clause_eigen_occurs x a \/ clause_eigen_occurs x b
  end.

(** Вхождение переменной в корректный терм формулы ограничено уровнем:
    собственный уровень переменной не больше [l]. *)
Lemma eigen_occurs_term_wf : forall B (t : term B) n l x,
    formula_term_wf n l t -> eigen_occurs_term x t -> snd x <= l.
Proof.
  intros B t. induction t as [x|[i j]|x|c|a IHa b IHb];
    intros n l y W O; simpl in *.
  - destruct O.
  - simpl in O. rewrite <- O. exact (proj2 W).
  - destruct O.
  - destruct O.
  - destruct W as [WA WB]. destruct O as [OA|OB].
    + exact (IHa n l y WA OA).
    + exact (IHb n l y WB OB).
Qed.

(** Вхождение в корректный runtime-терм также ограничено уровнем. *)
Lemma eigen_occurs_runtime_scoped : forall (t : runtime_term) l x,
    scoped_term l t -> eigen_occurs_term x t -> snd x <= l.
Proof.
  intros t. induction t as [y|y|y|c|a IHa b IHb];
    intros l x S O; simpl in *.
  - destruct O.
  - simpl in O. rewrite <- O. exact S.
  - destruct y.
  - destruct O.
  - destruct S as [SA SB]. destruct O as [OA|OB].
    + exact (IHa l x SA OA).
    + exact (IHb l x SB OB).
Qed.

(** Вхождение в цель или программу, корректную на уровне [l], также
    ограничено уровнем [l]. *)
Lemma eigen_occurs_formulas_wf :
  (forall B (g : goal B) n l x,
    goal_wf n l g -> goal_eigen_occurs x g -> snd x <= l) /\
  (forall B (c : clause B) n l x,
    clause_wf n l c -> clause_eigen_occurs x c -> snd x <= l).
Proof.
  apply formula_mutual_ind; simpl; intros;
    intuition eauto using eigen_occurs_term_wf.
Qed.

(** Следствие: параметр [EVar (n, S l)] не входит в корректную цель уровня
    [l] — его уровень [S l] строго больше [l]. *)
Lemma eigen_absent_goal : forall n l B (g : goal B),
    goal_wf n l g -> ~ goal_eigen_occurs (n, S l) g.
Proof.
  intros n l B g W O.
  pose proof (proj1 eigen_occurs_formulas_wf B g n l (n, S l) W O) as L.
  simpl in L. lia.
Qed.

(** То же для программной формулы. *)
Lemma eigen_absent_clause : forall n l B (c : clause B),
    clause_wf n l c -> ~ clause_eigen_occurs (n, S l) c.
Proof.
  intros n l B c W O.
  pose proof (proj2 eigen_occurs_formulas_wf B c n l (n, S l) W O) as L.
  simpl in L. lia.
Qed.

(** То же для каждого значения корректного окружения. *)
Lemma eigen_absent_environment : forall n l B (e : environment B),
    environment_wf n l e -> forall x,
    ~ eigen_occurs_term (n, S l) (e x).
Proof.
  intros n l B e W x O.
  pose proof (proj2 (W x)) as SC.
  pose proof (eigen_occurs_runtime_scoped (e x) l (n, S l) SC O) as L.
  simpl in L. lia.
Qed.

(** То же для программной формулы любого замыкания корректного контекста. *)
Lemma eigen_absent_context : forall n l d c,
    context_wf n l d -> In c d ->
    ~ clause_eigen_occurs (n, S l) (closure_clause c).
Proof.
  intros n l d c W I.
  apply Forall_forall with (x := c) in W; [|exact I].
  destruct W as [_ C].
  exact (eigen_absent_clause n l (closure_binders c) (closure_clause c) C).
Qed.

(** ** Ослабление контекста

    Контекст — список замыканий; правило [U_atom] обращается к его элементам
    только через принадлежность [In], а правило [U_implies] добавляет
    замыкание в голову. Поэтому ослабление — это отношение между списками,
    а не конкретная операция вставки.

    Наивная формулировка «любой вывод сохраняется в любом большем контексте»
    ложна: правило [U_forall] проверяет [context_wf], и добавление
    некорректного замыкания может нарушить вывод. Конкретный контрпример
    находится в tests/PureUniformStructuralExamples.v. Ниже доказывается
    ослабление, при котором каждое новое замыкание корректно.
    При этом корректность исходного контекста не предполагается: она
    появляется только там, где её требует сам вывод, то есть в листьях
    [U_forall].

    Отношение [context_weaken] фиксирует именно это: все старые замыкания
    сохраняются, а любое новое либо уже было в старом контексте, либо
    корректно. Повторы и порядок не исключаются, поэтому перестановка
    оказывается частным случаем ослабления. *)

(** Каждое старое замыкание остаётся в новом списке; всякое замыкание
    нового списка либо уже было старым, либо корректно при [n] и [l].
    Отношение не ограничивает порядок и кратность вхождений. *)
Definition context_weaken (n l : nat) (d d' : context) : Prop :=
  (forall c, In c d -> In c d') /\
  (forall c, In c d' -> In c d \/ closure_wf n l c).

(** Отношение рефлексивно. *)
Lemma context_weaken_refl : forall n l d,
    context_weaken n l d d.
Proof.
  intros n l d. split; intros c I; auto.
Qed.

(** Корректность переносится на ослабленный контекст: каждый его элемент
    либо был в исходном (и потому корректен), либо корректен сам по себе. *)
Lemma context_weaken_wf : forall n l d d',
    context_weaken n l d d' -> context_wf n l d -> context_wf n l d'.
Proof.
  intros n l d d' [F B] W.
  apply Forall_forall. intros c I.
  destruct (B c I) as [J|J].
  - apply Forall_forall with (x := c) in W; auto.
  - exact J.
Qed.

(** Отношение транзитивно, поэтому ослабление можно накапливать. *)
Lemma context_weaken_trans : forall n l d1 d2 d3,
    context_weaken n l d1 d2 -> context_weaken n l d2 d3 ->
    context_weaken n l d1 d3.
Proof.
  intros n l d1 d2 d3 [F1 B1] [F2 B2]. split.
  - intros c I. apply F2, F1, I.
  - intros c I. destruct (B2 c I) as [J|J].
    + destruct (B1 c J) as [K|K]; [left; exact K|right; exact K].
    + right; exact J.
Qed.

(** Добавление одного и того же замыкания в голову обоих контекстов
    сохраняет отношение. Корректность добавленного замыкания не нужна:
    оно либо старое, либо новое, и в обоих случаях рассуждение одинаково. *)
Lemma context_weaken_cons : forall n l d d' c,
    context_weaken n l d d' -> context_weaken n l (c :: d) (c :: d').
Proof.
  intros n l d d' c [F B]. split.
  - intros c0 I. destruct I as [<-|I].
    + left; reflexivity.
    + right; apply F, I.
  - intros c0 I. destruct I as [<-|I].
    + left; left; reflexivity.
    + destruct (B c0 I) as [J|J].
      * left; right; exact J.
      * right; exact J.
Qed.

(** Замыкание, корректное в текущих границах, можно добавить в голову. *)
Lemma context_weaken_head : forall n l d c,
    closure_wf n l c -> context_weaken n l d (c :: d).
Proof.
  intros n l d c W. split.
  - intros c0 I. right; exact I.
  - intros c0 I. destruct I as [<-|I].
    + right; exact W.
    + left; exact I.
Qed.

(** Добавление корректного хвоста: именно эта форма удобна для наращивания
    программы, когда новые программные формулы доказаны отдельно. *)
Lemma context_weaken_app : forall n l d extra,
    context_wf n l extra -> context_weaken n l d (d ++ extra).
Proof.
  intros n l d extra W. split.
  - intros c I. apply in_or_app; left; exact I.
  - intros c I. apply in_app_or in I. destruct I as [I|I].
    + left; exact I.
    + right. apply Forall_forall with (x := c) in W; auto.
Qed.

(** Увеличение границ сохраняет корректность замыкания: значения окружения
    и программная формула проверяются монотонно. *)
Lemma closure_wf_mono : forall c n m k l,
    n <= m -> k <= l -> closure_wf n k c -> closure_wf m l c.
Proof.
  intros [B q e] n m k l N L [E C]. simpl in *.
  split.
  - intros x. eapply runtime_wf_mono; eauto.
  - eapply (proj2 formulas_wf_mono); eauto.
Qed.

(** Монотонность отношения ослабления по обеим границам. *)
Lemma context_weaken_mono : forall n m l k d d',
    n <= m -> l <= k -> context_weaken n l d d' ->
    context_weaken m k d d'.
Proof.
  intros n m l k d d' N L [F B]. split; [exact F|].
  intros c I. destruct (B c I) as [J|J]; [left; exact J|right].
  exact (closure_wf_mono c n m l k N L J).
Qed.

(** Главная лемма ослабления: прямое и обратное равномерные выводы
    сохраняются при ослаблении контекста. Формулировка взаимная, потому что
    правило [U_atom] передаёт весь контекст в обратную цепочку, а правило
    [UB_rule] возвращается к прямому выводу тела.

    Обратите внимание: корректность исходного контекста не предполагается.
    В случае [U_forall] она берётся из самой посылки правила и переносится на
    ослабленный контекст через [context_weaken_wf]; в случае [U_implies]
    добавляемое замыкание сохраняется дословно, поэтому отношение
    поднимается через [context_weaken_cons]. *)

Lemma uniform_context_weaken_mutual :
  (forall n l d B (e : environment B) g,
     uniform n l d B e g ->
     forall d', context_weaken n l d d' -> uniform n l d' B e g) /\
  (forall n l d B (e : environment B) c p t,
     uniform_back n l d B e c p t ->
     forall d', context_weaken n l d d' -> uniform_back n l d' B e c p t).
Proof.
  apply uniform_renaming_mutind; intros.
  - apply U_true.
  - apply U_eq. exact e0.
  - apply U_and; [eapply H|eapply H0]; eauto.
  - apply U_or_l. eapply H; eauto.
  - apply U_or_r. eapply H; eauto.
  - eapply U_exists; [exact p|]. eapply H; eauto.
  - apply U_forall.
    + eapply context_weaken_wf; eauto.
    + exact e0.
    + exact g0.
    + eapply H.
      apply (context_weaken_mono n (S n) l (S l)); lia || assumption.
  - apply U_implies. eapply H.
    apply context_weaken_cons; assumption.
  - eapply U_atom.
    + eapply (proj1 H0); eauto.
    + eapply H; eauto.
  - apply UB_fact. exact e0.
  - apply UB_rule. + exact e0. + eapply H; eauto.
  - apply UB_and_l. eapply H; eauto.
  - apply UB_and_r. eapply H; eauto.
  - eapply UB_forall. + exact p0. + eapply H; eauto.
Qed.

(** ** Следствия: добавление программной формулы, хвост, перестановка *)

(** Добавление корректного замыкания в голову контекста. *)
Lemma uniform_context_add : forall n l d c B (e : environment B) g,
    closure_wf n l c -> uniform n l d B e g -> uniform n l (c :: d) B e g.
Proof.
  intros n l d c B e g W U.
  eapply (proj1 uniform_context_weaken_mutual); [exact U|].
  apply context_weaken_head; exact W.
Qed.

(** Добавление корректного хвоста в конец контекста: форма, удобная для
    наращивания программы доказанными программными формулами. *)
Lemma uniform_context_append : forall n l d extra B (e : environment B) g,
    context_wf n l extra ->
    uniform n l d B e g -> uniform n l (d ++ extra) B e g.
Proof.
  intros n l d extra B e g W U.
  eapply (proj1 uniform_context_weaken_mutual); [exact U|].
  apply context_weaken_app; exact W.
Qed.

(** Перестановка контекста допустима безусловно: [Permutation] даёт отношение
    ослабления, так как каждый элемент нового списка встречается в старом.
    Это ответ на вопрос о независимости вывода от порядка программных формул.
    Обратите внимание: корректность добавленных замыканий здесь не нужна,
    поскольку список не меняется, а лишь переставляется. *)
Lemma uniform_context_permute : forall n l d d' B (e : environment B) g,
    Permutation d d' ->
    uniform n l d B e g -> uniform n l d' B e g.
Proof.
  intros n l d d' B e g P U.
  eapply (proj1 uniform_context_weaken_mutual); [exact U|]. split.
  - intros c I. eapply Permutation_in; [exact P|exact I].
  - intros c I. left. eapply Permutation_in.
    + apply Permutation_sym; exact P.
    + exact I.
Qed.

(** Перестановка сохраняет и обратную цепочку. *)
Lemma uniform_back_context_permute : forall n l d d' B
    (e : environment B) c p t,
    Permutation d d' ->
    uniform_back n l d B e c p t -> uniform_back n l d' B e c p t.
Proof.
  intros n l d d' B e c p t P U.
  eapply (proj2 uniform_context_weaken_mutual); [exact U|]. split.
  - intros c0 I. eapply Permutation_in; [exact P|exact I].
  - intros c0 I. left. eapply Permutation_in.
    + apply Permutation_sym; exact P.
    + exact I.
Qed.

(** Обмен двух соседних замыканий — самая употребительная перестановка:
    именно она нужна, когда гипотетическая цель добавляет замыкание поверх
    уже ослабленного контекста. *)
Lemma uniform_context_swap : forall n l d a b B (e : environment B) g,
    uniform n l (a :: b :: d) B e g -> uniform n l (b :: a :: d) B e g.
Proof.
  intros n l d a b B e g U.
  eapply uniform_context_permute; [|exact U].
  apply perm_swap.
Qed.

(** ** Локальный контекст: гипотетическая цель

    Правило [U_implies] строит замыкание из самой секвенции: тип имён [B],
    программная формула [c] и текущее окружение [e]. Обратное чтение этого
    правила — единственное, что даёт правило для цели вида [GImplies], так
    что эквивалентность «гипотетическая цель против локального контекста»
    устанавливается без индукции, разбором формы цели. Это и есть
    синтаксическая основа добавления программной формулы в контекст —
    то же самое, что доказать гипотетическую цель.

    Отметим сразу, что программная формула не имеет собственного чтения
    «доказуемой цели»: цели строятся только конструкторами [goal], и
    программная формула может появиться в цели лишь как антецедент
    [GImplies] либо как источник атомов в [U_atom]. Именно поэтому в
    дальнейшем «доказуемость программной формулы» формулируется через её атомарные
    следствия, а не через отдельную цель. *)

(** Введение гипотетической цели: вывод тела в расширенном контексте даёт
    вывод импликации. *)
Lemma uniform_implies_intro : forall n l d B (e : environment B)
    (c : clause B) g,
    uniform n l
      ({| closure_binders := B; closure_clause := c; closure_env := e |} :: d)
      B e g ->
    uniform n l d B e (GImplies c g).
Proof.
  intros n l d B e c g U. apply U_implies. exact U.
Qed.

(** Устранение гипотетической цели: вывод импликации даёт вывод тела в
    контексте с добавленным замыканием. *)
Lemma uniform_implies_elim : forall n l d B (e : environment B)
    (c : clause B) g,
    uniform n l d B e (GImplies c g) ->
    uniform n l
      ({| closure_binders := B; closure_clause := c; closure_env := e |} :: d)
      B e g.
Proof.
  intros n l d B e c g U.
  exact (uniform_implies_observation n l d B e (GImplies c g) U).
Qed.

(** Эквивалентность в обе стороны. *)
Lemma uniform_implies_iff : forall n l d B (e : environment B)
    (c : clause B) g,
    uniform n l d B e (GImplies c g) <->
    uniform n l
      ({| closure_binders := B; closure_clause := c; closure_env := e |} :: d)
      B e g.
Proof.
  intros. split; [apply uniform_implies_elim|apply uniform_implies_intro].
Qed.

(** ** Всеобщая цель

    Правило [U_forall] — единственное правило для [GForall], поэтому
    «доказуемость всеобщей цели» и «доказуемость её eigen-экземпляра»
    эквивалентны при выполненных проверках корректности. Проверки входят в
    посылку самого правила, поэтому обратное чтение даёт их отдельно. *)

(** Введение всеобщей цели по её eigen-экземпляру. *)
Lemma uniform_forall_intro : forall n l d B (e : environment B)
    (g : goal (option B)),
    context_wf n l d -> environment_wf n l e ->
    goal_wf n l (GForall g) ->
    uniform (S n) (S l) d (option B)
      (extend_environment (EVar (n, S l)) e) g ->
    uniform n l d B e (GForall g).
Proof.
  intros n l d B e g CW EW GW U. apply U_forall; assumption.
Qed.

(** Устранение всеобщей цели: вывод [GForall] даёт вывод тела с
    eigen-переменной [EVar (n, S l)]. *)
Lemma uniform_forall_elim : forall n l d B (e : environment B)
    (g : goal (option B)),
    uniform n l d B e (GForall g) ->
    uniform (S n) (S l) d (option B)
      (extend_environment (EVar (n, S l)) e) g.
Proof.
  intros n l d B e g U.
  exact (uniform_forall_observation n l d B e (GForall g) U).
Qed.

(** Обращение правила [U_forall] «в одну сторону»: из вывода всеобщей цели
    извлекаются проверки корректности контекста, окружения и цели. Формулировка
    повторяет стиль [Pure.Uniform.PureUniformObservations]: свойство задаётся
    зависимым сопоставлением по форме цели, поэтому обращение не порождает
    равенств типов (которые потребовали бы аксиомы единственности
    доказательств). *)
Lemma uniform_forall_premises : forall n l d B (e : environment B)
    (g : goal B),
    uniform n l d B e g ->
    match g in goal C return environment C -> Prop with
    | GForall a => fun e0 =>
        context_wf n l d /\ environment_wf n l e0 /\ goal_wf n l (GForall a)
    | _ => fun _ => True
    end e.
Proof.
  intros n l d B e g U. destruct U; simpl; tauto.
Qed.

(** Эквивалентность: всеобщая цель доказуема тогда и только тогда, когда
    доказуем её eigen-экземпляр. *)
Lemma uniform_forall_iff : forall n l d B (e : environment B)
    (g : goal (option B)),
    context_wf n l d -> environment_wf n l e ->
    goal_wf n l (GForall g) ->
    (uniform n l d B e (GForall g) <->
     uniform (S n) (S l) d (option B)
       (extend_environment (EVar (n, S l)) e) g).
Proof.
  intros n l d B e g CW EW GW. split.
  - apply uniform_forall_elim.
  - apply uniform_forall_intro; assumption.
Qed.

(** ** Атомарная цель

    Атом — единственное место, где вывод обращается к контексту. Поэтому
    инверсия атомарного вывода и замена аргумента на терм с тем же
    раскрытием — основные рабочие инструменты для рассуждений об избыточности
    программных формул. *)

(** Инверсия: атомарный вывод указывает замыкание контекста и обратную
    цепочку с тем же раскрытым аргументом. Обращение переиспользует уже
    доказанное [herbrand_uniform_atomic_back], поэтому равенства типов имён
    здесь не возникают. *)
Lemma uniform_atom_inv : forall n l d B (e : environment B) p (t : term B),
    uniform n l d B e (GAtom p t) ->
    exists c, In c d /\
      uniform_back n l d (closure_binders c) (closure_env c)
        (closure_clause c) p (instantiate e t).
Proof.
  intros n l d B e p t U.
  exact (herbrand_uniform_atomic_back n l d B e (GAtom p t) U).
Qed.

(** Два терма с одинаковым раскрытием неразличимы в атомарной цели:
    обратная цепочка работает с раскрытым аргументом, а не с синтаксисом.
    Эта лемма позволяет переписывать аргумент атома, не меняя вывода. *)
Lemma uniform_atom_congr : forall n l d B (e : environment B) p
    (a b : term B),
    instantiate e a = instantiate e b ->
    uniform n l d B e (GAtom p a) -> uniform n l d B e (GAtom p b).
Proof.
  intros n l d B e p a b E U.
  apply uniform_atom_inv in U. destruct U as [c [I Bk]].
  eapply U_atom; [exact I|]. rewrite <- E. exact Bk.
Qed.
