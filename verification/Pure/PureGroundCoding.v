From Stdlib Require Import List Arith Lia.
Require Import Terms Pure.PureFormulas.
Require Export TermGroundCoding.
Require TermBinders.

(** * Устранение логических имён в чистых секвенциях

    Для построения модели Эрбрана понадобится синтаксис без свободных
    логических имён; eigen-имена и связанные имена по-прежнему
    разрешены. Замена логических имён одной константой устраняет их,
    но не сохраняет различия между ними. Для открытой секвенции
    понадобится обратимое кодирование обоих классов свободных имён
    в eigen-имена. Здесь обе операции продолжаются с термов до целой
    секвенции; сохранение общезначимости доказывается отдельно. *)

(** Сокращения для свойств преобразования термов и перехода к проверке
    терма без связанных имён. *)
Notation open_encode_term_wf :=
  TermGroundCoding.open_encode_term_wf (only parsing).
Notation open_decode_formula_term_wf :=
  TermGroundCoding.open_decode_formula_term_wf (only parsing).
Notation open_decode_encode_term :=
  TermGroundCoding.open_decode_encode_term (only parsing).
Notation open_runtime_formula_wf_reverse :=
  TermBinders.formula_term_wf_to_runtime (only parsing).

(** ** Ground-подстановка и соответствие контекстов *)

(** Подстановка действует под кванторами, оставляя тип связанных имён
    неизменным; одинаковая функция применяется ко всем вхождениям. *)
Fixpoint herbrand_ground_goal {B} (g : goal B) : goal B :=
  match g with
  | GAtom p t => GAtom p (logical_vars_to_zero t)
  | GEq a b => GEq (logical_vars_to_zero a) (logical_vars_to_zero b)
  | GTrue => GTrue
  | GFalse => GFalse
  | GAnd a b => GAnd (herbrand_ground_goal a) (herbrand_ground_goal b)
  | GOr a b => GOr (herbrand_ground_goal a) (herbrand_ground_goal b)
  | GExists a => GExists (herbrand_ground_goal a)
  | GForall a => GForall (herbrand_ground_goal a)
  | GImplies d a => GImplies (herbrand_ground_clause d)
                              (herbrand_ground_goal a)
  end
(** Программные формулы преобразуются одновременно с целями. *)
with herbrand_ground_clause {B} (d : clause B) : clause B :=
  match d with
  | DAtom p t => DAtom p (logical_vars_to_zero t)
  | DImplies g p t => DImplies (herbrand_ground_goal g) p
                                 (logical_vars_to_zero t)
  | DForall a => DForall (herbrand_ground_clause a)
  | DAnd a b => DAnd (herbrand_ground_clause a) (herbrand_ground_clause b)
  end.

(** Ground-окружение не содержит свободных логических имён ни в одном
    значении; тип связанных имён может быть произвольным. *)
Definition herbrand_ground_environment {B} (e : environment B) : Prop :=
  forall x, no_logical_vars (e x).

(** Термы с нулевой границей не содержат свободных логических имён и потому
    не меняются при подстановке; связанные имена по-прежнему разрешены. *)
Lemma herbrand_ground_closed_term : forall B (t : term B) l,
    formula_term_wf 0 l t -> logical_vars_to_zero t = t.
Proof.
  unfold logical_vars_to_zero.
  intros B t; induction t; intros l W; simpl in *; try reflexivity.
  - destruct W as [W _]; lia.
  - destruct W as [A B0]. now rewrite (IHt1 l A), (IHt2 l B0).
Qed.

(** Подстановка буквально сохраняет любую цель и программную формулу
    с нулевой границей, в том числе с внешними связанными именами. *)
Lemma herbrand_ground_closed_formulas :
  (forall B (g : goal B) l, goal_wf 0 l g -> herbrand_ground_goal g = g) /\
  (forall B (c : clause B) l, clause_wf 0 l c ->
    herbrand_ground_clause c = c).
Proof.
  apply formula_mutual_ind; simpl; intros;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    f_equal; eauto using herbrand_ground_closed_term.
Qed.

(** Окружения сравниваются поточечно, без функциональной экстенсиональности. *)
Definition herbrand_ground_env_rel {B} (e e' : environment B) : Prop :=
  forall x, e' x = logical_vars_to_zero (e x).

(** Соответствующее замыкание сохраняет тип связанных имён. *)
Inductive herbrand_ground_closure_rel : closure -> closure -> Prop :=
| herbrand_ground_closure_rel_intro :
    forall B (c : clause B) (e e' : environment B),
      herbrand_ground_env_rel e e' ->
      herbrand_ground_closure_rel
        {| closure_binders := B; closure_clause := c; closure_env := e |}
        {| closure_binders := B; closure_clause := herbrand_ground_clause c;
           closure_env := e' |}.

(** Каждый элемент исходного контекста представлен в целевом контексте;
    наличие дополнительных замыканий разрешено без условий на них. *)
Definition herbrand_ground_context_rel (d d' : context) : Prop :=
  forall c, In c d -> exists c', In c' d' /\
    herbrand_ground_closure_rel c c'.

(** Подстановка сохраняет корректность типизированного терма. *)
Lemma herbrand_ground_formula_term_wf : forall B (t : term B) n l,
    formula_term_wf n l t -> formula_term_wf n l (logical_vars_to_zero t).
Proof.
  unfold TermBinders.formula_term_wf, logical_vars_to_zero.
  intros B t; induction t; intros; simpl in *; intuition.
Qed.

(** Корректность целей и программных формул сохраняется одновременно. *)
Lemma herbrand_ground_formulas_wf :
  (forall B (g : goal B) n l, goal_wf n l g ->
    goal_wf n l (herbrand_ground_goal g)) /\
  (forall B (c : clause B) n l, clause_wf n l c ->
    clause_wf n l (herbrand_ground_clause c)).
Proof.
  apply formula_mutual_ind; simpl; intros;
    intuition eauto using herbrand_ground_formula_term_wf.
Qed.

(** Раскрытие при поточечно связанных окружениях коммутирует с подстановкой. *)
Lemma herbrand_ground_instantiate_rel : forall B (t : term B) e e',
    herbrand_ground_env_rel e e' ->
    apply_bound_env e' (logical_vars_to_zero t) =
      logical_vars_to_zero (apply_bound_env e t).
Proof.
  intros B t e e' E.
  transitivity
    (apply_bound_env (fun x => logical_vars_to_zero (e x))
      (logical_vars_to_zero t)).
  - now apply apply_bound_env_pointwise.
  - apply logical_vars_to_zero_apply_bound_env.
Qed.

(** Ground-контекст состоит из замыканий с ground-программными формулами
    и окружениями. *)
Definition herbrand_ground_context (d : context) : Prop :=
  forall c, In c d ->
    herbrand_ground_clause (closure_clause c) = closure_clause c /\
    herbrand_ground_environment (closure_env c).

(** ** Кодирование и декодирование свободных имён *)

(** Кодирование целей и программных формул сохраняет связанные имена и действует
    одинаково на всех вхождениях, в том числе внутри локальных правил. *)
Fixpoint open_encode_goal {B} fl fe (g : goal B) : goal B :=
  match g with
  | GAtom p t => GAtom p (open_encode_term fl fe t)
  | GEq a b => GEq (open_encode_term fl fe a) (open_encode_term fl fe b)
  | GTrue => GTrue
  | GFalse => GFalse
  | GAnd a b => GAnd (open_encode_goal fl fe a) (open_encode_goal fl fe b)
  | GOr a b => GOr (open_encode_goal fl fe a) (open_encode_goal fl fe b)
  | GExists a => GExists (open_encode_goal fl fe a)
  | GForall a => GForall (open_encode_goal fl fe a)
  | GImplies c a => GImplies (open_encode_clause fl fe c)
      (open_encode_goal fl fe a)
  end
(** Программные формулы преобразуются одновременно с целями. *)
with open_encode_clause {B} fl fe (c : clause B) : clause B :=
  match c with
  | DAtom p t => DAtom p (open_encode_term fl fe t)
  | DImplies g p t => DImplies (open_encode_goal fl fe g) p
      (open_encode_term fl fe t)
  | DForall a => DForall (open_encode_clause fl fe a)
  | DAnd a b => DAnd (open_encode_clause fl fe a) (open_encode_clause fl fe b)
  end.

(** Кодирование лексического окружения действует поточечно. *)
Definition open_encode_environment {B} fl fe (e : environment B) :
    environment B := fun b => open_encode_term fl fe (e b).

(** Кодирование замыкания не меняет тип его связанных имён. *)
Definition open_encode_closure fl fe (c : closure) : closure :=
  {| closure_binders := closure_binders c;
     closure_clause := open_encode_clause fl fe (closure_clause c);
     closure_env := open_encode_environment fl fe (closure_env c) |}.

(** Один и тот же кодировщик применяется к каждому замыканию контекста. *)
Definition open_encode_context fl fe (d : context) : context :=
  map (open_encode_closure fl fe) d.

(** Декодирование распространяется под связки и кванторы, не изменяя тип
    связанных имён ни в цели, ни в программной формуле. *)
Fixpoint open_decode_goal {B} n level (g : goal B) : goal B :=
  match g with
  | GAtom p t => GAtom p (open_decode_term n level t)
  | GEq a b => GEq (open_decode_term n level a) (open_decode_term n level b)
  | GTrue => GTrue
  | GFalse => GFalse
  | GAnd a b => GAnd (open_decode_goal n level a) (open_decode_goal n level b)
  | GOr a b => GOr (open_decode_goal n level a) (open_decode_goal n level b)
  | GExists a => GExists (open_decode_goal n level a)
  | GForall a => GForall (open_decode_goal n level a)
  | GImplies c a => GImplies (open_decode_clause n level c)
      (open_decode_goal n level a)
  end
(** Программная формула декодируется вместе с целями её правил. *)
with open_decode_clause {B} n level (c : clause B) : clause B :=
  match c with
  | DAtom p t => DAtom p (open_decode_term n level t)
  | DImplies g p t => DImplies (open_decode_goal n level g) p
      (open_decode_term n level t)
  | DForall a => DForall (open_decode_clause n level a)
  | DAnd a b => DAnd (open_decode_clause n level a) (open_decode_clause n level b)
  end.

(** Декодирование действует поточечно на окружение и одинаково на все
    замыкания контекста, сохраняя их типы связанных имён. *)
Definition open_decode_environment {B} n level (e : environment B)
    : environment B := fun b => open_decode_term n level (e b).

(** Декодирование замыкания согласованно преобразует программную формулу
    и окружение. *)
Definition open_decode_closure n level (c : closure) : closure :=
  {| closure_binders := closure_binders c;
     closure_clause := open_decode_clause n level (closure_clause c);
     closure_env := open_decode_environment n level (closure_env c) |}.

(** Контекст декодируется поэлементно без удаления повторяющихся замыканий. *)
Definition open_decode_context n level (d : context) : context :=
  map (open_decode_closure n level) d.

(** ** Ground-свойство и корректность преобразований *)

(** Кодированные цель и программная формула неподвижны относительно
    ground-подстановки. *)
Lemma open_encode_formulas_ground :
  (forall B (g : goal B) fl fe,
    herbrand_ground_goal (open_encode_goal fl fe g) = open_encode_goal fl fe g) /\
  (forall B (c : clause B) fl fe,
    herbrand_ground_clause (open_encode_clause fl fe c) =
      open_encode_clause fl fe c).
Proof.
  assert (T : forall B (t : term B) fl fe,
    logical_vars_to_zero (open_encode_term fl fe t) = open_encode_term fl fe t).
  { unfold logical_vars_to_zero, open_encode_term.
    intros B t; induction t; simpl; intros; try reflexivity.
    now rewrite IHt1, IHt2. }
  apply formula_mutual_ind; simpl; intros; rewrite ?T; congruence.
Qed.

(** Кодированное окружение ground даже при бесконечном типе имён. *)
Lemma open_encode_environment_ground : forall B (e : environment B) fl fe,
    herbrand_ground_environment (open_encode_environment fl fe e).
Proof. intros B e fl fe x. apply open_encode_term_ground. Qed.

(** Каждое кодированное замыкание и весь кодированный контекст являются ground. *)
Lemma open_encode_context_ground : forall d fl fe,
    herbrand_ground_context (open_encode_context fl fe d).
Proof.
  intros d fl fe c I. unfold open_encode_context in I.
  apply in_map_iff in I. destruct I as [[B p e] [<- I]].
  unfold open_encode_closure; simpl. split.
  - apply (proj2 open_encode_formulas_ground).
  - apply open_encode_environment_ground.
Qed.

(** Корректность кодированных целей и программных формул сохраняется взаимной
    индукцией. *)
Lemma open_encode_formulas_wf :
  (forall B (g : goal B) n level, goal_wf n level g ->
    goal_wf (2 * n) level (open_encode_goal open_code_logical open_code_eigen g)) /\
  (forall B (c : clause B) n level, clause_wf n level c ->
    clause_wf (2 * n) level
      (open_encode_clause open_code_logical open_code_eigen c)).
Proof.
  apply formula_mutual_ind; simpl; intros;
    intuition eauto using TermGroundCoding.open_encode_term_wf.
Qed.

(** После кодирования runtime-окружения корректны на удвоенной границе. *)
Lemma open_encode_environment_wf : forall B (e : environment B) n level,
    environment_wf n level e ->
    environment_wf (2 * n) level
      (open_encode_environment open_code_logical open_code_eigen e).
Proof.
  intros B e n level W x. apply TermBinders.formula_term_wf_to_runtime.
  apply TermGroundCoding.open_encode_term_wf.
  now apply TermBinders.proof_term_to_formula_term_wf, W.
Qed.

(** Вся последовательность замыканий после кодирования корректна на той же
    удвоенной границе и сохраняет порядок, кратность и совместные имена. *)
Lemma open_encode_context_wf : forall d n level,
    context_wf n level d ->
    context_wf (2 * n) level
      (open_encode_context open_code_logical open_code_eigen d).
Proof.
  intros d n level W. unfold open_encode_context, context_wf in *.
  apply Forall_forall. intros c I. apply in_map_iff in I.
  destruct I as [[B p e] [<- I]].
  apply Forall_forall with (x :=
    {| closure_binders := B; closure_clause := p; closure_env := e |}) in W;
    [|exact I].
  destruct W as [E P]. unfold closure_wf, open_encode_closure; simpl in *.
  split; [now apply open_encode_environment_wf|
    now apply (proj2 open_encode_formulas_wf)].
Qed.

(** Одновременное декодирование сохраняет корректность формул под всеми
    связками и кванторами на одной и той же относительной глубине. *)
Lemma open_decode_formulas_wf :
  (forall B (g : goal B) n level depth,
    goal_wf (2 * n + depth) (level + depth) g ->
    goal_wf (n + depth) (level + depth) (open_decode_goal n level g)) /\
  (forall B (c : clause B) n level depth,
    clause_wf (2 * n + depth) (level + depth) c ->
    clause_wf (n + depth) (level + depth) (open_decode_clause n level c)).
Proof.
  apply formula_mutual_ind; simpl; intros;
    intuition eauto using TermGroundCoding.open_decode_formula_term_wf.
Qed.

(** Декодированное окружение корректно поточечно, включая неиспользуемые
    значения, и не требует перечисления связанных имён. *)
Lemma open_decode_environment_wf : forall B (e : environment B) n level depth,
    environment_wf (2 * n + depth) (level + depth) e ->
    environment_wf (n + depth) (level + depth)
      (open_decode_environment n level e).
Proof.
  intros B e n level depth W x. apply open_decode_proof_term, W.
Qed.

(** Декодирование корректного контекста сохраняет корректность каждой
    программной формулы и каждого лексического окружения. *)
Lemma open_decode_context_wf : forall d n level depth,
    context_wf (2 * n + depth) (level + depth) d ->
    context_wf (n + depth) (level + depth) (open_decode_context n level d).
Proof.
  intros d n level depth W. unfold open_decode_context, context_wf in *.
  apply Forall_forall. intros c I. apply in_map_iff in I.
  destruct I as [[B p e] [<- I]].
  apply Forall_forall with (x :=
    {| closure_binders := B; closure_clause := p; closure_env := e |}) in W;
    [|exact I].
  destruct W as [E P]. unfold closure_wf, open_decode_closure; simpl in *.
  split; [now apply open_decode_environment_wf|
    now apply (proj2 open_decode_formulas_wf)].
Qed.

(** ** Восстановление исходной секвенции *)

(** Кодирование и декодирование сокращаются на любых корректных исходных
    целях и программных формулах, включая локальные правила и связанные переменные. *)
Lemma open_decode_encode_formulas :
  (forall B (g : goal B) n level bound, goal_wf bound level g ->
    open_decode_goal n level
      (open_encode_goal open_code_logical open_code_eigen g) = g) /\
  (forall B (c : clause B) n level bound, clause_wf bound level c ->
    open_decode_clause n level
      (open_encode_clause open_code_logical open_code_eigen c) = c).
Proof.
  apply formula_mutual_ind; simpl; intros;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    f_equal; eauto using TermGroundCoding.open_decode_encode_term.
Qed.

(** Корректное лексическое окружение восстанавливается поточечно; равенство
    функций и разрешимость равенства связанных имён не используются. *)
Lemma open_decode_encode_environment : forall B (e : environment B)
    n level bound, environment_wf bound level e -> forall b,
    open_decode_term n level
      (open_encode_environment open_code_logical open_code_eigen e b) = e b.
Proof.
  intros B e n level bound W b.
  apply TermGroundCoding.open_decode_encode_term with (bound := bound).
  now apply TermBinders.proof_term_to_formula_term_wf, W.
Qed.

(** Продление окружения произвольным свидетелем коммутирует с декодированием
    поточечно; равенство функций не требуется. *)
Lemma open_decode_environment_extend : forall B n level (e : environment B) t b,
    open_decode_environment n level (extend_environment t e) b =
    extend_environment (open_decode_term n level t)
      (open_decode_environment n level e) b.
Proof. intros B n level e t [b|]; reflexivity. Qed.

(** Под всеобщим квантором выделенные кодированная и исходная eigen-переменные
    также дают поточечно согласованные продолжения окружений. *)
Lemma open_decode_environment_fresh : forall B n level depth
    (e : environment B) b,
    open_decode_environment n level
      (extend_environment (EVar (2 * n + depth, S (level + depth))) e) b =
    extend_environment (EVar (n + depth, S (level + depth)))
      (open_decode_environment n level e) b.
Proof.
  intros B n level depth e [b|]; [reflexivity|].
  change (@lift_runtime Empty_set
    (open_decode_eigen n level (2 * n + depth, S (level + depth))) =
    EVar (n + depth, S (level + depth))).
  rewrite open_decode_fresh_eigen. reflexivity.
Qed.

(** Поточечное соответствие окружений не требует равенства функций. *)
Definition open_decode_env_rel {B} n level (e e' : environment B) : Prop :=
  forall x, e' x = open_decode_term n level (e x).

(** Соответствующее замыкание сохраняет тип связанных имён и декодирует
    одновременно программную формулу и лексическое окружение. *)
Inductive open_decode_closure_rel n level : closure -> closure -> Prop :=
| open_decode_closure_rel_intro : forall B (c : clause B) (e e' : environment B),
    open_decode_env_rel n level e e' ->
    open_decode_closure_rel n level
      {| closure_binders := B; closure_clause := c; closure_env := e |}
      {| closure_binders := B; closure_clause := open_decode_clause n level c;
         closure_env := e' |}.

(** Каждое исходное программное замыкание представлено в целевом контексте;
    дополнительные замыкания допустимы без условий на них. *)
Definition open_decode_context_rel n level (d d' : context) : Prop :=
  forall c, In c d -> exists c', In c' d' /\
    open_decode_closure_rel n level c c'.

(** Поточечное соответствие окружений сохраняет раскрытие любого терма. *)
Lemma open_decode_instantiate_rel : forall B (t : term B) e e' n level,
    open_decode_env_rel n level e e' ->
    apply_bound_env e' (open_decode_term n level t) =
    open_decode_term n level (apply_bound_env e t).
Proof.
  intros B t e e' n level R.
  transitivity
    (apply_bound_env (fun b => open_decode_term n level (e b))
      (open_decode_term n level t)).
  - now apply apply_bound_env_pointwise.
  - apply TermGroundCoding.open_decode_term_instantiate.
Qed.

(** Канонически декодированный контекст удовлетворяет отношению переноса. *)
Lemma open_decode_context_rel_map : forall d n level,
    open_decode_context_rel n level d (open_decode_context n level d).
Proof.
  intros d n level [B c e] I. exists
    (open_decode_closure n level
      {| closure_binders := B; closure_clause := c; closure_env := e |}).
  split; [apply in_map; exact I|]. constructor. intros x; reflexivity.
Qed.

(** Кодирование окружения с последующим декодированием связано с исходным
    окружением в направлении, необходимом взаимной индукции. *)
Lemma open_decode_encoded_env_rel : forall B (e : environment B) n level bound,
    environment_wf bound level e ->
    open_decode_env_rel n level
      (open_encode_environment open_code_logical open_code_eigen e) e.
Proof.
  intros B e n level bound W x. symmetry.
  eapply open_decode_encode_environment; exact W.
Qed.

(** Исходный контекст содержит соответствующее декодированное замыкание
    каждого своего кодированного элемента, включая его окружение. *)
Lemma open_decode_encoded_context_rel : forall d n level bound,
    context_wf bound level d ->
    open_decode_context_rel n level
      (open_encode_context open_code_logical open_code_eigen d) d.
Proof.
  intros d n level bound W c I. unfold open_encode_context in I.
  apply in_map_iff in I. destruct I as [[B p e] [<- I]].
  pose proof W as WC. apply Forall_forall with (x :=
    {| closure_binders := B; closure_clause := p; closure_env := e |}) in WC;
    [|exact I].
  destruct WC as [E P].
  exists {| closure_binders := B; closure_clause := p; closure_env := e |}.
  split; [exact I|]. unfold open_encode_closure; simpl.
  rewrite <- (proj2 open_decode_encode_formulas B p n level bound P) at 2.
  constructor. eapply open_decode_encoded_env_rel; exact E.
Qed.
