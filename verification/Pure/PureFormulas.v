From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms.
Require TermBinders Utils.

(** * Синтаксис чистого фрагмента

    Цели и программные формулы строятся над термами. Параметр [B]
    задаёт тип внешних связанных имён [BVar]; логические переменные
    [LVar] и eigen-переменные [EVar] принадлежат отдельным классам имён.
    Грамматика не задаёт ни истинность, ни порядок решения целей. *)

(** Сокращения повторно предоставляют проверку термов и её законы из
    термового слоя; отдельной проверки на уровне формул здесь нет. *)
Notation formula_term_wf bound level :=
  (TermBinders.formula_term_wf bound level) (only parsing).
Notation formula_term_wf_lift_runtime :=
  TermBinders.formula_term_wf_lift_runtime (only parsing).
Notation lift_runtime_formula_wf :=
  TermBinders.lift_runtime_formula_wf (only parsing).
Notation lift_runtime_wf :=
  TermBinders.lift_runtime_wf (only parsing).
Notation formula_term_wf_mono :=
  TermBinders.formula_term_wf_mono (only parsing).
Notation runtime_wf_mono :=
  Terms.runtime_wf_mono (only parsing).
Notation open_rectangle_instance_wf :=
  Terms.open_rectangle_instance_wf (only parsing).

(** Цели и программные формулы [clause] определяются одновременно:
    импликация цели содержит программную формулу, а тело правила — цель.
    В теле квантора [None] обозначает новое связанное имя, а [Some b] —
    прежнее имя [b]. *)
Inductive goal : Type -> Type :=
(** Атом предиката с одним термовым аргументом. *)
| GAtom : forall {B}, nat -> term B -> goal B
(** Равенство двух термов. *)
| GEq : forall {B}, term B -> term B -> goal B
(** Истина. *)
| GTrue : forall {B}, goal B
(** Ложь. *)
| GFalse : forall {B}, goal B
(** Конъюнкция целей. *)
| GAnd : forall {B}, goal B -> goal B -> goal B
(** Дизъюнкция целей. *)
| GOr : forall {B}, goal B -> goal B -> goal B
(** Существование связывает новое имя [None]. *)
| GExists : forall {B}, goal (option B) -> goal B
(** Всеобщая цель связывает новое имя [None]. *)
| GForall : forall {B}, goal (option B) -> goal B
(** Импликация с программной формулой в посылке и целью в заключении. *)
| GImplies : forall {B}, clause B -> goal B -> goal B
(** Программная формула: факт, правило с телом-целью, всеобщность или
    конъюнкция программных формул. *)
with clause : Type -> Type :=
(** Факт с головой-предикатом. *)
| DAtom : forall {B}, nat -> term B -> clause B
(** Правило: цель-тело влечёт указанный головной атом. *)
| DImplies : forall {B}, goal B -> nat -> term B -> clause B
(** Всеобщая программная формула со связанным именем [None]. *)
| DForall : forall {B}, clause (option B) -> clause B
(** Конъюнкция программных формул. *)
| DAnd : forall {B}, clause B -> clause B -> clause B.

(** Взаимная корректность цели и программы требует корректности всех их
    термов при указанной границе идентификаторов и уровне. *)
Fixpoint goal_wf {B} (bound level : nat) (g : goal B) : Prop :=
  match g with
  | GAtom _ t => formula_term_wf bound level t
  | GEq a b => formula_term_wf bound level a /\
               formula_term_wf bound level b
  | GTrue | GFalse => True
  | GAnd a b | GOr a b => goal_wf bound level a /\
                           goal_wf bound level b
  | GExists g | GForall g => goal_wf bound level g
  | GImplies d g => clause_wf bound level d /\
                    goal_wf bound level g
  end
(** Для программных формул проверяются головы, тела и вложенные формулы. *)
with clause_wf {B} (bound level : nat) (d : clause B) : Prop :=
  match d with
  | DAtom _ t => formula_term_wf bound level t
  | DImplies g _ t => goal_wf bound level g /\
                      formula_term_wf bound level t
  | DForall d => clause_wf bound level d
  | DAnd a b => clause_wf bound level a /\
                clause_wf bound level b
  end.

(** Закрытость запрещает свободные логические и eigen-переменные, но не исключает
    никаких конструкторов FOHH и не ограничивает вложенность кванторов. *)
Definition closed_goal (g : goal Empty_set) : Prop := goal_wf 0 0 g.

(** Взаимные принципы индукции позволяют доказывать свойства целей и
    программных формул с гипотезами для формул обоих видов. *)
Scheme goal_mutual_ind := Induction for goal Sort Prop
with clause_mutual_ind := Induction for clause Sort Prop.
(** Объединённый принцип выдаёт оба утверждения как одну конъюнкцию. *)
Combined Scheme formula_mutual_ind from goal_mutual_ind, clause_mutual_ind.

(** ** Используемые связанные и логические имена *)

(** Используя список связанных имён терма из [Terms], взаимно собираем встречающиеся
    внешние связанные имена цели и программной формулы. Под квантором
    удаляется его собственное имя; повторы в списках сохраняются. *)
Fixpoint goal_binder_support {B} (g : goal B) : list B :=
  match g with
  | GAtom _ t => term_binder_support t
  | GEq t u => term_binder_support t ++ term_binder_support u
  | GTrue | GFalse => []
  | GAnd a b | GOr a b => goal_binder_support a ++ goal_binder_support b
  | GExists a | GForall a => Utils.outer_binder_support (goal_binder_support a)
  | GImplies d a => clause_binder_support d ++ goal_binder_support a
  end
(** Внешние связанные имена программной формулы вычисляются аналогично. *)
with clause_binder_support {B} (d : clause B) : list B :=
  match d with
  | DAtom _ t => term_binder_support t
  | DImplies g _ t => goal_binder_support g ++ term_binder_support t
  | DForall a => Utils.outer_binder_support (clause_binder_support a)
  | DAnd a b => clause_binder_support a ++ clause_binder_support b
  end.

(** Взаимная рекурсия собирает список встречающихся логических имён цели и
    программной формулы, включая формулы под кванторами и в импликациях;
    повторы сохраняются. *)
Fixpoint goal_logical_support {B} (g : goal B) : list variable :=
  match g with
  | GAtom _ t => term_logical_support t
  | GEq t u => term_logical_support t ++ term_logical_support u
  | GTrue | GFalse => []
  | GAnd a b | GOr a b => goal_logical_support a ++ goal_logical_support b
  | GExists a | GForall a => goal_logical_support a
  | GImplies d a => clause_logical_support d ++ goal_logical_support a
  end
(** Часть взаимной рекурсии для программных формул собирает переменные голов, тел,
    квантифицированных формул и обеих частей конъюнкции. *)
with clause_logical_support {B} (d : clause B) : list variable :=
  match d with
  | DAtom _ t => term_logical_support t
  | DImplies g _ t => goal_logical_support g ++ term_logical_support t
  | DForall a => clause_logical_support a
  | DAnd a b => clause_logical_support a ++ clause_logical_support b
  end.

(** ** Лексические окружения, замыкания и контексты *)

(** Формула сама не хранит значения внешних связанных имён. Чтобы
    использовать программную формулу вне места её записи, сохраняем
    формулу вместе с окружением этих имён. *)
Record closure := {
  (** Тип связанных имён замыкания. *)
  closure_binders : Type;
  (** Сохранённая программная формула. *)
  closure_clause : clause closure_binders;
  (** Лексические значения её связанных имён. *)
  closure_env : environment closure_binders
}.

(** Контекст — список доступных программных замыканий. *)
Definition context := list closure.

(** Новое связанное имя отображается в данный runtime-терм, а прежние
    разрешаются в старом окружении. *)
Definition extend_environment {B} (t : runtime_term) (env : environment B)
    : environment (option B) :=
  fun x => match x with None => t | Some y => env y end.

(** Подстановка и расширение окружения коммутируют поточечно: новое имя
    получает образ свидетеля, прежние значения подставляются независимо. *)
Lemma solution_environment_extend_pointwise : forall rho B
    (e : environment B) t x,
    solution_environment rho (extend_environment t e) x =
    extend_environment (subst_logical rho t) (solution_environment rho e) x.
Proof.
  intros rho B e t [y|]; reflexivity.
Qed.

(** Каждый образ связанного имени окружения является корректным термом. *)
Definition environment_wf {B} bound level (env : environment B) :=
  forall x, runtime_term_wf bound level (env x).

(** Замыкание корректно, когда корректны его окружение и программная формула. *)
Definition closure_wf bound level (c : closure) :=
  environment_wf bound level (closure_env c) /\
  clause_wf bound level (closure_clause c).

(** Контекст корректен, когда корректно каждое его замыкание. *)
Definition context_wf bound level (d : context) :=
  Forall (closure_wf bound level) d.

(** ** Соответствие контекстов при замене окружений *)

(** Замыкания с одной формулой соответствуют при поточечном равенстве
    окружений, не требующем равенства функций. *)
Inductive lifting_closure_rel : closure -> closure -> Prop :=
| lifting_closure_rel_intro : forall B (c : clause B) (e e' : environment B),
    (forall x, e x = e' x) ->
    lifting_closure_rel
      {| closure_binders := B; closure_clause := c; closure_env := e |}
      {| closure_binders := B; closure_clause := c; closure_env := e' |}.

(** Каждому замыканию из любого из двух контекстов соответствует
    замыкание из другого. Порядок и кратность вхождений не учитываются. *)
Definition lifting_context_rel (d d' : context) : Prop :=
  (forall c, In c d -> exists c', In c' d' /\ lifting_closure_rel c c') /\
  (forall c', In c' d' -> exists c, In c d /\ lifting_closure_rel c c').

(** Замыкания сопоставляются сами себе при неизменных окружениях. *)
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

(** Корректность соответствующего контекста сохраняется поточечно. *)
Lemma lifting_context_rel_wf : forall n l d d',
    lifting_context_rel d d' -> context_wf n l d -> context_wf n l d'.
Proof.
  intros n l d d' [_ Back] W. apply Forall_forall. intros c' I.
  destruct (Back c' I) as [c [J R]].
  apply Forall_forall with (x := c) in W; [|exact J].
  destruct R. unfold closure_wf in *; simpl in *.
  destruct W as [E C]. split; [|exact C].
  intros x. rewrite <- H. apply E.
Qed.

(** ** Граница для подстановки в окружениях *)

(** После подстановки всё окружение, включая неиспользуемые значения,
    корректно без конечности типа связанных имён. *)
Lemma open_rectangle_solution_environment_wf : forall B (e : environment B)
    n level rho,
    scoped_instance rho -> environment_wf n level e ->
    environment_wf (open_rectangle_bound n level rho) level
      (solution_environment rho e).
Proof.
  intros B e n level rho SC W x. unfold solution_environment.
  apply Terms.open_rectangle_instance_wf; [exact SC|exact (W x)].
Qed.

(** ** Монотонность условий корректности *)

(** Корректность целей и программных формул монотонна по границе и
    уровню благодаря монотонности проверки составляющих термов. *)
Lemma formulas_wf_mono :
  (forall B (g : goal B) n m k l, n <= m -> k <= l ->
    goal_wf n k g -> goal_wf m l g) /\
  (forall B (d : clause B) n m k l, n <= m -> k <= l ->
    clause_wf n k d -> clause_wf m l d).
Proof.
  apply formula_mutual_ind; simpl; intros;
    intuition eauto using formula_term_wf_mono.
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

(** Увеличение границы и уровня сохраняет корректность контекста. Для каждого
    замыкания применяем монотонность его корректности. *)
Lemma context_wf_mono : forall d n m k l,
    n <= m -> k <= l -> context_wf n k d -> context_wf m l d.
Proof.
  intros d n m k l N L D. unfold context_wf in *.
  eapply Forall_impl; [|exact D]. intros c W.
  exact (closure_wf_mono c n m k l N L W).
Qed.

(** ** Раскрытие термов и наблюдаемые имена контекста *)

(** Инстанцирование корректного терма в корректном окружении даёт корректный
    runtime-терм. Индукция использует окружение для связанных переменных. *)
Lemma instantiate_wf : forall {B} (t : term B) env n level u,
    formula_term_wf n level t ->
    environment_wf n level env -> apply_bound_env env t = u ->
    runtime_term_wf n level u.
Proof.
  intros B t; induction t as [x|x|i|c|a IHa b IHb];
    intros env n level u W E I; simpl in *.
  - inversion I; subst; destruct W; split; simpl; auto.
    intros j [<-|[]]; auto.
  - inversion I; subst; destruct W; split; simpl; auto.
    intros j [<-|[]]; auto.
  - subst u; apply E.
  - inversion I; subst; split; simpl; auto. intros j J; contradiction.
  - destruct W as [A Wb].
    subst u; destruct (IHa _ _ _ _ A E eq_refl) as [AA AS].
    destruct (IHb _ _ _ _ Wb E eq_refl) as [BA BS].
    split; [apply ids_below_pair; auto|simpl; auto].
Qed.

(** Инстанцирование всегда имеет результат; указанная корректность терма
    для этого не нужна, свидетель — само значение функции. *)
Lemma instantiate_exists : forall {B} (t : term B) (env : environment B) n level,
    formula_term_wf n level t -> exists u, apply_bound_env env t = u.
Proof. intros; eexists; reflexivity. Qed.

(** Наблюдаемы логические переменные программных формул и используемых
    значений окружений контекста. *)
Definition context_support_in (d : context) observed :=
  Forall (fun c => List.incl (clause_logical_support (closure_clause c))
    observed /\ environment_support_in (closure_env c)
      (clause_binder_support (closure_clause c)) observed) d.
