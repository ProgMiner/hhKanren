From Stdlib Require Import List Lia.
Import ListNotations.
Require Import Terms Pure.PureFormulas.

(** * Синтаксическая ground-подстановка и её свойства

    Для конструкции модели отделим логические переменные от
    eigen-переменных. Здесь ground означает отсутствие [LVar]: связанные
    переменные и eigen-переменные ещё могут присутствовать. Поэтому это
    условие не следует путать с замкнутостью формулы. Подстановка заменяет
    каждую логическую переменную одной константой и сохраняет связующие
    конструкции; ниже она служит техническим средством отражения. *)

(** Термы без свободных логических переменных; связанные и eigen-переменные
    разрешены. Это отдельное условие, не следующее из [formula_term_wf]. *)
Fixpoint herbrand_no_logical {B} (t : term B) : Prop :=
  match t with
  | LVar _ => False
  | Con a b => herbrand_no_logical a /\ herbrand_no_logical b
  | _ => True
  end.

(** Одновременная подстановка одной и той же константы вместо каждой
    логической переменной не затрагивает связанные и eigen-переменные. *)
Fixpoint herbrand_ground_term {B} (t : term B) : term B :=
  match t with
  | LVar _ => Cst 0
  | EVar x => EVar x
  | BVar x => BVar x
  | Cst c => Cst c
  | Con a b => Con (herbrand_ground_term a) (herbrand_ground_term b)
  end.

(** Подстановка действует под кванторами, оставляя тип связанных имён
    неизменным; одинаковая функция применяется ко всем вхождениям. *)
Fixpoint herbrand_ground_goal {B} (g : goal B) : goal B :=
  match g with
  | GAtom p t => GAtom p (herbrand_ground_term t)
  | GEq a b => GEq (herbrand_ground_term a) (herbrand_ground_term b)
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
  | DAtom p t => DAtom p (herbrand_ground_term t)
  | DImplies g p t => DImplies (herbrand_ground_goal g) p
                                 (herbrand_ground_term t)
  | DForall a => DForall (herbrand_ground_clause a)
  | DAnd a b => DAnd (herbrand_ground_clause a) (herbrand_ground_clause b)
  end.

(** Ground-окружение не содержит свободных логических имён ни в одном
    значении; тип связанных имён может быть произвольным. *)
Definition herbrand_ground_environment {B} (e : environment B) : Prop :=
  forall x, herbrand_no_logical (e x).

(** Подстановка не создаёт свободных логических имён. *)
Lemma herbrand_ground_no_logical : forall B (t : term B),
    herbrand_no_logical (herbrand_ground_term t).
Proof.
  intros B t; induction t; simpl; auto.
Qed.

(** Неподвижный относительно ground-подстановки терм не содержит
    свободных логических имён. *)
Lemma herbrand_ground_fixed_no_logical : forall B (t : term B),
    herbrand_ground_term t = t -> herbrand_no_logical t.
Proof.
  intros B t E. rewrite <- E. apply herbrand_ground_no_logical.
Qed.

(** Раскрытие связанных имён коммутирует с одновременной подстановкой:
    окружение также преобразуется поточечно. *)
Lemma herbrand_ground_instantiate : forall B (t : term B) e,
    instantiate (fun x => herbrand_ground_term (e x))
      (herbrand_ground_term t) = herbrand_ground_term (instantiate e t).
Proof.
  intros B t; induction t; intros e; simpl; try reflexivity.
  now rewrite IHt1, IHt2.
Qed.

(** Подстановка сохраняет ограничения идентификаторов и уровней свидетеля:
    логическое имя удаляется, а все остальные имена остаются прежними. *)
Lemma herbrand_ground_proof_term : forall t n l,
    proof_term n l t -> proof_term n l (herbrand_ground_term t).
Proof.
  induction t as [x|x|x|c|a IH b IH']; intros n l [I S]; simpl in *.
  - split; [unfold ids_below; simpl; intuition|constructor].
  - split; assumption.
  - destruct x.
  - split; assumption.
  - apply ids_below_pair in I as [A B]. destruct S as [C D].
    destruct (IH n l (conj A C)) as [A' C'].
    destruct (IH' n l (conj B D)) as [B' D'].
    split; [apply ids_below_pair; auto|simpl; auto].
Qed.

(** Термы с нулевой границей не содержат свободных логических имён и потому
    не меняются при подстановке; связанные имена по-прежнему разрешены. *)
Lemma herbrand_ground_closed_term : forall B (t : term B) l,
    formula_term_wf 0 l t -> herbrand_ground_term t = t.
Proof.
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
  forall x, e' x = herbrand_ground_term (e x).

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
    formula_term_wf n l t -> formula_term_wf n l (herbrand_ground_term t).
Proof.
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
    instantiate e' (herbrand_ground_term t) =
      herbrand_ground_term (instantiate e t).
Proof.
  intros B t; induction t; intros e e' E; simpl; try reflexivity.
  - apply E.
  - now rewrite (IHt1 e e' E), (IHt2 e e' E).
Qed.

(** * Ground-контексты эрбрановых миров *)

(** Ground-контекст состоит из замыканий с ground-программными формулами
    и окружениями. *)
Definition herbrand_ground_context (d : context) : Prop :=
  forall c, In c d ->
    herbrand_ground_clause (closure_clause c) = closure_clause c /\
    herbrand_ground_environment (closure_env c).
