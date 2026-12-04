From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Streams Substitution.Substitution
  Substitution.SubstitutionNormal Pure.PureSolution
  Pure.Uniform.PureUniformTransport Pure.Uniform.PureUniformCut.

(** * Помеченное исчисление для отслеживания происхождения rule

    Для обратного направления нужен вывод, отличающий перевод локального
    правила от обычной конъюнкции. Исчисление оставляет формулы чистыми,
    но хранит метку непосредственно на узле конъюнкции.
    При переводе обычной конъюнкции следует использовать [false], а для
    внешней конъюнкции перевода [GRule] — [true].

    Ранг измеряет максимальное число отмеченных узлов на пути выбранного
    взаимного прямого и обратного вывода. В отличие от числа конструкций
    в секвенции, он учитывает выбранные ветви доказательства; в отличие
    от обычной высоты, служебные кванторы сами его не увеличивают. Стирание
    возвращает чистый вывод той же высоты, а подъём ограниченного чистого
    вывода выбирает некоторый ранг для заранее заданных меток. Ни стирание,
    ни подъём не говорят, какие ответы выдаст поиск. Для связи с ним
    индексированный протокол должен дать меньший вывод выбранного
    запроса и меньший вывод продолжения при фактическом уточнении. *)

(** ** Помеченные формулы, стирание и подстановка *)

(** Полный чистый синтаксис целей и программных формул с метками узлов
    конъюнкции целей. Метки внутри программных формул тоже сохраняются. *)
Inductive marked_goal : Type -> Type :=
| MGAtom : forall {B}, nat -> term B -> marked_goal B
| MGEq : forall {B}, term B -> term B -> marked_goal B
| MGTrue : forall {B}, marked_goal B
| MGFalse : forall {B}, marked_goal B
| MGAnd : forall {B}, bool -> marked_goal B -> marked_goal B -> marked_goal B
| MGOr : forall {B}, marked_goal B -> marked_goal B -> marked_goal B
| MGExists : forall {B}, marked_goal (option B) -> marked_goal B
| MGForall : forall {B}, marked_goal (option B) -> marked_goal B
| MGImplies : forall {B}, marked_clause B -> marked_goal B -> marked_goal B
with marked_clause : Type -> Type :=
| MDAtom : forall {B}, nat -> term B -> marked_clause B
| MDImplies : forall {B}, marked_goal B -> nat -> term B -> marked_clause B
| MDForall : forall {B}, marked_clause (option B) -> marked_clause B
| MDAnd : forall {B}, marked_clause B -> marked_clause B -> marked_clause B.

(** Стирание удаляет только метки, сохраняя связующие и все термы. *)
Fixpoint erase_goal {B} (g : marked_goal B) : goal B :=
  match g with
  | MGAtom p t => GAtom p t
  | MGEq a b => GEq a b
  | MGTrue => GTrue
  | MGFalse => GFalse
  | MGAnd _ a b => GAnd (erase_goal a) (erase_goal b)
  | MGOr a b => GOr (erase_goal a) (erase_goal b)
  | MGExists a => GExists (erase_goal a)
  | MGForall a => GForall (erase_goal a)
  | MGImplies d a => GImplies (erase_clause d) (erase_goal a)
  end
with erase_clause {B} (d : marked_clause B) : clause B :=
  match d with
  | MDAtom p t => DAtom p t
  | MDImplies g p t => DImplies (erase_goal g) p t
  | MDForall a => DForall (erase_clause a)
  | MDAnd a b => DAnd (erase_clause a) (erase_clause b)
  end.

(** Подстановка свободных логических переменных не меняет ни одной метки,
    в том числе под связующими и внутри программных формул. *)
Fixpoint marked_solution_goal {B} (rho : variable -> runtime_term)
    (g : marked_goal B) : marked_goal B :=
  match g with
  | MGAtom p t => MGAtom p (solution_term rho t)
  | MGEq a b => MGEq (solution_term rho a) (solution_term rho b)
  | MGTrue => MGTrue
  | MGFalse => MGFalse
  | MGAnd tag a b =>
      MGAnd tag (marked_solution_goal rho a) (marked_solution_goal rho b)
  | MGOr a b => MGOr (marked_solution_goal rho a) (marked_solution_goal rho b)
  | MGExists a => MGExists (marked_solution_goal rho a)
  | MGForall a => MGForall (marked_solution_goal rho a)
  | MGImplies d a =>
      MGImplies (marked_solution_clause rho d) (marked_solution_goal rho a)
  end
with marked_solution_clause {B} (rho : variable -> runtime_term)
    (d : marked_clause B) : marked_clause B :=
  match d with
  | MDAtom p t => MDAtom p (solution_term rho t)
  | MDImplies g p t => MDImplies (marked_solution_goal rho g) p
      (solution_term rho t)
  | MDForall a => MDForall (marked_solution_clause rho a)
  | MDAnd a b => MDAnd (marked_solution_clause rho a)
      (marked_solution_clause rho b)
  end.

(** Совместная индукция по двум категориям помеченных формул. *)
Scheme marked_goal_ind' := Induction for marked_goal Sort Prop
with marked_clause_ind' := Induction for marked_clause Sort Prop.
(** Объединённая схема для взаимных преобразований. *)
Combined Scheme marked_formula_ind from marked_goal_ind', marked_clause_ind'.

(** Подстановка коммутирует со стиранием без дополнительных аксиом. *)
Lemma erase_marked_solution :
  (forall B (g : marked_goal B) rho,
    erase_goal (marked_solution_goal rho g) = solution_goal rho (erase_goal g)) /\
  (forall B (d : marked_clause B) rho,
    erase_clause (marked_solution_clause rho d) =
      solution_clause rho (erase_clause d)).
Proof.
  apply marked_formula_ind; simpl; intros; try reflexivity;
    repeat match goal with
    | H : forall rho, _ = _ |- _ => rewrite H
    end; reflexivity.
Qed.

(** ** Помеченные контексты и поточечное согласование окружений *)

(** Замыкание хранит помеченную формулу вместе с её окружением. *)
Record marked_closure := {
  marked_binders : Type;
  marked_body : marked_clause marked_binders;
  marked_env : environment marked_binders
}.

(** Стирание замыкания не сравнивает и не перестраивает окружение. *)
Definition erase_closure (c : marked_closure) : closure :=
  {| closure_binders := marked_binders c;
     closure_clause := erase_clause (marked_body c);
     closure_env := marked_env c |}.

(** Контекст хранит именно вхождения помеченных замыканий. *)
Definition marked_context := list marked_closure.

(** Соответствующие замыкания содержат буквально одну и ту же помеченную
    формулу, а их окружения совпадают поточечно. *)
Inductive marked_closure_pointwise : marked_closure -> marked_closure -> Prop :=
| marked_closure_pointwise_intro : forall B (c : marked_clause B)
    (e e' : environment B),
    (forall x, e x = e' x) ->
    marked_closure_pointwise
      {| marked_binders := B; marked_body := c; marked_env := e |}
      {| marked_binders := B; marked_body := c; marked_env := e' |}.

(** Каждый элемент каждого контекста представлен в другом замыканием с теми
    же внутренними метками. Отношение использует принадлежность [In], а не
    биекцию позиций, поэтому порядок и кратность не сравниваются. *)
Definition marked_context_pointwise (d d' : marked_context) : Prop :=
  (forall c, In c d -> exists c', In c' d' /\ marked_closure_pointwise c c') /\
  (forall c', In c' d' -> exists c, In c d /\ marked_closure_pointwise c c').

(** Поточечное совпадение замыканий симметрично; полное окружение
    сравнивается по аргументам, без равенства функций. *)
Lemma marked_closure_pointwise_sym :
    forall a b, marked_closure_pointwise a b -> marked_closure_pointwise b a.
Proof.
  intros a b R. destruct R. constructor. intros x. symmetry. apply H.
Qed.

(** Поточечное соответствие контекстов симметрично без равенства функций. *)
Lemma marked_context_pointwise_sym : forall a b,
  marked_context_pointwise a b -> marked_context_pointwise b a.
Proof.
  intros a b [Forward Back]. split; intros c InC.
  - destruct (Back c InC) as [d [InD Rel]]. exists d. split; [exact InD|].
    destruct Rel. constructor. intros x. symmetry. auto.
  - destruct (Forward c InC) as [d [InD Rel]]. exists d. split; [exact InD|].
    destruct Rel. constructor. intros x. symmetry. auto.
Qed.

(** Поточечное соответствие кадров и хвостов сохраняется при добавлении
    ближайшего кадра к обоим контекстам. *)
Lemma marked_context_pointwise_cons : forall a b xs ys,
  marked_closure_pointwise a b ->
  marked_context_pointwise xs ys ->
  marked_context_pointwise (a :: xs) (b :: ys).
Proof.
  intros a b xs ys Frame [Forward Back]. split; intros c [<-|InC].
  - exists b. split; [now left|exact Frame].
  - destruct (Forward c InC) as [d [D Rel]].
    exists d. split; [now right|exact Rel].
  - exists a. split; [now left|exact Frame].
  - destruct (Back c InC) as [d [D Rel]].
    exists d. split; [now right|exact Rel].
Qed.

(** Соответствие замыканий сохраняется при конкатенации двух контекстов. *)
Lemma marked_context_pointwise_app : forall a a' b b',
  marked_context_pointwise a a' ->
  marked_context_pointwise b b' ->
  marked_context_pointwise (a ++ b) (a' ++ b').
Proof.
  intros a a' b b' [AF AB] [BF BB].
  split; intros c Member; apply in_app_or in Member as [M|M].
  - destruct (AF c M) as [d [D R]].
    exists d. split; [apply in_or_app; now left|exact R].
  - destruct (BF c M) as [d [D R]].
    exists d. split; [apply in_or_app; now right|exact R].
  - destruct (AB c M) as [d [D R]].
    exists d. split; [apply in_or_app; now left|exact R].
  - destruct (BB c M) as [d [D R]].
    exists d. split; [apply in_or_app; now right|exact R].
Qed.

(** Всякий помеченный контекст поточечно соответствует самому себе:
    в частности, одинаковые стёртые замыкания не смешивают метки. *)
Lemma marked_context_pointwise_refl : forall d, marked_context_pointwise d d.
Proof.
  intros d. split; intros c I; exists c; split; [exact I| |exact I|].
  all: destruct c as [B body env]; constructor; reflexivity.
Qed.

(** Стирание контекста сохраняет порядок и кратность вхождений. *)
Definition erase_context (ctx : marked_context) : context :=
  map erase_closure ctx.

(** Каждое вхождение стёртого замыкания имеет представителя в исходном
    помеченном контексте, даже если другие представители стираются так же. *)
Lemma erase_context_member : forall ctx c,
  In c (erase_context ctx) ->
  exists mc, In mc ctx /\ erase_closure mc = c.
Proof.
  intros ctx c H. apply in_map_iff in H.
  destruct H as [mc [E I]]. exists mc. auto.
Qed.

(** Каждое конкретное помеченное вхождение остаётся в стёртом контексте. *)
Lemma erase_context_member_forward : forall ctx mc,
  In mc ctx -> In (erase_closure mc) (erase_context ctx).
Proof.
  intros ctx mc H. apply in_map. exact H.
Qed.

(** ** Прямой и обратный выводы с рангом *)

(** Ранг узла конъюнкции равен максимуму рангов ветвей; только метка
    происхождения от [GRule] добавляет единицу. *)
Definition conjunction_rank (tag : bool) (left right : nat) : nat :=
  if tag then S (Nat.max left right) else Nat.max left right.

(** Взаимные прямой и обратный выводы сохраняют ограничение высоты исходного
    отношения. Ранг вычисляется по реальным ветвям: обратный вывод продолжает
    тот же путь, а не начинает новый подсчёт. *)
Inductive ranked_uniform : nat -> nat -> nat -> nat -> marked_context ->
    forall B, environment B -> marked_goal B -> Prop :=
| RU_true : forall h n l d B (e : environment B),
    ranked_uniform h 0 n l d B e MGTrue
| RU_eq : forall h n l d B (e : environment B) a b,
    apply_bound_env e a = apply_bound_env e b ->
    ranked_uniform h 0 n l d B e (MGEq a b)
| RU_and : forall h r s n l d B (e : environment B) tag a b,
    ranked_uniform h r n l d B e a ->
    ranked_uniform h s n l d B e b ->
    ranked_uniform (S h) (conjunction_rank tag r s) n l d B e
      (MGAnd tag a b)
| RU_or_l : forall h r n l d B (e : environment B) a b,
    ranked_uniform h r n l d B e a ->
    ranked_uniform (S h) r n l d B e (MGOr a b)
| RU_or_r : forall h r n l d B (e : environment B) a b,
    ranked_uniform h r n l d B e b ->
    ranked_uniform (S h) r n l d B e (MGOr a b)
| RU_exists : forall h r n l d B (e : environment B) g t,
    forall (p : runtime_term_wf n l t),
    ranked_uniform h r n l d (option B) (extend_environment t e) g ->
    ranked_uniform (S h) r n l d B e (MGExists g)
| RU_forall : forall h r n l d B (e : environment B) g,
    context_wf n l (erase_context d) -> environment_wf n l e ->
    goal_wf n l (GForall (erase_goal g)) ->
    ranked_uniform h r (S n) (S l) d (option B)
      (extend_environment (EVar (n, S l)) e) g ->
    ranked_uniform (S h) r n l d B e (MGForall g)
| RU_implies : forall h r n l d B (e : environment B) c g,
    ranked_uniform h r n l
      ({| marked_binders := B; marked_body := c; marked_env := e |} :: d)
      B e g ->
    ranked_uniform (S h) r n l d B e (MGImplies c g)
| RU_atom : forall h r n l d B (e : environment B) p t c,
    In c d ->
    ranked_uniform_back h r n l d (marked_binders c) (marked_env c)
      (marked_body c) p (apply_bound_env e t) ->
    ranked_uniform (S h) r n l d B e (MGAtom p t)
with ranked_uniform_back : nat -> nat -> nat -> nat -> marked_context ->
    forall B, environment B -> marked_clause B -> nat -> runtime_term -> Prop :=
| RUB_fact : forall h n l d B (e : environment B) p head t,
    apply_bound_env e head = t ->
    ranked_uniform_back h 0 n l d B e (MDAtom p head) p t
| RUB_rule : forall h r n l d B (e : environment B) g p head t,
    apply_bound_env e head = t -> ranked_uniform h r n l d B e g ->
    ranked_uniform_back (S h) r n l d B e (MDImplies g p head) p t
| RUB_and_l : forall h r n l d B (e : environment B) a b p t,
    ranked_uniform_back h r n l d B e a p t ->
    ranked_uniform_back (S h) r n l d B e (MDAnd a b) p t
| RUB_and_r : forall h r n l d B (e : environment B) a b p t,
    ranked_uniform_back h r n l d B e b p t ->
    ranked_uniform_back (S h) r n l d B e (MDAnd a b) p t
| RUB_forall : forall h r n l d B (e : environment B) c p t witness,
    forall (p0 : runtime_term_wf n l witness),
    ranked_uniform_back h r n l d (option B)
      (extend_environment witness e) c p t ->
    ranked_uniform_back (S h) r n l d B e (MDForall c) p t.

(** Совместная схема охватывает переходы между прямым и обратным выводами. *)
Scheme ranked_uniform_ind' := Induction for ranked_uniform Sort Prop
with ranked_uniform_back_ind' := Induction for ranked_uniform_back Sort Prop.
(** Объединённая схема сохраняет обе индукционные гипотезы. *)
Combined Scheme ranked_uniform_mutind from ranked_uniform_ind',
  ranked_uniform_back_ind'.

(** ** Стирание и подъём ограниченного вывода *)

(** Стирание ранга и меток даёт исходный ограниченный вывод той же высоты. *)
Theorem ranked_uniform_erase :
  (forall h r n l d B (e : environment B) g,
    ranked_uniform h r n l d B e g ->
    bounded_uniform h n l (erase_context d) B e (erase_goal g)) /\
  (forall h r n l d B (e : environment B) c p t,
    ranked_uniform_back h r n l d B e c p t ->
    bounded_uniform_back h n l (erase_context d) B e
      (erase_clause c) p t).
Proof.
  apply ranked_uniform_mutind; simpl; intros;
    eauto using bounded_uniform, bounded_uniform_back,
      erase_context_member_forward.
Qed.

(** Любой ограниченный вывод поднимается над заранее заданными помеченными
    формулами и контекстом при указанных равенствах стирания. Индукция по
    выводу выбирает представителя каждого используемого замыкания и строит
    ранг внутри [Prop]; одинаковые стёртые замыкания не отождествляют их
    метки. *)
Theorem bounded_uniform_marked_lift :
  (forall h n l d B (e : environment B) g,
    bounded_uniform h n l d B e g ->
    forall md (mg : marked_goal B),
      erase_context md = d -> erase_goal mg = g ->
      exists r, ranked_uniform h r n l md B e mg) /\
  (forall h n l d B (e : environment B) c p t,
    bounded_uniform_back h n l d B e c p t ->
    forall md (mc : marked_clause B),
      erase_context md = d -> erase_clause mc = c ->
      exists r, ranked_uniform_back h r n l md B e mc p t).
Proof.
  apply bounded_uniform_mutind; intros.
  - destruct mg; simpl in H0; try discriminate. exists 0. constructor.
  - destruct mg; simpl in H0; try discriminate. inversion H0; subst.
    exists 0. constructor.
    pose proof (f_equal
      (fun g : goal B => match g with GEq x _ => x | _ => Cst 0 end)
      H0) as E1.
    pose proof (f_equal
      (fun g : goal B => match g with GEq _ y => y | _ => Cst 0 end)
      H0) as E2.
    cbn in E1, E2. subst. exact e0.
  - destruct mg; simpl in H2; try discriminate.
    pose proof (f_equal
      (fun g : goal B => match g with GAnd x _ => x | _ => GTrue end)
      H2) as E1.
    pose proof (f_equal
      (fun g : goal B => match g with GAnd _ y => y | _ => GTrue end)
      H2) as E2.
    cbn in E1, E2.
    destruct (H md mg1 H1 E1) as [r1 R1].
    destruct (H0 md mg2 H1 E2) as [r2 R2].
    exists (conjunction_rank b2 r1 r2). now apply RU_and.
  - destruct mg; simpl in H1; try discriminate.
    pose proof (f_equal
      (fun g : goal B => match g with GOr x _ => x | _ => GTrue end)
      H1) as E.
    cbn in E. destruct (H md mg1 H0 E) as [r R].
    exists r. now apply RU_or_l.
  - destruct mg; simpl in H1; try discriminate.
    pose proof (f_equal
      (fun g : goal B => match g with GOr _ x => x | _ => GTrue end)
      H1) as E.
    cbn in E. destruct (H md mg2 H0 E) as [r R].
    exists r. now apply RU_or_r.
  - destruct mg; simpl in H1; try discriminate.
    pose proof (f_equal
      (fun g : goal B => match g with GExists x => x | _ => GTrue end)
      H1) as E.
    cbn in E. destruct (H md mg H0 E) as [r R].
    exists r. eapply RU_exists; eauto.
  - destruct mg; simpl in H1; try discriminate.
    pose proof (f_equal
      (fun g : goal B => match g with GForall x => x | _ => GTrue end)
      H1) as E.
    cbn in E. destruct (H md mg H0 E) as [r R].
    exists r. apply RU_forall; try assumption.
    + now rewrite H0.
    + now rewrite E.
  - destruct mg; simpl in H1; try discriminate.
    pose proof (f_equal
      (fun g : goal B =>
        match g with GImplies x _ => x | _ => DAtom 0 (Cst 0) end)
      H1) as E1.
    pose proof (f_equal
      (fun g : goal B => match g with GImplies _ x => x | _ => GTrue end)
      H1) as E2.
    cbn in E1, E2.
    assert (EC : erase_context
      ({| marked_binders := B; marked_body := m; marked_env := e |} :: md) =
      {| closure_binders := B; closure_clause := c; closure_env := e |} :: d).
    { unfold erase_context, erase_closure in *. simpl. now rewrite E1, H0. }
    destruct (H _ mg EC E2) as [r R]. exists r. now apply RU_implies.
  - destruct mg; simpl in H1; try discriminate.
    pose proof (f_equal
      (fun g : goal B => match g with GAtom p _ => p | _ => 0 end)
      H1) as E1.
    pose proof (f_equal
      (fun g : goal B => match g with GAtom _ t => t | _ => Cst 0 end)
      H1) as E2.
    cbn in E1, E2. subst n0 t0.
    assert (IC : In c (erase_context md)) by (rewrite H0; exact i).
    destruct (erase_context_member _ _ IC) as [mc [IM EM]].
    subst c. cbn [erase_closure] in *.
    destruct (H md (marked_body mc) H0 eq_refl) as [r R].
    exists r. eapply RU_atom; eauto.
  - destruct mc; simpl in H0; try discriminate.
    pose proof (f_equal
      (fun c : clause B => match c with DAtom p _ => p | _ => 0 end)
      H0) as E1.
    pose proof (f_equal
      (fun c : clause B => match c with DAtom _ x => x | _ => Cst 0 end)
      H0) as E2.
    cbn in E1, E2. subst. exists 0. now apply RUB_fact.
  - destruct mc; simpl in H1; try discriminate.
    pose proof (f_equal
      (fun c : clause B => match c with DImplies x _ _ => x | _ => GTrue end)
      H1) as E1.
    pose proof (f_equal
      (fun c : clause B => match c with DImplies _ x _ => x | _ => 0 end)
      H1) as E2.
    pose proof (f_equal
      (fun c : clause B => match c with DImplies _ _ x => x | _ => Cst 0 end)
      H1) as E3.
    cbn in E1, E2, E3. subst n0 t0.
    destruct (H md m H0 E1) as [r R]. exists r. now apply RUB_rule.
  - destruct mc; simpl in H1; try discriminate.
    pose proof (f_equal
      (fun c : clause B =>
        match c with DAnd x _ => x | _ => DAtom 0 (Cst 0) end)
      H1) as E.
    cbn in E. destruct (H md mc1 H0 E) as [r R].
    exists r. now apply RUB_and_l.
  - destruct mc; simpl in H1; try discriminate.
    pose proof (f_equal
      (fun c : clause B =>
        match c with DAnd _ x => x | _ => DAtom 0 (Cst 0) end)
      H1) as E.
    cbn in E. destruct (H md mc2 H0 E) as [r R].
    exists r. now apply RUB_and_r.
  - destruct mc; simpl in H1; try discriminate.
    pose proof (f_equal
      (fun c : clause B =>
        match c with DForall x => x | _ => DAtom 0 (Cst 0) end)
      H1) as E.
    cbn in E. destruct (H md mc H0 E) as [r R].
    exists r. eapply RUB_forall; eauto.
Qed.

(** ** Разбор и построение помеченного корня [GRule] *)

(** Зависимый наблюдатель сохраняет общий тип окружения при разборе цели. *)
Definition ranked_root_view h r n l d B (e : environment B)
    (g : marked_goal B) : Prop :=
  (match g in marked_goal X return environment X -> Prop with
   | MGAnd true q b => fun env =>
       exists h' rq rk, h = S h' /\ r = S (Nat.max rq rk) /\
         rq < r /\ rk < r /\
         ranked_uniform h' rq n l d _ env q /\
         ranked_uniform h' rk n l d _ env b
   | _ => fun _ => True
   end) e.

(** Наблюдатель выводится разбором конструктора без равенства зависимых пар:
    обе оценки строгости следуют из свойств максимума. *)
Lemma ranked_root_view_valid : forall h r n l d B (e : environment B) g,
  ranked_uniform h r n l d B e g -> ranked_root_view h r n l d B e g.
Proof.
  intros h r n l d B e g H. destruct H; cbn [ranked_root_view]; try exact I.
  destruct tag; cbn [ranked_root_view conjunction_rank]; try exact I.
  exists h, r, s. repeat split; auto.
  - pose proof (Nat.le_max_l r s). lia.
  - pose proof (Nat.le_max_r r s). lia.
Qed.

(** Внешняя помеченная конъюнкция имеет две непосредственные ветви,
    каждая строго меньшего ранга; правая ветвь содержит импликацию целиком. *)
Lemma ranked_tagged_root : forall h r n l d B (e : environment B) q law k,
  ranked_uniform h r n l d B e (MGAnd true q (MGImplies law k)) ->
  exists h' rq rk, h = S h' /\ r = S (Nat.max rq rk) /\
    rq < r /\ rk < r /\
    ranked_uniform h' rq n l d B e q /\
    ranked_uniform h' rk n l d B e (MGImplies law k).
Proof.
  intros. exact (ranked_root_view_valid _ _ _ _ _ _ _ _ H).
Qed.

(** Наблюдатель импликации сохраняет тип окружения и добавленное замыкание. *)
Definition ranked_implies_view h r n l d B (e : environment B)
    (g : marked_goal B) : Prop :=
  (match g in marked_goal X return environment X -> Prop with
   | MGImplies c k => fun env =>
       exists h', h = S h' /\
         ranked_uniform h' r n l
           ({| marked_binders := _; marked_body := c; marked_env := env |} :: d)
           _ env k
   | _ => fun _ => True
   end) e.

(** Непосредственная посылка импликации имеет меньшую высоту и тот же ранг. *)
Lemma ranked_implies_view_valid : forall h r n l d B (e : environment B) g,
  ranked_uniform h r n l d B e g -> ranked_implies_view h r n l d B e g.
Proof.
  intros h r n l d B e g H. destruct H; cbn [ranked_implies_view];
    try exact I. eauto.
Qed.

(** Полное наблюдение rule-корня выделяет запрос и продолжение под законом:
    их ранги строго меньше ранга родителя, а высота продолжения меньше на два. *)
Lemma ranked_rule_observation : forall h r n l d B (e : environment B)
    q law k,
  ranked_uniform h r n l d B e (MGAnd true q (MGImplies law k)) ->
  exists hc rq rk, h = S (S hc) /\ r = S (Nat.max rq rk) /\
    rq < r /\ rk < r /\
    ranked_uniform (S hc) rq n l d B e q /\
    ranked_uniform hc rk n l
      ({| marked_binders := B; marked_body := law; marked_env := e |} :: d)
      B e k.
Proof.
  intros h r n l d B e q law k H.
  destruct (ranked_tagged_root _ _ _ _ _ _ _ _ _ _ H)
    as [h' [rq [rk [Hh [Hr [L [R [Q K]]]]]]]].
  pose proof (ranked_implies_view_valid _ _ _ _ _ _ _ _ K) as V.
  cbn [ranked_implies_view] in V.
  destruct V as [hc [E K']]. subst h' h.
  exists hc, rq, rk. repeat split; assumption || reflexivity.
Qed.

(** Построение корня [GRule] добавляет ровно одну метку: правая ветвь
    сначала добавляет закон в контекст, а её импликация не увеличивает ранг. *)
Lemma ranked_rule_construct : forall h rq rk n l d B (e : environment B)
    q law k,
  ranked_uniform (S h) rq n l d B e q ->
  ranked_uniform h rk n l
    ({| marked_binders := B; marked_body := law; marked_env := e |} :: d)
    B e k ->
  ranked_uniform (S (S h)) (S (Nat.max rq rk)) n l d B e
    (MGAnd true q (MGImplies law k)) /\
  rq < S (Nat.max rq rk) /\ rk < S (Nat.max rq rk).
Proof.
  intros. split.
  - change (ranked_uniform (S (S h)) (conjunction_rank true rq rk)
      n l d B e (MGAnd true q (MGImplies law k))).
    apply RU_and; [assumption|]. now apply RU_implies.
  - pose proof (Nat.le_max_l rq rk).
    pose proof (Nat.le_max_r rq rk). lia.
Qed.

(** ** Коммутация подстановки со стиранием контекста *)

(** Подстановка в замыкании сохраняет помеченную структуру и применяет
    то же решение к окружению. *)
Definition marked_solution_closure (rho : variable -> runtime_term)
    (c : marked_closure) : marked_closure :=
  {| marked_binders := marked_binders c;
     marked_body := marked_solution_clause rho (marked_body c);
     marked_env := solution_environment rho (marked_env c) |}.

(** Контекст подстановки сохраняет порядок и конкретные вхождения. *)
Definition marked_solution_context (rho : variable -> runtime_term)
    (ctx : marked_context) : marked_context :=
  map (marked_solution_closure rho) ctx.

(** Стирание замыкания и подстановка коммутируют буквально; равенство
    окружений здесь рефлексивно и экстенсиональность не требуется. *)
Lemma erase_solution_closure : forall rho c,
  erase_closure (marked_solution_closure rho c) =
  solution_closure rho (erase_closure c).
Proof.
  intros rho [B d e].
  unfold erase_closure, marked_solution_closure, solution_closure. simpl.
  rewrite (proj2 erase_marked_solution B d rho). reflexivity.
Qed.

(** То же свойство для произвольного контекста и произвольного решения. *)
Lemma erase_solution_context : forall rho ctx,
  erase_context (marked_solution_context rho ctx) =
  solution_context rho (erase_context ctx).
Proof.
  intros rho ctx. unfold erase_context, marked_solution_context,
    solution_context. rewrite !map_map. apply map_ext.
  intros c. apply erase_solution_closure.
Qed.

(** * Наблюдатели помеченного вывода

    Разбор последнего правила раскрывает подвыводы и их индексы.
    Для всеобщей цели также сохраняется корректность, необходимая
    для согласования свежего eigen-имени с операционным шагом. *)

(** ** Равенство и разбор связок прямого вывода *)

(** Наблюдатель равенства извлекает равенство раскрытых термов, не
    зависящее от программного контекста. *)
Definition ranked_eq_view {B} (env : environment B) (g : marked_goal B)
    : Prop :=
  (match g in marked_goal C return environment C -> Prop with
  | MGEq a b => fun e => apply_bound_env e a = apply_bound_env e b
  | _ => fun _ => True
  end) env.

(** Наблюдатель равенства корректен для рангового вывода. *)
Lemma ranked_eq_view_valid : forall h r n l ctx B env g,
    ranked_uniform h r n l ctx B env g -> ranked_eq_view env g.
Proof. intros h r n l ctx B env g D. destruct D; simpl; auto. Qed.

(** Ранг корня равенства всегда равен нулю. *)
Definition ranked_eq_rank {B} (r : nat) (g : marked_goal B) : Prop :=
  match g with MGEq _ _ => r = 0 | _ => True end.

(** Нулевой ранг извлекается без зависимого уничтожения равенств. *)
Lemma ranked_eq_rank_valid : forall h r n l ctx B env g,
    ranked_uniform h r n l ctx B env g -> ranked_eq_rank r g.
Proof. intros h r n l ctx B env g D. destruct D; simpl; auto. Qed.

(** Равенство переносится в любой контекст с теми же высотой и рангом. *)
Lemma ranked_eq_replay :
    forall h r n l source target B (env : environment B) a b,
    ranked_uniform h r n l source B env (MGEq a b) ->
    ranked_uniform h r n l target B env (MGEq a b).
Proof.
  intros h r n l source target B env a b D.
  pose proof (ranked_eq_view_valid h r n l source B env (MGEq a b) D) as E.
  pose proof (ranked_eq_rank_valid h r n l source B env (MGEq a b) D) as R.
  simpl in E, R. subst r. now apply RU_eq.
Qed.

(** Наблюдение дизъюнкции сохраняет ранг выбранной ветви и строго уменьшает
    высоту; зависимый тип окружения не сравнивается через равенство пар. *)
Definition ranked_or_view h rank n l ctx B (env : environment B)
    (g : marked_goal B) : Prop :=
  (match g in marked_goal X return environment X -> Prop with
   | MGOr a b => fun e =>
       exists h', h = S h' /\
         (ranked_uniform h' rank n l ctx _ e a \/
          ranked_uniform h' rank n l ctx _ e b)
   | _ => fun _ => True
   end) env.

(** Корректность наблюдателя следует разбором конструктора рангового вывода. *)
Lemma ranked_or_view_valid : forall h rank n l ctx B
    (env : environment B) g,
  ranked_uniform h rank n l ctx B env g ->
  ranked_or_view h rank n l ctx B env g.
Proof.
  intros h rank n l ctx B env g U. destruct U; cbn [ranked_or_view];
    try exact I; eauto.
Qed.

(** Наблюдатель произвольной помеченной конъюнкции выделяет обе ветви с
    общей меньшей высотой и точной формулой ранга. *)
Definition ranked_tagged_and_view h r n l ctx B (env : environment B)
    (g : marked_goal B) : Prop :=
  (match g in marked_goal C return environment C -> Prop with
  | MGAnd tag a b => fun e =>
      exists hb ra rb, h = S hb /\ r = conjunction_rank tag ra rb /\
        ranked_uniform hb ra n l ctx _ e a /\
        ranked_uniform hb rb n l ctx _ e b
  | _ => fun _ => True
  end) env.

(** Наблюдатель конъюнкции работает как для служебной метки, так и для
    пометки [rule], не ослабляя получаемую оценку ранга. *)
Lemma ranked_tagged_and_view_valid : forall h r n l ctx B env g,
    ranked_uniform h r n l ctx B env g ->
    ranked_tagged_and_view h r n l ctx B env g.
Proof.
  intros h r n l ctx B env g D. destruct D; simpl; try exact I.
  exists h, r, s. auto.
Qed.

(** Обычная непомеченная конъюнкция разделяет ранг на максимум рангов двух
    ветвей, не прибавляя единицу. *)
Definition ranked_and_view h rank n l ctx B (env : environment B)
    (g : marked_goal B) : Prop :=
  (match g in marked_goal X return environment X -> Prop with
   | MGAnd false a b => fun e =>
       exists h' ra rb, h = S h' /\ rank = Nat.max ra rb /\
         ranked_uniform h' ra n l ctx _ e a /\
         ranked_uniform h' rb n l ctx _ e b
   | _ => fun _ => True
   end) env.

(** Наблюдатель не использует ни аксиому зависимых пар, ни равенство функций. *)
Lemma ranked_and_view_valid : forall h rank n l ctx B
    (env : environment B) g,
  ranked_uniform h rank n l ctx B env g ->
  ranked_and_view h rank n l ctx B env g.
Proof.
  intros h rank n l ctx B env g U.
  pose proof (ranked_tagged_and_view_valid h rank n l ctx B env g U) as V.
  destruct g as [B p t|B a b|B|B|B tag a b|B a b|B a|B a|B d a];
    try exact I.
  destruct tag; [exact I|exact V].
Qed.

(** Наблюдение существования предъявляет конкретный допустимый свидетель и
    подвывод с тем же рангом и меньшей высотой. *)
Definition ranked_exists_view h rank n l ctx B (env : environment B)
    (g : marked_goal B) : Prop :=
  (match g in marked_goal X return environment X -> Prop with
   | MGExists a => fun e =>
       exists h' witness, h = S h' /\ runtime_term_wf n l witness /\
         ranked_uniform h' rank n l ctx (option _) (extend_environment witness e) a
   | _ => fun _ => True
   end) env.

(** Наблюдатель существования извлекается непосредственно из правила вывода. *)
Lemma ranked_exists_view_valid : forall h rank n l ctx B
    (env : environment B) g,
  ranked_uniform h rank n l ctx B env g ->
  ranked_exists_view h rank n l ctx B env g.
Proof.
  intros h rank n l ctx B env g U. destruct U; cbn [ranked_exists_view];
    try exact I. eauto.
Qed.

(** ** Посылки обратного вывода и выбор программной формулы *)

(** Обратное правило предъявляет совпадение головы и вывод тела с тем же
    рангом и меньшей высотой. *)
Definition ranked_back_rule_view h rank n l ctx B (env : environment B)
    (c : marked_clause B) p t : Prop :=
  (match c in marked_clause X return environment X -> nat -> runtime_term -> Prop with
   | MDImplies g pred head => fun e p' target =>
       p' = pred /\ apply_bound_env e head = target /\
       exists h', h = S h' /\ ranked_uniform h' rank n l ctx _ e g
   | _ => fun _ _ _ => True
   end) env p t.

(** Наблюдатель обратного правила следует разбором его конструктора. *)
Lemma ranked_back_rule_view_valid : forall h rank n l ctx B
    (env : environment B) c p t,
  ranked_uniform_back h rank n l ctx B env c p t ->
  ranked_back_rule_view h rank n l ctx B env c p t.
Proof.
  intros h rank n l ctx B env c p t U. destruct U;
    cbn [ranked_back_rule_view]; try exact I. eauto.
Qed.

(** Наблюдение программной конъюнкции сохраняет выбранную ветвь и её ранг. *)
Definition ranked_back_and_view h rank n l ctx B (env : environment B)
    (c : marked_clause B) p t : Prop :=
  (match c in marked_clause X return environment X -> Prop with
   | MDAnd a b => fun e =>
       exists h', h = S h' /\
         (ranked_uniform_back h' rank n l ctx _ e a p t \/
          ranked_uniform_back h' rank n l ctx _ e b p t)
   | _ => fun _ => True
   end) env.

(** Две возможные ветви обратной конъюнкции разбираются без Eqdep. *)
Lemma ranked_back_and_view_valid : forall h rank n l ctx B
    (env : environment B) c p t,
  ranked_uniform_back h rank n l ctx B env c p t ->
  ranked_back_and_view h rank n l ctx B env c p t.
Proof.
  intros h rank n l ctx B env c p t U. destruct U;
    cbn [ranked_back_and_view]; try exact I; eauto.
Qed.

(** Наблюдение программного квантора предъявляет допустимый свидетель. *)
Definition ranked_back_forall_view h rank n l ctx B (env : environment B)
    (c : marked_clause B) p t : Prop :=
  (match c in marked_clause X return environment X -> Prop with
   | MDForall a => fun e =>
       exists h' witness, h = S h' /\ runtime_term_wf n l witness /\
         ranked_uniform_back h' rank n l ctx (option _)
           (extend_environment witness e) a p t
   | _ => fun _ => True
   end) env.

(** Наблюдатель программного квантора сохраняет точный ранг. *)
Lemma ranked_back_forall_view_valid : forall h rank n l ctx B
    (env : environment B) c p t,
  ranked_uniform_back h rank n l ctx B env c p t ->
  ranked_back_forall_view h rank n l ctx B env c p t.
Proof.
  intros h rank n l ctx B env c p t U. destruct U;
    cbn [ranked_back_forall_view]; try exact I; eauto.
Qed.

(** Атом выбирает конкретное помеченное вхождение программы и продолжает
    обратный вывод с тем же рангом и меньшей высотой. *)
Definition ranked_atom_view h rank n l ctx B (env : environment B)
    (g : marked_goal B) : Prop :=
  (match g in marked_goal X return environment X -> Prop with
   | MGAtom p t => fun e =>
       exists h' c, h = S h' /\ In c ctx /\
         ranked_uniform_back h' rank n l ctx (marked_binders c)
           (marked_env c) (marked_body c) p (apply_bound_env e t)
   | _ => fun _ => True
   end) env.

(** Наблюдение атома сохраняет именно выбранное помеченное вхождение. *)
Lemma ranked_atom_view_valid : forall h rank n l ctx B
    (env : environment B) g,
  ranked_uniform h rank n l ctx B env g ->
  ranked_atom_view h rank n l ctx B env g.
Proof.
  intros h rank n l ctx B env g U. destruct U; cbn [ranked_atom_view];
    try exact I. eauto.
Qed.

(** Всеобщая цель предъявляет не только подвывод, но и локальную
    корректность источника, достаточную для обмена свежих eigen-имён. *)
Definition ranked_wide_forall_view h rank n l ctx B (env : environment B)
    (g : marked_goal B) : Prop :=
  (match g in marked_goal X return environment X -> Prop with
   | MGForall a => fun e =>
       context_wf n l (erase_context ctx) /\ environment_wf n l e /\
       goal_wf n l (erase_goal a) /\
       exists h', h = S h' /\
         ranked_uniform h' rank (S n) (S l) ctx (option _)
           (extend_environment (EVar (n, S l)) e) a
   | _ => fun _ => True
   end) env.

(** Корректность наблюдателя следует непосредственно из правила [forall]. *)
Lemma ranked_wide_forall_view_valid : forall h rank n l ctx B
    (env : environment B) g,
  ranked_uniform h rank n l ctx B env g ->
  ranked_wide_forall_view h rank n l ctx B env g.
Proof.
  intros h rank n l ctx B env g U. destruct U; cbn [ranked_wide_forall_view];
    try exact I.
  split; [exact H|]. split; [exact H0|]. split; [exact H1|].
  exists h. auto.
Qed.

(** У атомарной клаузы обратная цепочка раскрывает именно её голову. *)
Definition ranked_back_atom_view (h r n l : nat)
    (ctx : marked_context) B (env : environment B)
    (c : marked_clause B) p target : Prop :=
  (match c in marked_clause C return environment C -> Prop with
   | MDAtom q head => fun e => p = q /\ apply_bound_env e head = target
   | _ => fun _ => True
   end) env.

(** Наблюдение головы извлекается непосредственно из обратного вывода. *)
Lemma ranked_back_atom_view_valid :
    forall h r n l ctx B env c p target,
    ranked_uniform_back h r n l ctx B env c p target ->
    ranked_back_atom_view h r n l ctx B env c p target.
Proof. intros h r n l ctx B env c p target D; destruct D; simpl; auto. Qed.
