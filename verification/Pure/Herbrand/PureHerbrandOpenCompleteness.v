From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Kripke Pure.PureFormulas Pure.PureSemantics
  Pure.Herbrand.PureHerbrandReflection.
Require Export Pure.Uniform.PureUniformTransport.

(** * Открытая семантическая полнота

    Семантика применяется ко всей преобразованной секвенции, а не только
    к цели. Совместное применение решения сохраняет разделяемые переменные
    цели, окружения и программных замыканий. Условие модели хранилища задано
    отдельно: хранилище участвует в поиске и в факторизации ответа.

    Сначала отражаем общезначимую ground-секвенцию в мире с её контекстом.
    Затем кодируем логические и eigen-переменные разными параметрами,
    применяем отражение и декодируем полученный вывод. Кодирование сохраняет
    общезначимость во всех моделях, а декодирование отдельно отслеживает
    свежие параметры под всеобщими кванторами. Это логическая полнота
    относительно равномерных выводов, а не утверждение о завершении поиска. *)

(** Общезначимость экземпляра открытой секвенции во всех моделях и оценках. *)
Definition open_solution_valid {B} (d : context) (e : environment B)
    (g : goal B) (rho : variable -> runtime_term) : Prop :=
  sequent_valid (solution_context rho d) (solution_environment rho e)
    (solution_goal rho g).

(** Строгая числовая граница конечного списка вычисляется без выбора. *)
Definition open_ids_bound (xs : list nat) : nat :=
  S (fold_right Nat.max 0 xs).

(** Каждый элемент списка строго меньше вычисленной границы. *)
Lemma open_ids_bound_member : forall xs x,
    In x xs -> x < open_ids_bound xs.
Proof.
  intros xs; induction xs as [|a xs IH]; intros x H; [contradiction|].
  unfold open_ids_bound in *. simpl in *. destruct H as [<-|H].
  - pose proof (Nat.le_max_l a (fold_right Nat.max 0 xs)); lia.
  - pose proof (Nat.le_max_r a (fold_right Nat.max 0 xs)).
    specialize (IH x H); lia.
Qed.

(** Граница покрывает все идентификаторы образов переменных заданного списка. *)
Definition open_solution_bound (xs : list variable)
    (rho : variable -> runtime_term) : nat :=
  open_ids_bound (flat_map (fun x => term_ids (rho x)) xs).

(** Конечный список даёт одну вычислимую границу для образов всех его
    переменных, без предположений о значениях решения вне этого списка. *)
Lemma open_solution_bound_correct : forall xs rho x,
    In x xs -> ids_below (open_solution_bound xs rho) (rho x).
Proof.
  intros xs rho x X i I. apply open_ids_bound_member.
  apply in_flat_map. exists x; auto.
Qed.

(** Корневая оценка буквально восстанавливает любой доступный ground-терм;
    это относится также к значениям лексических окружений. *)
Lemma open_herbrand_root_ground_eval : forall w t,
    herbrand_no_logical t -> proof_term (hw_bound w) (hw_level w) t ->
    herbrand_runtime
      (eval_runtime herbrand_model (herbrand_root_valuation w) t) = t.
Proof.
  intros w t G W.
  destruct (herbrand_no_logical_representable t G) as [h H].
  rewrite <- H in *. rewrite herbrand_root_eval_runtime; auto.
Qed.

(** Интерпретация ground-окружения в корневой оценке допустима в мире и
    согласована с этим окружением поточечно, без равенства функций. *)
Lemma open_herbrand_root_environment : forall B w (e : environment B),
    environment_wf (hw_bound w) (hw_level w) e ->
    herbrand_ground_environment e ->
    valuation_in herbrand_model w
      (environment_valuation herbrand_model (herbrand_root_valuation w) e) /\
    herbrand_valuation_matches w e
      (environment_valuation herbrand_model (herbrand_root_valuation w) e).
Proof.
  intros B w e W G. pose proof (herbrand_root_valuation_in w) as V.
  split.
  - destruct V as [L [E _]]. split; [exact L|]. split; [exact E|].
    intro b. change (domain herbrand_model w
      (eval_runtime herbrand_model (herbrand_root_valuation w) (e b))).
    apply eval_runtime_in_domain. exact (herbrand_root_valuation_in w).
  - split.
    + intros x X Y. apply herbrand_root_eigen_identity; assumption.
    + intro b. simpl. apply open_herbrand_root_ground_eval.
      * exact (G b).
      * exact (W b).
Qed.

(** Отражение общезначимой ground-секвенции с произвольным конечным
    контекстом: его замыкания истинны в каноническом мире, поскольку
    доступны для обратного вывода. *)
Theorem open_ground_sequent_reflection : forall B d (e : environment B)
    (g : goal B) n level,
    context_wf n level d -> herbrand_ground_context d ->
    environment_wf n level e -> herbrand_ground_environment e ->
    goal_wf n level g -> herbrand_ground_goal g = g ->
    sequent_valid d e g -> uniform n level d B e g.
Proof.
  intros B d e g n level DW DG EW EG GW GG Valid.
  set (w := {| hw_bound := n; hw_level := level; hw_context := d;
    hw_context_wf := DW; hw_context_ground := DG |}).
  set (r := herbrand_root_valuation w).
  assert (C : forces_context herbrand_model w r d).
  { apply Forall_forall. intros [C c env] InD.
    pose proof DW as W. apply Forall_forall with
      (x := {| closure_binders := C; closure_clause := c;
              closure_env := env |}) in W; [|exact InD].
    destruct W as [WE WC].
    destruct (DG _ InD) as [GC GE].
    destruct (open_herbrand_root_environment C w env WE GE) as [VI VM].
    unfold forces_closure, closure_valuation; simpl.
    eapply (proj2 herbrand_reflection_availability); eauto.
    eapply herbrand_member_available; exact InD. }
  destruct (open_herbrand_root_environment B w e EW EG) as [VI VM].
  change (uniform (hw_bound w) (hw_level w) (hw_context w) B e g).
  eapply (proj1 herbrand_reflection_availability B g w e
    (environment_valuation herbrand_model r e)); eauto.
  apply (Valid herbrand_model w r); auto using herbrand_root_valuation_in.
Qed.

(** Прямоугольник всех пар, доступных в исходной ограниченной секвенции.
    Это конечное расширение списка встречающихся переменных необходимо для корректности
    всех значений функционального окружения в правиле [forall]. *)
Definition open_variable_rectangle (n level : nat) : list variable :=
  flat_map (fun i => map (fun k => (i, k)) (seq 0 (S level))) (seq 0 n).

(** Перечисление покрывает каждую пару с допустимыми ID и уровнем. *)
Lemma open_variable_rectangle_member : forall n level x,
    fst x < n -> snd x <= level -> In x (open_variable_rectangle n level).
Proof.
  intros n level [i k] I K. cbn [fst snd] in I, K.
  unfold open_variable_rectangle.
  apply in_flat_map. exists i; split; [apply in_seq; lia|].
  apply in_map_iff. exists k; split; [reflexivity|apply in_seq; lia].
Qed.

(** Граница учитывает образы всех потенциально встречающихся исходных
    переменных, не перечисляя тип связанных имён. *)
Definition open_rectangle_bound n level rho :=
  Nat.max n (open_solution_bound (open_variable_rectangle n level) rho).

(** Для любой исходно допустимой пары её образ находится ниже границы. *)
Lemma open_rectangle_bound_image : forall n level rho x,
    fst x < n -> snd x <= level ->
    ids_below (open_rectangle_bound n level rho) (rho x).
Proof.
  intros n level rho x I L. eapply ids_below_mono.
  - unfold open_rectangle_bound. apply Nat.le_max_r.
  - apply open_solution_bound_correct. now apply open_variable_rectangle_member.
Qed.

(** Применение допустимого решения к ограниченному runtime-терму сохраняет
    уровень и ограничивается вычисленной границей прямоугольника. *)
Lemma open_rectangle_instance_wf : forall t n level rho,
    scoped_instance rho -> runtime_wf n level t ->
    runtime_wf (open_rectangle_bound n level rho) level (instance rho t).
Proof.
  intros t n level rho SC [Ids Scope]. split.
  - revert Ids Scope. induction t as [x|x|x|c|a IH b IH'];
      intros Ids Scope; simpl in *.
    + apply open_rectangle_bound_image; [|exact Scope].
      apply (Ids (fst x)); simpl; auto.
    + unfold ids_below in *. simpl in *. intros i [<-|[]].
      specialize (Ids (fst x) (or_introl eq_refl)).
      unfold open_rectangle_bound. pose proof (Nat.le_max_l n
        (open_solution_bound (open_variable_rectangle n level) rho)); lia.
    + destruct x.
    + unfold ids_below; simpl; intuition.
    + apply ids_below_pair in Ids as [A B0]. destruct Scope as [C D].
      apply ids_below_pair. split; auto.
  - now apply instance_scoped.
Qed.

(** После подстановки всё окружение, включая неиспользуемые значения,
    корректно без конечности типа связанных имён. *)
Lemma open_rectangle_solution_environment_wf : forall B (e : environment B)
    n level rho,
    scoped_instance rho -> environment_wf n level e ->
    environment_wf (open_rectangle_bound n level rho) level
      (solution_environment rho e).
Proof.
  intros B e n level rho SC W x. unfold solution_environment.
  now apply open_rectangle_instance_wf.
Qed.

(** Вложение runtime-терма в произвольный тип связанных имён сохраняет
    корректность идентификаторов и уровней. *)
Lemma open_lift_runtime_wf : forall B t n level,
    runtime_wf n level t -> formula_term_wf n level (@lift_runtime B t).
Proof.
  intros B t; induction t as [x|x|x|c|a IH b IH'];
    intros n level [I S]; simpl in *.
  - split; [apply (I (fst x)); simpl; auto|exact S].
  - split; [apply (I (fst x)); simpl; auto|exact S].
  - destruct x.
  - constructor.
  - apply ids_below_pair in I as [A B0]. destruct S as [C D].
    split; [exact (IH n level (conj A C))|exact (IH' n level (conj B0 D))].
Qed.

(** Подстановка сохраняет корректность любого терма формулы на расширенной
    границе, не меняя связанные и eigen-переменные. *)
Lemma open_rectangle_solution_term_wf : forall B (t : term B) n level rho,
    scoped_instance rho -> formula_term_wf n level t ->
    formula_term_wf (open_rectangle_bound n level rho) level
      (solution_term rho t).
Proof.
  intros B t; induction t as [x|x|x|c|a IH b IH'];
    intros n level rho SC W; simpl in *; try exact I.
  - apply open_lift_runtime_wf. split.
    + apply open_rectangle_bound_image; tauto.
    + eapply (scoped_term_mono (rho x) (snd x) level); [tauto|apply SC].
  - destruct W as [X L]. split; [|exact L].
    unfold open_rectangle_bound. pose proof (Nat.le_max_l n
      (open_solution_bound (open_variable_rectangle n level) rho)); lia.
  - destruct W as [A B0]. split; [apply IH|apply IH']; auto.
Qed.

(** Одновременная подстановка корректна во всей цели и программной формуле,
    в том числе под кванторами и локальными правилами. *)
Lemma open_rectangle_solution_formulas_wf :
  (forall B (g : goal B) n level rho,
    scoped_instance rho -> goal_wf n level g ->
    goal_wf (open_rectangle_bound n level rho) level (solution_goal rho g)) /\
  (forall B (c : clause B) n level rho,
    scoped_instance rho -> clause_wf n level c ->
    clause_wf (open_rectangle_bound n level rho) level
      (solution_clause rho c)).
Proof.
  apply formula_mutual_ind; simpl; intros;
    intuition eauto using open_rectangle_solution_term_wf.
Qed.

(** Весь контекст после применения решения корректен на общей границе;
    порядок и совместное использование переменных замыканий сохраняются. *)
Lemma open_rectangle_solution_context_wf : forall d n level rho,
    scoped_instance rho -> context_wf n level d ->
    context_wf (open_rectangle_bound n level rho) level
      (solution_context rho d).
Proof.
  intros d n level rho SC W. unfold solution_context, context_wf in *.
  apply Forall_forall. intros c InC. apply in_map_iff in InC.
  destruct InC as [[B p e] [<- InD]].
  apply Forall_forall with (x :=
    {| closure_binders := B; closure_clause := p; closure_env := e |}) in W;
    [|exact InD].
  destruct W as [E P]. unfold closure_wf, solution_closure; simpl in *.
  split; [eapply open_rectangle_solution_environment_wf|
    eapply (proj2 open_rectangle_solution_formulas_wf)]; eauto.
Qed.

(** Ground-кодирование двух пространств свободных имён eigen-переменными;
    функции выбираются отдельно, поэтому совпадения контролируются явно. *)
Fixpoint open_encode_term {B} (fl fe : variable -> variable) (t : term B)
    : term B :=
  match t with
  | LVar x => EVar (fl x)
  | EVar x => EVar (fe x)
  | BVar x => BVar x
  | Cst c => Cst c
  | Con a b => Con (open_encode_term fl fe a) (open_encode_term fl fe b)
  end.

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

(** Переоценка исходных свободных имён значениями соответствующих ground-имён;
    значения связанных имён при этом не меняются. *)
Definition open_decode_valuation (M : kripke_model) {B} fl fe
    (v : valuation M B) : valuation M B :=
  {| logical_value := fun x => eigen_value M v (fl x);
     eigen_value := fun x => eigen_value M v (fe x);
     bound_value := bound_value M v |}.

(** Допустимость оценки сохраняется переоценкой и для бесконечных типов имён. *)
Lemma open_decode_valuation_in : forall M B fl fe w (v : valuation M B),
    valuation_in M w v -> valuation_in M w (open_decode_valuation M fl fe v).
Proof. intros M B fl fe w v [L [E V]]; repeat split; simpl; auto. Qed.

(** Вычисление кодированного терма совпадает с вычислением исходного терма
    в переоценке; коллизии не влияют на это семантическое равенство. *)
Lemma open_encode_eval : forall M B (t : term B) fl fe (v : valuation M B),
    eval M v (open_encode_term fl fe t) =
    eval M (open_decode_valuation M fl fe v) t.
Proof.
  intros M B t; induction t; intros; simpl; try reflexivity.
  now rewrite IHt1, IHt2.
Qed.

(** Переоценка коммутирует с введением связанной переменной определительно,
    что позволяет переносить семантику под оба вида кванторов. *)
Lemma open_decode_valuation_extend : forall M B fl fe (v : valuation M B) x,
    open_decode_valuation M fl fe (extend M x v) =
    extend M x (open_decode_valuation M fl fe v).
Proof. reflexivity. Qed.

(** Истинность кодированных целей и программных формул равносильна истинности
    исходных формул при переоценке во всех мирах, в том числе под импликациями. *)
Lemma open_encode_forcing : forall M,
  (forall B (g : goal B) w (v : valuation M B) fl fe,
    forces_goal M w v (open_encode_goal fl fe g) <->
    forces_goal M w (open_decode_valuation M fl fe v) g) /\
  (forall B (c : clause B) w (v : valuation M B) fl fe,
    forces_clause M w v (open_encode_clause fl fe c) <->
    forces_clause M w (open_decode_valuation M fl fe v) c).
Proof.
  intro M. apply formula_mutual_ind;
    cbn [open_encode_goal open_encode_clause forces_goal forces_clause];
    intros; try rewrite ?open_encode_eval; try tauto.
  - rewrite H, H0. reflexivity.
  - rewrite H, H0. reflexivity.
  - split; intros [x [D A]]; exists x; split; [exact D| |exact D|].
    + exact (proj1 (H w (extend M x v) fl fe) A).
    + exact (proj2 (H w (extend M x v) fl fe) A).
  - split; intros A u x R D.
    + exact (proj1 (H u (extend M x v) fl fe) (A u x R D)).
    + exact (proj2 (H u (extend M x v) fl fe) (A u x R D)).
  - split; intros A u R C.
    + apply H0, A; auto. apply H; exact C.
    + apply H0, A; auto. apply H; exact C.
  - split; intros A u R G; apply A; auto; apply H; exact G.
  - split; intros A u x R D.
    + exact (proj1 (H u (extend M x v) fl fe) (A u x R D)).
    + exact (proj2 (H u (extend M x v) fl fe) (A u x R D)).
  - rewrite H, H0. reflexivity.
Qed.

(** То же семантическое равенство для runtime-терма; тип связанных имён
    исходной оценки значения не имеет. *)
Lemma open_encode_eval_runtime : forall M B (v : valuation M B) fl fe t,
    eval_runtime M v (open_encode_term fl fe t) =
    eval_runtime M (open_decode_valuation M fl fe v) t.
Proof.
  intros. unfold eval_runtime.
  exact (open_encode_eval M Empty_set t fl fe (runtime_valuation M v)).
Qed.

(** Поточечно равные оценки дают одинаковую истинность обеих разновидностей
    формул, без аксиомы функциональной экстенсиональности. *)
Lemma open_forcing_pointwise : forall M,
  (forall B (g : goal B) w (v q : valuation M B),
    (forall x, logical_value M v x = logical_value M q x) ->
    (forall x, eigen_value M v x = eigen_value M q x) ->
    (forall b, bound_value M v b = bound_value M q b) ->
    (forces_goal M w v g <-> forces_goal M w q g)) /\
  (forall B (c : clause B) w (v q : valuation M B),
    (forall x, logical_value M v x = logical_value M q x) ->
    (forall x, eigen_value M v x = eigen_value M q x) ->
    (forall b, bound_value M v b = bound_value M q b) ->
    (forces_clause M w v c <-> forces_clause M w q c)).
Proof.
  intro M; split; intros B f w v q L E V.
  - apply (proj1 (free_support_semantics M)); [|exact V].
    eapply (proj1 (formula_free_agrees_components M))
      with (rho := v) (sigma := v); try reflexivity; try assumption.
    apply (proj1 (formula_free_agrees_refl M)).
  - apply (proj2 (free_support_semantics M)); [|exact V].
    eapply (proj2 (formula_free_agrees_components M))
      with (rho := v) (sigma := v); try reflexivity; try assumption.
    apply (proj2 (formula_free_agrees_refl M)).
Qed.

(** Кодирование лексического окружения согласуется с переоценкой цели. *)
Lemma open_encode_goal_environment : forall M B (g : goal B) w
    (v : valuation M Empty_set) (e : environment B) fl fe,
    forces_goal M w (environment_valuation M v (open_encode_environment fl fe e))
      (open_encode_goal fl fe g) <->
    forces_goal M w (environment_valuation M (open_decode_valuation M fl fe v) e) g.
Proof.
  intros M B g w v e fl fe. rewrite (proj1 (open_encode_forcing M)).
  apply (proj1 (open_forcing_pointwise M)); intros; try reflexivity.
  apply open_encode_eval_runtime.
Qed.

(** То же согласование для замыкания программной формулы и её окружения. *)
Lemma open_encode_closure_forcing : forall M w (v : valuation M Empty_set)
    fl fe c,
    forces_closure M w v (open_encode_closure fl fe c) <->
    forces_closure M w (open_decode_valuation M fl fe v) c.
Proof.
  intros M w v fl fe [B p e]. unfold forces_closure, closure_valuation,
    open_encode_closure; simpl.
  rewrite (proj2 (open_encode_forcing M)).
  apply (proj2 (open_forcing_pointwise M)); intros; try reflexivity.
  apply open_encode_eval_runtime.
Qed.

(** Кодирование переносит общезначимость всей секвенции в любой модели,
    совместно для цели и каждого замыкания контекста. *)
Theorem open_encode_sequent_valid : forall B d (e : environment B)
    (g : goal B) fl fe,
    sequent_valid d e g ->
    sequent_valid (open_encode_context fl fe d)
      (open_encode_environment fl fe e) (open_encode_goal fl fe g).
Proof.
  intros B d e g fl fe Valid M w v V C.
  apply (proj2 (open_encode_goal_environment M B g w v e fl fe)).
  apply Valid.
  - now apply open_decode_valuation_in.
  - unfold open_encode_context, forces_context in *.
    apply Forall_forall. intros c I.
    apply Forall_forall with (x := open_encode_closure fl fe c) in C;
      [|apply in_map; exact I].
    now apply (proj1 (open_encode_closure_forcing M w v fl fe c)).
Qed.

(** Чётные идентификаторы кодируют логические переменные, нечётные —
    eigen-переменные; уровень не изменяется ни в одном пространстве имён. *)
Definition open_code_logical (x : variable) : variable :=
  (2 * fst x, snd x).

(** Код eigen-переменной отличен от всех кодов логических переменных. *)
Definition open_code_eigen (x : variable) : variable :=
  (S (2 * fst x), snd x).

(** Коды двух пространств имён не пересекаются; в каждом пространстве
    кодирование инъективно и сохраняет уровень. *)
Lemma open_codes_injective :
    (forall x y, open_code_logical x = open_code_logical y -> x = y) /\
    (forall x y, open_code_eigen x = open_code_eigen y -> x = y) /\
    (forall x y, open_code_logical x <> open_code_eigen y) /\
    (forall x, snd (open_code_logical x) = snd x /\
               snd (open_code_eigen x) = snd x).
Proof.
  repeat split; intros [i k] [j l] H;
    unfold open_code_logical, open_code_eigen in *; simpl in *;
    inversion H; subst; f_equal; lia.
Qed.

(** Кодированный терм не содержит логических переменных. *)
Lemma open_encode_term_ground : forall B (t : term B) fl fe,
    herbrand_no_logical (open_encode_term fl fe t).
Proof. intros B t; induction t; simpl; auto. Qed.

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
    herbrand_ground_term (open_encode_term fl fe t) = open_encode_term fl fe t).
  { intros B t; induction t; simpl; intros; try reflexivity.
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

(** Кодирование формульного терма укладывается в удвоенную границу;
    значение уровня и структура связанных имён сохраняются. *)
Lemma open_encode_term_wf : forall B (t : term B) n level,
    formula_term_wf n level t ->
    formula_term_wf (2 * n) level
      (open_encode_term open_code_logical open_code_eigen t).
Proof.
  intros B t; induction t; intros bound level W; simpl in *; try tauto.
  - unfold open_code_logical; simpl. destruct W; split; lia.
  - unfold open_code_eigen; simpl. destruct W; split; lia.
  - destruct W; split; auto.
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
  apply formula_mutual_ind; simpl; intros; intuition eauto using open_encode_term_wf.
Qed.

(** Для runtime-термов формульная корректность эквивалентна ограничениям
    идентификаторов и уровней, поскольку связанных имён нет. *)
Lemma open_runtime_formula_wf_reverse : forall t : runtime_term, forall n level,
    formula_term_wf n level t -> runtime_wf n level t.
Proof.
  intros t; induction t as [x|x|x|c|a IH b IH']; intros n level W; simpl in *.
  - destruct W as [I L]. split; [|exact L].
    unfold ids_below; simpl. intros k [<-|[]]; exact I.
  - destruct W as [I L]. split; [|exact L].
    unfold ids_below; simpl. intros k [<-|[]]; exact I.
  - destruct x.
  - split; [unfold ids_below; simpl; intuition|exact I].
  - destruct W as [A B0]. destruct (IH n level A) as [I S].
    destruct (IH' n level B0) as [J T]. split.
    + apply ids_below_pair; now split.
    + simpl; now split.
Qed.

(** После кодирования runtime-окружения корректны на удвоенной границе. *)
Lemma open_encode_environment_wf : forall B (e : environment B) n level,
    environment_wf n level e ->
    environment_wf (2 * n) level
      (open_encode_environment open_code_logical open_code_eigen e).
Proof.
  intros B e n level W x. apply open_runtime_formula_wf_reverse.
  apply open_encode_term_wf. apply herbrand_runtime_formula_wf. apply W.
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

(** Семантически общезначимая корректная секвенция имеет равномерный вывод
    после разделяющего ground-кодирования; это конкретное применение модели
    Эрбрана к произвольному контексту, без предположения ground на исходную
    секвенцию. *)
Theorem open_encoded_uniform : forall B d (e : environment B) (g : goal B)
    n level,
    context_wf n level d -> environment_wf n level e -> goal_wf n level g ->
    sequent_valid d e g ->
    uniform (2 * n) level (open_encode_context open_code_logical open_code_eigen d)
      B (open_encode_environment open_code_logical open_code_eigen e)
      (open_encode_goal open_code_logical open_code_eigen g).
Proof.
  intros B d e g n level D E G V. apply open_ground_sequent_reflection.
  - now apply open_encode_context_wf.
  - apply open_encode_context_ground.
  - now apply open_encode_environment_wf.
  - apply open_encode_environment_ground.
  - now apply (proj1 open_encode_formulas_wf).
  - apply (proj1 open_encode_formulas_ground).
  - now apply open_encode_sequent_valid.
Qed.

(** При обратном преобразовании имена исходных уровней декодируются по
    чётности, а имена новых уровней сдвигаются на разность границ [n]. *)
Definition open_decode_eigen n level (x : variable) : runtime_term :=
  if snd x <=? level then
    if Nat.even (fst x) then LVar (Nat.div2 (fst x), snd x)
    else EVar (Nat.div2 (fst x), snd x)
  else EVar (fst x - n, snd x).

(** Декодирование сохраняет конструкторы и связанные переменные; логические
    переменные в произвольных внутренних свидетелях заменяются константой.
    Кодированная секвенция ground, поэтому эта замена не меняет её формул. *)
Fixpoint open_decode_term {B} n level (t : term B) : term B :=
  match t with
  | LVar _ => Cst 0
  | EVar x => lift_runtime (open_decode_eigen n level x)
  | BVar b => BVar b
  | Cst c => Cst c
  | Con a b => Con (open_decode_term n level a) (open_decode_term n level b)
  end.

(** Половина идентификатора, меньшего двойной текущей границы, строго меньше
    исходной границы. Случай нулевой границы исключается неравенством. *)
Lemma open_div2_below : forall i n depth,
    i < 2 * n + depth -> Nat.div2 i < n + depth.
Proof.
  intros i n depth I.
  assert (P : 0 < n + depth) by lia.
  set (k := n + depth - 1).
  assert (L : i <= S (2 * k)) by (unfold k; lia).
  pose proof (Nat.div2_le_mono i (S (2 * k)) L) as H.
  rewrite Nat.div2_succ_double in H. unfold k in H. lia.
Qed.

(** Декодирование произвольного допустимого свидетеля сохраняет текущий
    уровень и переводит границу [2*n+depth] в [n+depth]. Это включает как
    ground-, так и неграундовые свидетели; в последних допустимые логические
    переменные заменяются константой. *)
Lemma open_decode_proof_term : forall t n level depth,
    proof_term (2 * n + depth) (level + depth) t ->
    proof_term (n + depth) (level + depth) (open_decode_term n level t).
Proof.
  induction t as [x|[i k]|x|c|a IH b IH'];
    intros n level depth [Ids Scope]; simpl in *.
  - split; [unfold ids_below; simpl; intuition|exact I].
  - unfold ids_below in Ids. simpl in Ids.
    specialize (Ids i (or_introl eq_refl)).
    unfold open_decode_eigen; cbn [fst snd].
    destruct (k <=? level); [destruct (Nat.even i)|]; simpl;
      split; try exact Scope; unfold ids_below; simpl;
      intros j [<-|[]]; try (eapply open_div2_below; exact Ids); lia.
  - destruct x.
  - split; [unfold ids_below; simpl; intuition|exact I].
  - apply ids_below_pair in Ids as [A B0]. destruct Scope as [C D].
    destruct (IH n level depth (conj A C)) as [A' C'].
    destruct (IH' n level depth (conj B0 D)) as [B' D'].
    split; [apply ids_below_pair; now split|simpl; now split].
Qed.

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

(** Вложение runtime-терма коммутирует с его декодированием. *)
Lemma open_decode_lift_runtime : forall B t n level,
    @open_decode_term B n level (lift_runtime t) =
    lift_runtime (open_decode_term n level t).
Proof.
  intros B t; induction t as [x|x|x|c|a IH b IH']; intros n level;
    simpl; try reflexivity.
  - unfold open_decode_eigen.
    destruct (snd x <=? level); [destruct (Nat.even (fst x))|]; reflexivity.
  - destruct x.
  - now rewrite IH, IH'.
Qed.

(** Декодирование коммутирует с раскрытием терма в декодированном
    окружении; это сохраняет все равенства и совместное использование имён. *)
Lemma open_decode_instantiate : forall B (t : term B) e n level,
    instantiate (open_decode_environment n level e) (open_decode_term n level t) =
    open_decode_term n level (instantiate e t).
Proof.
  intros B t; induction t as [x|x|x|c|a IH b IH']; intros e n level;
    simpl; try reflexivity.
  - rewrite instantiate_lift_runtime. unfold open_decode_eigen.
    destruct (snd x <=? level); [destruct (Nat.even (fst x))|]; reflexivity.
  - now rewrite IH, IH'.
Qed.

(** Вложение runtime-терма в пустой тип связанных имён является тождеством. *)
Lemma open_lift_runtime_self : forall t : runtime_term,
    @lift_runtime Empty_set t = t.
Proof.
  induction t as [x|x|x|c|a IH b IH']; simpl; try reflexivity.
  - destruct x.
  - now rewrite IH, IH'.
Qed.

(** Декодирование сохраняет корректность формульного терма на каждой глубине;
    для eigen-переменной применяется доказанная допустимость runtime-терма. *)
Lemma open_decode_formula_term_wf : forall B (t : term B) n level depth,
    formula_term_wf (2 * n + depth) (level + depth) t ->
    formula_term_wf (n + depth) (level + depth) (open_decode_term n level t).
Proof.
  intros B t; induction t as [x|x|x|c|a IH b IH'];
    intros n level depth W; simpl in *; try exact I.
  - apply open_lift_runtime_wf.
    assert (P : proof_term (2 * n + depth) (level + depth) (EVar x)).
    { split; [unfold ids_below; simpl; intros i [<-|[]]; exact (proj1 W)
      |exact (proj2 W)]. }
    pose proof (open_decode_proof_term (EVar x) n level depth P) as Q.
    cbn [open_decode_term] in Q. now rewrite open_lift_runtime_self in Q.
  - destruct W as [A B0]. split; [apply IH|apply IH']; auto.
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
    intuition eauto using open_decode_formula_term_wf.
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

(** На исходных допустимых именах обратное преобразование различает два
    пространства имён и не меняет уровни. *)
Lemma open_decode_code_names : forall n level x,
    snd x <= level ->
    open_decode_eigen n level (open_code_logical x) = LVar x /\
    open_decode_eigen n level (open_code_eigen x) = EVar x.
Proof.
  intros n level [i k] K. unfold open_decode_eigen, open_code_logical,
    open_code_eigen; cbn [fst snd].
  rewrite (proj2 (Nat.leb_le k level) K), Nat.even_even, Nat.div2_double.
  replace (S (2 * i)) with (2 * i + 1) by lia.
  rewrite Nat.even_odd.
  replace (2 * i + 1) with (S (2 * i)) by lia.
  rewrite Nat.div2_succ_double. auto.
Qed.

(** Кодирование и обратное преобразование взаимно сокращаются на каждом
    корректном формульном терме, включая связанные переменные и пары. *)
Lemma open_decode_encode_term : forall B (t : term B) n level bound,
    formula_term_wf bound level t ->
    open_decode_term n level
      (open_encode_term open_code_logical open_code_eigen t) = t.
Proof.
  intros B t; induction t; intros count level bound W; simpl in *;
    try reflexivity.
  - rewrite (proj1 (open_decode_code_names count level v (proj2 W))). reflexivity.
  - rewrite (proj2 (open_decode_code_names count level v (proj2 W))). reflexivity.
  - destruct W as [A B0]. now rewrite (IHt1 count level bound A),
      (IHt2 count level bound B0).
Qed.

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
    f_equal; eauto using open_decode_encode_term.
Qed.

(** Корректное лексическое окружение восстанавливается поточечно; равенство
    функций и разрешимость равенства связанных имён не используются. *)
Lemma open_decode_encode_environment : forall B (e : environment B)
    n level bound, environment_wf bound level e -> forall b,
    open_decode_term n level
      (open_encode_environment open_code_logical open_code_eigen e b) = e b.
Proof.
  intros B e n level bound W b. eapply open_decode_encode_term with (bound := bound).
  apply herbrand_runtime_formula_wf. apply W.
Qed.

(** Eigen-переменная, выделяемая на глубине [depth] после кодирования,
    декодируется в eigen-переменную той же глубины исходного счётчика. *)
Lemma open_decode_fresh_eigen : forall n level depth,
    open_decode_eigen n level (2 * n + depth, S (level + depth)) =
      EVar (n + depth, S (level + depth)).
Proof.
  intros n level depth. unfold open_decode_eigen; cbn [fst snd].
  assert (E : (S (level + depth) <=? level) = false)
    by (apply Nat.leb_gt; lia).
  rewrite E. f_equal; f_equal; lia.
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

(** Синтаксическая обратимость всей последовательности замыканий выражается
    поточечным соответствием контекстов, без функциональной экстенсиональности. *)
Lemma open_decode_encode_context : forall d n level bound,
    context_wf bound level d ->
    lifting_context_rel
      (open_decode_context n level
        (open_encode_context open_code_logical open_code_eigen d)) d.
Proof.
  intros d n level bound W.
  assert (R : forall c, In c d -> lifting_closure_rel
    (open_decode_closure n level
      (open_encode_closure open_code_logical open_code_eigen c)) c).
  { intros [B p e] C. pose proof W as WC.
    apply Forall_forall with (x :=
      {| closure_binders := B; closure_clause := p; closure_env := e |}) in WC;
      [|exact C].
    destruct WC as [E P]. unfold open_decode_closure, open_encode_closure; simpl.
    rewrite (proj2 open_decode_encode_formulas B p n level bound P).
    constructor. intro b. apply open_decode_encode_environment with (bound := bound).
    exact E. }
  unfold lifting_context_rel, open_decode_context, open_encode_context.
  split; intros c C.
  - apply in_map_iff in C. destruct C as [ec [<- C]].
    apply in_map_iff in C. destruct C as [original [<- C]].
    exists original; split; [exact C|now apply R].
  - exists (open_decode_closure n level
      (open_encode_closure open_code_logical open_code_eigen c)).
    split; [apply in_map; apply in_map; exact C|now apply R].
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
    instantiate e' (open_decode_term n level t) =
    open_decode_term n level (instantiate e t).
Proof.
  intros B t e e' n level R.
  rewrite <- open_decode_instantiate.
  apply instantiate_environment_pointwise. intros x. apply R.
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

(** Взаимный перенос равномерного и сфокусированного выводов; текущие
    границы имеют вид [2*n+depth] и [n+depth], уровень — [level+depth].
    Индукция по выводу применяет декодирование к свидетелям и контексту;
    при всеобщности лемма о свежей eigen-переменной согласует две границы. *)
Lemma open_decode_uniform_mutual :
  (forall m k d B (e : environment B) g, uniform m k d B e g ->
    forall n level depth d' (e' : environment B),
      m = 2 * n + depth -> k = level + depth ->
      context_wf m k d -> environment_wf m k e -> goal_wf m k g ->
      context_wf (n + depth) (level + depth) d' ->
      open_decode_context_rel n level d d' -> open_decode_env_rel n level e e' ->
      uniform (n + depth) (level + depth) d' B e' (open_decode_goal n level g)) /\
  (forall m k d B (e : environment B) c p t,
    uniform_back m k d B e c p t ->
    forall n level depth d' (e' : environment B),
      m = 2 * n + depth -> k = level + depth ->
      context_wf m k d -> environment_wf m k e -> clause_wf m k c ->
      context_wf (n + depth) (level + depth) d' ->
      open_decode_context_rel n level d d' -> open_decode_env_rel n level e e' ->
      uniform_back (n + depth) (level + depth) d' B e'
        (open_decode_clause n level c) p (open_decode_term n level t)).
Proof.
  apply lifting_uniform_mutind; intros; subst; simpl in *.
  - constructor.
  - apply U_eq. rewrite (open_decode_instantiate_rel B a e e' n0 level H6).
    rewrite (open_decode_instantiate_rel B b e e' n0 level H6). now rewrite e0.
  - apply U_and; [eapply H|eapply H0]; eauto; tauto.
  - apply U_or_l. eapply H; eauto; tauto.
  - apply U_or_r. eapply H; eauto; tauto.
  - eapply U_exists with (t := open_decode_term n0 level t).
    + now apply open_decode_proof_term.
    + eapply H; eauto.
      * intros [x|]; simpl; auto.
      * intros [x|]; simpl; auto.
  - apply U_forall.
    + exact H5.
    + intros x. rewrite H7. apply open_decode_proof_term, H3.
    + eapply (proj1 open_decode_formulas_wf); exact H4.
    + replace (S (n0 + depth)) with (n0 + S depth) by lia.
      replace (S (level + depth)) with (level + S depth) by lia.
      eapply (H n0 level (S depth)); try reflexivity; try lia; eauto.
      * eapply (context_wf_mono d (2 * n0 + depth) _ (level + depth));
          [lia|lia|exact H2].
      * intros [x|]; simpl.
        -- eapply (runtime_wf_mono (e x) (2 * n0 + depth) _
             (level + depth)); [lia|lia|apply H3].
        -- split; [unfold ids_below; simpl; intros i [<-|[]]; lia|simpl; lia].
      * eapply (proj1 formulas_wf_mono _ g (2 * n0 + depth) _
          (level + depth)); [lia|lia|exact H4].
      * eapply (context_wf_mono d' (n0 + depth) _ (level + depth));
          [lia|lia|exact H5].
      * intros [x|]; [apply H7|].
        replace (level + S depth) with (S (level + depth)) by lia.
        change (@EVar Empty_set (n0 + depth, S (level + depth)) =
          lift_runtime (open_decode_eigen n0 level
            (2 * n0 + depth, S (level + depth)))).
        now rewrite open_decode_fresh_eigen.
  - apply U_implies. eapply H; eauto.
    + constructor; [split; tauto|exact H2].
    + tauto.
    + constructor; [|exact H5]. unfold closure_wf; simpl. split.
      * intros x. rewrite H7. now apply open_decode_proof_term, H3.
      * eapply (proj2 open_decode_formulas_wf); tauto.
    + intros c0 [<-|InD].
      * eexists; split; [left; reflexivity|constructor; exact H7].
      * destruct (H6 c0 InD) as [c' [I R]].
        exists c'; split; [right; exact I|exact R].
  - destruct (H6 c i) as [c' [Ic R]].
    pose proof H2 as W. apply Forall_forall with (x := c) in W; auto.
    destruct R.
    eapply U_atom with (c :=
      {| closure_binders := B0; closure_clause := open_decode_clause n0 level c;
         closure_env := e'0 |}); simpl; [exact Ic|].
    rewrite (open_decode_instantiate_rel B t e e' n0 level H7).
    unfold closure_wf in W; simpl in W; destruct W as [WE WC].
    eapply H; eauto.
  - apply UB_fact. now rewrite (open_decode_instantiate_rel B h e e' n0 level H6).
  - apply UB_rule.
    + now rewrite (open_decode_instantiate_rel B h e e' n0 level H7).
    + eapply H; eauto; tauto.
  - apply UB_and_l. eapply H; eauto; tauto.
  - apply UB_and_r. eapply H; eauto; tauto.
  - eapply UB_forall with (witness := open_decode_term n0 level witness).
    + now apply open_decode_proof_term.
    + eapply H; eauto.
      * intros [x|]; simpl; auto.
      * intros [x|]; simpl; auto.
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

(** Общезначимая корректная открытая секвенция имеет равномерный вывод на той
    же границе: сначала применяется ground-кодирование и отражение Эрбрана,
    затем доказанный взаимный перенос и обратимость кодирования. *)
Theorem open_sequent_logical_completeness : forall B d (e : environment B)
    (g : goal B) n level,
    context_wf n level d -> environment_wf n level e -> goal_wf n level g ->
    sequent_valid d e g -> uniform n level d B e g.
Proof.
  intros B d e g n level D E G V.
  pose proof (open_encoded_uniform B d e g n level D E G V) as U.
  pose proof (proj1 open_decode_uniform_mutual
    (2 * n) level (open_encode_context open_code_logical open_code_eigen d) B
    (open_encode_environment open_code_logical open_code_eigen e)
    (open_encode_goal open_code_logical open_code_eigen g) U
    n level 0 d e) as T.
  assert (DC : context_wf (2 * n) level
    (open_encode_context open_code_logical open_code_eigen d))
      by (now apply open_encode_context_wf).
  assert (EC : environment_wf (2 * n) level
    (open_encode_environment open_code_logical open_code_eigen e))
      by (now apply open_encode_environment_wf).
  assert (GC : goal_wf (2 * n) level
    (open_encode_goal open_code_logical open_code_eigen g))
      by (now apply (proj1 open_encode_formulas_wf)).
  assert (CR : open_decode_context_rel n level
    (open_encode_context open_code_logical open_code_eigen d) d)
      by (eapply open_decode_encoded_context_rel; exact D).
  assert (ER : open_decode_env_rel n level
    (open_encode_environment open_code_logical open_code_eigen e) e)
      by (eapply open_decode_encoded_env_rel; exact E).
  specialize (T ltac:(lia) ltac:(lia) DC EC GC
    ltac:(replace (n + 0) with n by lia;
          replace (level + 0) with level by lia; exact D) CR ER).
  replace (n + 0) with n in T by lia.
  replace (level + 0) with level in T by lia.
  rewrite (proj1 open_decode_encode_formulas B g n level n G) in T.
  exact T.
Qed.
