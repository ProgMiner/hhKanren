From Stdlib Require Import List Arith Lia.
Import ListNotations.

(** * Термы, имена и подстановки

    Один синтаксис служит и для термов формул со связанными именами, и для
    термов после раскрытия этих имён. Для свободного имени идентификатор
    используется при выделении свежих имён, а уровень ограничивает, какие
    имена допустимы в его области видимости. Эти две числовые координаты
    выполняют разные функции. *)

(** Имя свободной переменной состоит из идентификатора и уровня вселенной.
    Одинаковая пара ещё не отождествляет логическую и eigen-переменную: их
    различают конструкторы терма. *)
Definition variable := (nat * nat)%type.

(** Блок из [count] последовательных идентификаторов начиная с [old],
    каждый на уровне [level]. Свежесть блока относительно других имён
    требует, чтобы их идентификаторы лежали строго ниже [old]. *)
Definition symbolic_fresh (old level count : nat) : list variable :=
  map (fun i => (old + i, level)) (seq 0 count).

(** Перечисление имён ниже границы и не выше уровня: сначала по ID,
    внутри каждого ID — по возрастанию уровня. *)
Definition variable_rectangle (bound level : nat) : list variable :=
  flat_map (fun i => map (fun k => (i, k)) (seq 0 (S level))) (seq 0 bound).

(** Любая пара с допустимыми ID и уровнем входит в перечисление. *)
Lemma variable_rectangle_member : forall bound level x,
    fst x < bound -> snd x <= level -> In x (variable_rectangle bound level).
Proof.
  intros bound level [i k] I K. cbn [fst snd] in I, K.
  unfold variable_rectangle.
  apply in_flat_map. exists i; split; [apply in_seq; lia|].
  apply in_map_iff. exists k; split; [reflexivity|apply in_seq; lia].
Qed.

(** Все пары ниже границы и не выше уровня исходного терма. *)
Definition open_variable_rectangle (n level : nat) : list variable :=
  variable_rectangle n level.

(** Перечисление покрывает каждую пару с допустимыми ID и уровнем. *)
Lemma open_variable_rectangle_member : forall n level x,
    fst x < n -> snd x <= level -> In x (open_variable_rectangle n level).
Proof. exact variable_rectangle_member. Qed.

(** Идентификаторы всех отслеживаемых имён строго ниже границы счётчика. *)
Definition vs_below (vs : list variable) (n : nat) : Prop :=
  forall v, In v vs -> fst v < n.

(** [vs_below] монотонен по границе. *)
Lemma vs_below_mono : forall vs n m,
    n <= m -> vs_below vs n -> vs_below vs m.
Proof. intros vs n m L H v I; apply H in I; lia. Qed.

(** Максимум конечного списка натуральных чисел; для пустого списка — ноль. *)
Definition finite_nat_max (xs : list nat) : nat := fold_right Nat.max 0 xs.

(** Каждый элемент списка не превосходит его максимума. *)
Lemma finite_nat_max_member : forall xs x,
    In x xs -> x <= finite_nat_max xs.
Proof.
  unfold finite_nat_max. induction xs as [|a xs IH]; intros x H;
    simpl in *; [contradiction|].
  destruct H as [<-|H]; [apply Nat.le_max_l|].
  eapply Nat.le_trans; [apply IH; exact H|apply Nat.le_max_r].
Qed.

(** Строгая числовая граница конечного списка вычисляется без выбора. *)
Definition open_ids_bound (xs : list nat) : nat :=
  S (finite_nat_max xs).

(** Каждый элемент списка строго меньше вычисленной границы. *)
Lemma open_ids_bound_member : forall xs x,
    In x xs -> x < open_ids_bound xs.
Proof.
  intros xs x H. unfold open_ids_bound.
  apply Nat.lt_succ_r, finite_nat_max_member; exact H.
Qed.

(** Логические переменные [LVar] допускают подстановку, а собственные
    переменные [EVar] (eigen-переменные) жёстки для неё. Имена этих двух видов
    не отождествляются даже при совпадении обеих числовых координат.
    Конструктор [BVar] использует отдельный тип [B] для имён, связанных
    окружающей формулой. Остальные конструкторы — константа и пара. *)
#[universes(template)]
Inductive term (B : Type) : Type :=
| LVar : variable -> term B
| EVar : variable -> term B
| BVar : B -> term B
| Cst : nat -> term B
| Con : term B -> term B -> term B.

Arguments LVar {B} _.
Arguments EVar {B} _.
Arguments BVar {B} _.
Arguments Cst {B} _.
Arguments Con {B} _ _.

(** Соберём встречающиеся в терме связанные имена. Пара соединяет
    списки своих компонентов; повторы не удаляются, поскольку далее важна лишь
    принадлежность имени списку. Свободные переменные здесь не учитываются. *)
Fixpoint term_binder_support {B} (t : term B) : list B :=
  match t with
  | BVar b => [b]
  | Con a b => term_binder_support a ++ term_binder_support b
  | _ => []
  end.

(** Конечный список встречающихся в терме логических переменных, возможно с
    повторами; eigen-переменные и связанные переменные сюда не входят. *)
Fixpoint term_logical_support {B} (t : term B) : list variable :=
  match t with
  | LVar x => [x]
  | Con a b => term_logical_support a ++ term_logical_support b
  | _ => []
  end.

(** Жёсткие eigen-имена формульного терма; связанные и логические имена
    собираются отдельными списками. *)
Fixpoint term_eigen_support {B} (t : term B) : list variable :=
  match t with
  | EVar x => [x]
  | Con a b => term_eigen_support a ++ term_eigen_support b
  | _ => []
  end.

(** Все имена первого списка входят в список наблюдаемых переменных. *)
Definition support_in (xs observed : list variable) : Prop :=
  forall x, In x xs -> In x observed.


(** Runtime-терм не содержит связанных переменных: тип [Empty_set] пуст. *)
Definition runtime_term := term Empty_set.

(** Список констант терма с учётом обеих ветвей пары. *)
Fixpoint term_constants (t : runtime_term) : list nat :=
  match t with
  | Cst c => [c]
  | Con a b => term_constants a ++ term_constants b
  | _ => []
  end.

(** Любое конечное семейство термов имеет общую строгую границу констант. *)
Lemma term_constants_finite_bound :
    forall ts : list runtime_term, exists base,
      forall t c, In t ts -> In c (term_constants t) -> c < base.
Proof.
  intros ts.
  assert (Bound : forall cs : list nat, exists n,
    forall c, In c cs -> c < n).
  { induction cs as [|c cs [n IH]].
    - exists 0. intros x [].
    - exists (S (Nat.max c n)). intros x [Equal|Used].
      + subst. lia.
      + specialize (IH x Used). lia. }
  destruct (Bound (flat_map term_constants ts)) as [base Fresh].
  exists base. intros t c Used InTerm. apply Fresh.
  apply in_flat_map. exists t. auto.
Qed.

(** Типизированное лексическое окружение сопоставляет каждому связанному
    имени runtime-терм. *)
Definition environment (B : Type) := B -> runtime_term.

(** Начальное окружение не содержит связанных имён. *)
Definition closed_environment : environment Empty_set :=
  fun x => match x with end.

(** При использовании формулы поиск подставляет сохранённые в окружении
    термы вместо связанных имён. Это не подстановка логических переменных:
    они, как и eigen-переменные, здесь остаются на месте. *)
Fixpoint instantiate {B} (env : environment B) (t : term B)
    : runtime_term :=
  match t with
  | LVar x => LVar x
  | EVar x => EVar x
  | BVar x => env x
  | Cst c => Cst c
  | Con a b => Con (instantiate env a) (instantiate env b)
  end.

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

(** При раскрытии терма логическое имя происходит либо из самого терма,
    либо из образа одного из действительно используемых связанных имён.
    Сохраняется полная пара имени, а не только его идентификатор. *)
Lemma instantiate_logical_origin :
    forall B (t : term B) (env : environment B) x,
    In x (term_logical_support (instantiate env t)) ->
    In x (term_logical_support t) \/
    exists b, In b (term_binder_support t) /\
      In x (term_logical_support (env b)).
Proof.
  intros B t. induction t; intros env x Used; simpl in *; try contradiction.
  - now left.
  - right. exists b. auto.
  - apply in_app_or in Used. destruct Used as [Left|Right].
    + destruct (IHt1 env x Left) as [Free|[b [Binder Image]]].
      * left. apply in_or_app. now left.
      * right. exists b. split; [apply in_or_app; now left|exact Image].
    + destruct (IHt2 env x Right) as [Free|[b [Binder Image]]].
      * left. apply in_or_app. now right.
      * right. exists b. split; [apply in_or_app; now right|exact Image].
Qed.

(** При раскрытии eigen-имя приходит только из самого терма или из
    значения реально использованного связанного имени. *)
Lemma instantiate_eigen_origin :
    forall B (t : term B) (env : environment B) x,
    In x (term_eigen_support (instantiate env t)) ->
    In x (term_eigen_support t) \/
    exists b, In b (term_binder_support t) /\
      In x (term_eigen_support (env b)).
Proof.
  intros B t. induction t; intros env x Used; simpl in *; try contradiction.
  - now left.
  - right. exists b. auto.
  - apply in_app_or in Used. destruct Used as [Left|Right].
    + destruct (IHt1 env x Left) as [Free|[b [Binder Image]]].
      * left. apply in_or_app. now left.
      * right. exists b. split; [apply in_or_app; now left|exact Image].
    + destruct (IHt2 env x Right) as [Free|[b [Binder Image]]].
      * left. apply in_or_app. now right.
      * right. exists b. split; [apply in_or_app; now right|exact Image].
Qed.

(** Голова runtime-терма не является логической переменной: этот признак
    различает связываемые переменные и остальные формы термов. *)
Definition non_variable (t : runtime_term) : Prop :=
  match t with LVar _ => False | _ => True end.

(** Допустимость листьев относительно двух независимых предикатов:
    [L] для логических переменных, [R] для жёстких. *)
Fixpoint term_leaves_in (L R : variable -> Prop) (t : runtime_term) : Prop :=
  match t with
  | LVar x => L x
  | EVar x => R x
  | BVar x => match x with end
  | Cst _ => True
  | Con a b => term_leaves_in L R a /\ term_leaves_in L R b
  end.

(** Для выделения свежих имён нужны идентификаторы обоих свободных
    пространств имён. Повторы здесь безвредны: далее важна принадлежность. *)
Fixpoint term_ids (t : runtime_term) : list nat :=
  match t with
  | LVar x | EVar x => [fst x]
  | BVar x => match x with end
  | Cst _ => []
  | Con a b => term_ids a ++ term_ids b
  end.

(** Все идентификаторы переменных терма строго меньше границы [n]. *)
Definition ids_below n t := forall i, In i (term_ids t) -> i < n.

(** Увеличение границы сохраняет ограниченность идентификаторов;
    достаточно транзитивности неравенства. *)
Lemma ids_below_mono : forall n m t,
    n <= m -> ids_below n t -> ids_below m t.
Proof. unfold ids_below; intros; specialize (H0 _ H1); lia. Qed.

(** Ограниченность пары равносильна ограниченности её компонентов:
    список идентификаторов пары есть конкатенация списков компонентов. *)
Lemma ids_below_pair : forall n a b,
    ids_below n (Con a b) <-> ids_below n a /\ ids_below n b.
Proof.
  unfold ids_below; simpl; intros; split.
  - intros H; split; intros i I; apply H, in_or_app; auto.
  - intros [A B] i I; apply in_app_or in I; destruct I; auto.
Qed.

(** Каждый конечный runtime-терм имеет конечную границу идентификаторов. *)
Lemma runtime_ids_have_bound :
    forall t : runtime_term, exists limit, ids_below limit t.
Proof.
  induction t as [x|x|x|c|a [na A] b [nb B]].
  - exists (S (fst x)). unfold ids_below. simpl. intros i [E|[]]. lia.
  - exists (S (fst x)). unfold ids_below. simpl. intros i [E|[]]. lia.
  - destruct x.
  - exists 0. unfold ids_below. simpl. intros i [].
  - exists (Nat.max na nb). unfold ids_below in *.
    simpl. intros i Member. apply in_app_or in Member.
    destruct Member; [specialize (A i H)|specialize (B i H)]; lia.
Qed.

(** Синтаксическое равенство переменных разрешимо независимо от унификации:
    сравниваем их натуральные компоненты. *)
Definition variable_eq_dec : forall x y : variable, {x = y} + {x <> y}.
Proof.
  decide equality; apply Nat.eq_dec.
Defined.

(** Синтаксическое равенство термов разрешимо при разрешимом равенстве
    связанных имён; сравниваем конструкторы и их аргументы. *)
Definition term_eq_dec {B : Type}
    (binder_eq_dec : forall x y : B, {x = y} + {x <> y}) :
    forall x y : term B, {x = y} + {x <> y}.
Proof.
  decide equality; try apply binder_eq_dec; try apply variable_eq_dec;
    apply Nat.eq_dec.
Defined.

(** Для runtime-термов сравнение связанных имён невозможно, поскольку
    тип этих имён пуст. *)
Definition runtime_term_eq_dec :
    forall x y : runtime_term, {x = y} + {x <> y} :=
  term_eq_dec (fun x : Empty_set => match x with end).

(** Синтаксическая подстановка [rho] сопоставляет каждому логическому имени
    терм, а не элемент семантического носителя. Операция [instance] заменяет
    логические переменные одновременно: eigen-переменные остаются на месте,
    а внутрь подставленных образов операция не спускается. *)
Fixpoint instance (rho : variable -> runtime_term) (t : runtime_term)
    : runtime_term :=
  match t with
  | LVar x => rho x
  | EVar x => EVar x
  | BVar x => match x with end
  | Cst c => Cst c
  | Con a b => Con (instance rho a) (instance rho b)
  end.

(** Одноточечная подстановка оставляет все прочие имена на месте. *)
Definition instance_single (x : variable) (u : runtime_term)
    (y : variable) : runtime_term :=
  if variable_eq_dec y x then u else LVar y.

(** Значение подстановки в единственной выделенной позиции. *)
Lemma instance_single_at : forall x u, instance_single x u x = u.
Proof.
  intros x u. unfold instance_single.
  destruct (variable_eq_dec x x); congruence.
Qed.

(** Две подстановки совпадают на переменных с идентификатором ниже границы. *)
Definition same_below n (rho sigma : variable -> runtime_term) :=
  forall x, fst x < n -> rho x = sigma x.

(** Совпадения ниже границы достаточно для одинакового применения к терму;
    индукция по терму разбирает переменную и компоненты пары. *)
Lemma instance_same_below : forall n rho sigma t,
    ids_below n t -> same_below n rho sigma ->
    instance rho t = instance sigma t.
Proof.
  intros n rho sigma t; induction t as [x|x|x|c|a IH1 b IH2];
    intros B A; simpl; try reflexivity.
  - apply A, B; simpl; auto.
  - apply ids_below_pair in B as [Ba Bb]; f_equal; auto.
Qed.

(** [root_rename] заменяет логическую переменную [old] на [fresh], оставляя
    остальные переменные на месте. Через [instance] эта подстановка действует
    на весь терм, в том числе на обе компоненты каждой пары. *)
Definition root_rename (old fresh : variable) (v : variable) : runtime_term :=
  if variable_eq_dec v old then LVar fresh else LVar v.

(** Для разыменования нужна другая операция: [rename_head] заменяет [old]
    только тогда, когда сам терм является логической переменной. В частности,
    она не спускается в пару; её связь с разыменованием доказывается в
    [SubstitutionWalk]. *)
Definition rename_head old fresh (t : runtime_term) : runtime_term :=
  match t with
  | LVar v => root_rename old fresh v
  | _ => t
  end.

(** Терм допустим на уровне [level], если уровни всех его логических и
    eigen-переменных не превосходят [level]. Здесь не накладывается
    ограничение на идентификаторы и не проверяется принадлежность области
    мира Крипке. *)
Fixpoint scoped_term (level : nat) (t : runtime_term) : Prop :=
  match t with
  | LVar x | EVar x => snd x <= level
  | BVar x => match x with end
  | Cst _ => True
  | Con a b => scoped_term level a /\ scoped_term level b
  end.

(** Свидетель допустим в сечении, если каждый его идентификатор строго ниже
    границы, а каждый уровень не превосходит заданного. Это два независимых
    ограничения, совместно используемых при выборе терма для квантора. *)
Definition proof_term (bound level : nat) (t : runtime_term) : Prop :=
  ids_below bound t /\ scoped_term level t.

(** Подстановка допустима, если образ каждой переменной укладывается в её
    собственный уровень вселенной. *)
Definition scoped_instance (rho : variable -> runtime_term) : Prop :=
  forall x, scoped_term (snd x) (rho x).

(** Тождественная подстановка допустима: уровень переменной равен себе. *)
Lemma scoped_identity : scoped_instance (fun x => LVar x).
Proof. intros x; simpl; apply Nat.le_refl. Qed.

(** Для одноточечной подстановки достаточно проверить выделенный образ. *)
Lemma instance_single_scoped : forall x u,
    scoped_term (snd x) u -> scoped_instance (instance_single x u).
Proof.
  intros x u Scope y. unfold instance_single.
  destruct (variable_eq_dec y x) as [->|_]; [exact Scope|apply Nat.le_refl].
Qed.

(** Допустимость терма сохраняется при повышении уровня; индукция по терму
    сводит случай пары к её компонентам. *)
Lemma scoped_term_mono : forall t k l,
    k <= l -> scoped_term k t -> scoped_term l t.
Proof.
  induction t as [x | x | x | c | a IHa b IHb];
    intros k l Hkl H; simpl in *; try lia; try trivial.
  destruct H as [Ha Hb]; split; eauto.
Qed.

(** Верхняя оценка уровней произвольного конечного FOHH-терма. *)
Fixpoint term_level (t : runtime_term) : nat :=
  match t with
  | LVar x | EVar x => snd x
  | BVar x => match x with end
  | Cst _ => 0
  | Con a b => Nat.max (term_level a) (term_level b)
  end.

(** Каждый конечный терм допустим на вычисленном для него уровне. *)
Lemma term_level_scoped : forall t,
    scoped_term (term_level t) t.
Proof.
  induction t as [x|x|x|c|a IHa b IHb]; simpl; try lia; try exact I.
  - destruct x.
  - split.
    + eapply scoped_term_mono; [apply Nat.le_max_l|exact IHa].
    + eapply scoped_term_mono; [apply Nat.le_max_r|exact IHb].
Qed.

(** Допустимая подстановка сохраняет допустимость терма: для переменной
    используем допустимость её образа и монотонность уровня. *)
Lemma instance_scoped : forall t rho level,
    scoped_instance rho -> scoped_term level t ->
    scoped_term level (instance rho t).
Proof.
  induction t as [x | x | x | c | a IHa b IHb];
    intros rho level Hr Ht; simpl in *; try assumption; try trivial.
  - eapply scoped_term_mono; [exact Ht | apply Hr].
  - destruct x.
  - destruct Ht as [Ha Hb]; split; eauto.
Qed.

(** Тождественная подстановка не меняет терм; доказательство индукцией
    по его строению. *)
Lemma instance_identity : forall t,
    instance (fun x => LVar x) t = t.
Proof.
  induction t as [x | x | x | c | a IHa b IHb]; simpl; try reflexivity.
  - destruct x.
  - now rewrite IHa, IHb.
Qed.

(** Поточечная композиция применяет сначала [inner], затем [outer]. *)
Definition compose_instance (outer inner : variable -> runtime_term)
    : variable -> runtime_term :=
  fun x => instance outer (inner x).

(** Внешняя подстановка поглощает внутреннюю, если композиция не меняет
    её образы. Равенство проверяется поточечно. *)
Definition instance_absorbs (outer inner : variable -> runtime_term) : Prop :=
  forall x, instance outer (inner x) = outer x.

(** Поточечное поглощение распространяется на произвольный runtime-терм. *)
Lemma instance_absorbs_term : forall outer inner,
    instance_absorbs outer inner ->
    forall t, instance outer (instance inner t) = instance outer t.
Proof.
  intros outer inner Abs t.
  induction t as [x|x|x|c|a IHa b IHb]; simpl; try reflexivity.
  - apply Abs.
  - destruct x.
  - now rewrite IHa, IHb.
Qed.

(** Поточечная идемпотентность — поглощение подстановкой самой себя. *)
Lemma instance_idempotent_term : forall rho,
    (forall x, instance rho (rho x) = rho x) ->
    forall t, instance rho (instance rho t) = instance rho t.
Proof. intro rho. exact (instance_absorbs_term rho rho). Qed.

(** Два последовательных применения равны поточечной композиции подстановок;
    индукция по терму раскрывает случай переменной и случай пары. *)
Lemma instance_compose : forall rho sigma t,
    instance rho (instance sigma t) =
    instance (fun x => instance rho (sigma x)) t.
Proof.
  intros rho sigma t; induction t as [x | x | x | c | a IHa b IHb];
    simpl; try reflexivity.
  - destruct x.
  - now rewrite IHa, IHb.
Qed.

(** Композиция допустимых подстановок допустима по сохранению допустимости
    при подстановке в каждый образ. *)
Lemma scoped_instance_compose : forall rho sigma,
    scoped_instance rho -> scoped_instance sigma ->
    scoped_instance (fun x => instance rho (sigma x)).
Proof.
  intros rho sigma R S x; apply instance_scoped; auto.
Qed.

(** Для проверки вхождения нам понадобится размер конечного дерева терма.
    Даже лист имеет положительный размер; это важно при сравнении с парой. *)
Fixpoint term_size (t : runtime_term) : nat :=
  match t with
  | Con a b => S (term_size a + term_size b)
  | _ => 1
  end.

(** Замена одной переменной другой сохраняет размер терма; индукция по терму. *)
Lemma root_rename_size : forall old fresh t,
    term_size (instance (root_rename old fresh) t) = term_size t.
Proof.
  intros old fresh t; induction t as [v|v|z|c|a IHa b IHb]; simpl.
  - unfold root_rename; destruct (variable_eq_dec v old); reflexivity.
  - reflexivity.
  - destruct z.
  - reflexivity.
  - now rewrite IHa, IHb.
Qed.

(** Как и размер, ограниченность индексов сохраняется при применении
    [root_rename], если идентификатор нового имени ниже той же границы.
    Индукция по терму разбирает переменную и компоненты пары. *)
Lemma root_rename_ids_below : forall t old fresh n,
    ids_below n t -> fst fresh < n ->
    ids_below n (instance (root_rename old fresh) t).
Proof.
  induction t as [v|v|z|c|a IH b IH']; intros old fresh n T F; simpl in *.
  - unfold root_rename. destruct (variable_eq_dec v old); simpl in *;
      unfold ids_below in *; simpl in *; intros i [<-|[]]; auto.
  - exact T.
  - destruct z.
  - exact T.
  - apply ids_below_pair in T as [A B]. apply ids_below_pair; split; auto.
Qed.

(** Теперь можно говорить и о самом вхождении: логическая переменная входит
    в себя и в пару, если входит хотя бы в одну её компоненту. Eigen-переменные
    и константы таких вхождений не создают. *)
Inductive occurs (x : variable) : runtime_term -> Prop :=
| Occurs_variable : occurs x (LVar x)
| Occurs_left : forall a b, occurs x a -> occurs x (Con a b)
| Occurs_right : forall a b, occurs x b -> occurs x (Con a b).

(** Ни одна отслеживаемая логическая переменная не встречается в
    runtime-терме. Это условие не запрещает eigen-переменные с теми же
    числовыми компонентами. *)
Definition rt_absent (vs : list variable) (t : runtime_term) : Prop :=
  forall v, In v vs -> ~ occurs v t.

(** Отсутствие в паре распадается на компоненты. *)
Lemma rt_absent_con : forall vs a b,
    rt_absent vs (Con a b) -> rt_absent vs a /\ rt_absent vs b.
Proof.
  intros vs a b H; split; intros v I O.
  - apply (H v I); now apply Occurs_left.
  - apply (H v I); now apply Occurs_right.
Qed.

(** Отсутствие отслеживаемых имён в [LVar x] влечёт [x ∉ vs]. *)
Lemma rt_absent_var_inv : forall vs x,
    rt_absent vs (LVar x) -> ~ In x vs.
Proof.
  intros vs x H I; apply (H x I); constructor.
Qed.

(** Отсутствие сохраняется при переходе к подсписку отслеживаемых имён. *)
Lemma rt_absent_mono : forall vs ws t,
    (forall v, In v ws -> In v vs) -> rt_absent vs t -> rt_absent ws t.
Proof.
  intros vs ws t S A v I; apply (A v (S v I)).
Qed.


(** На runtime-термах принадлежность списку поддержки равносильна
    индуктивному вхождению логической переменной. *)
Lemma runtime_support_occurs : forall (t : runtime_term) (x : variable),
    In x (term_logical_support t) <-> occurs x t.
Proof.
  induction t as [y|y|z|c|a IHa b IHb]; intros x; simpl.
  - split.
    + intros [E|[]]; subst; constructor.
    + intro H; inversion H; subst; auto.
  - split; [contradiction|intro H; inversion H].
  - destruct z.
  - split; [contradiction|intro H; inversion H].
  - rewrite in_app_iff, IHa, IHb. split.
    + intros [H|H]; [now apply Occurs_left|now apply Occurs_right].
    + intro H; inversion H; subst; auto.
Qed.

(** Теперь опишем действие переименования на вхождения. Каждое исходное
    вхождение сохраняется с соответствующим изменением имени; индукция следует
    пути вхождения в терме. Свежесть нового имени здесь не требуется. *)
Lemma occurs_root_rename : forall t old fresh v,
    occurs v t ->
    occurs (if variable_eq_dec v old then fresh else v)
      (instance (root_rename old fresh) t).
Proof.
  intros t old fresh v O; induction O; simpl.
  - unfold root_rename; destruct (variable_eq_dec v old); constructor.
  - now apply Occurs_left.
  - now apply Occurs_right.
Qed.

(** Обратно, каждое вхождение после переименования происходит из некоторого
    исходного вхождения. Без условия свежести разные исходные имена могут иметь
    один образ. Индукция по терму восстанавливает исходное имя и его образ. *)
Lemma occurs_root_rename_inv : forall t old fresh v,
    occurs v (instance (root_rename old fresh) t) ->
    exists w, occurs w t /\
      v = (if variable_eq_dec w old then fresh else w).
Proof.
  induction t as [w|w|z|c|a IH b IH']; intros old fresh v O; simpl in O.
  - unfold root_rename in O. destruct (variable_eq_dec w old) as [E|E].
    + subst w. inversion O; subst. exists old; split; [constructor|].
      destruct (variable_eq_dec old old); congruence.
    + inversion O; subst. exists w; split; [constructor|].
      destruct (variable_eq_dec w old); congruence.
  - inversion O.
  - destruct z.
  - inversion O.
  - inversion O; subst.
    + match goal with H : occurs v (instance _ a) |- _ =>
        destruct (IH old fresh v H) as [w [W E]] end.
      exists w; split; [now apply Occurs_left|exact E].
    + match goal with H : occurs v (instance _ b) |- _ =>
        destruct (IH' old fresh v H) as [w [W E]] end.
      exists w; split; [now apply Occurs_right|exact E].
Qed.

(** Свяжем вхождение с введёнными ранее границами: идентификатор встречающейся
    переменной входит в список идентификаторов терма. *)
Lemma occurs_id_in_term_ids : forall t x,
    occurs x t -> In (fst x) (term_ids t).
Proof.
  intros t x H; induction H; simpl; auto using in_or_app.
Qed.

(** Уровень входящей переменной не превышает уровня допустимого терма;
    индукция по свидетельству вхождения спускается по парам. *)
Lemma occurs_scoped : forall t k y,
    scoped_term k t -> occurs y t -> snd y <= k.
Proof.
  intros t k y S O; induction O; simpl in S; intuition.
Qed.

(** Поддержка допустимого runtime-терма содержится в прямоугольнике
    его границы и уровня. *)
Lemma runtime_support_rectangle : forall t n level x,
    proof_term n level t -> In x (term_logical_support t) ->
    In x (variable_rectangle n level).
Proof.
  intros t n level x [IDs Scope] Member.
  apply runtime_support_occurs in Member.
  apply variable_rectangle_member.
  - apply IDs. now apply occurs_id_in_term_ids.
  - eapply occurs_scoped; eassumption.
Qed.

(** Размер любого терма положителен: каждый конструктор добавляет единицу. *)
Lemma term_size_positive : forall t, 0 < term_size t.
Proof.
  destruct t; simpl; lia.
Qed.

(** Если переменная входит в терм, её образ не больше результата подстановки;
    индукция по вхождению учитывает положительный размер соседнего подтерма. *)
Lemma instance_occurs_size : forall x t rho,
    occurs x t -> term_size (rho x) <= term_size (instance rho t).
Proof.
  intros x t rho H; induction H; simpl.
  - reflexivity.
  - pose proof (term_size_positive (instance rho b)); lia.
  - pose proof (term_size_positive (instance rho a)); lia.
Qed.

(** Образ переменной не может совпадать с образом содержащей её пары:
    иначе оценка размеров и положительность второго компонента противоречат
    друг другу. *)
Lemma instance_occurs_pair : forall x a b rho,
    occurs x (Con a b) -> rho x <> instance rho (Con a b).
Proof.
  intros x a b rho H E; inversion H as [|a' b' Hocc|a' b' Hocc]; subst.
  - pose proof (instance_occurs_size _ _ rho Hocc) as Hsize.
    pose proof (term_size_positive (instance rho b)).
    rewrite E in Hsize; simpl in Hsize; lia.
  - pose proof (instance_occurs_size _ _ rho Hocc) as Hsize.
    pose proof (term_size_positive (instance rho a)).
    rewrite E in Hsize; simpl in Hsize; lia.
Qed.

(** Вставка runtime-терма в терм с произвольным типом связанных имён. *)
Fixpoint lift_runtime {B} (t : runtime_term) : term B :=
  match t with
  | LVar x => LVar x
  | EVar x => EVar x
  | BVar x => match x with end
  | Cst c => Cst c
  | Con a b => Con (lift_runtime a) (lift_runtime b)
  end.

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

(** Инстанцирование вставленного runtime-терма не зависит от окружения. *)
Lemma instantiate_lift_runtime : forall B (env : environment B) t,
    instantiate env (lift_runtime t) = t.
Proof.
  intros B env t; induction t as [x|x|x|c|a IHa b IHb];
    simpl; try reflexivity.
  - destruct x.
  - now rewrite IHa, IHb.
Qed.

(** Подстановка действует на свободные логические переменные, но оставляет
    связанные имена и eigen-переменные неизменными. *)
Fixpoint solution_term {B} (rho : variable -> runtime_term) (t : term B)
    : term B :=
  match t with
  | LVar x => lift_runtime (rho x)
  | EVar x => EVar x
  | BVar x => BVar x
  | Cst c => Cst c
  | Con a b => Con (solution_term rho a) (solution_term rho b)
  end.

(** Для любой подстановки логических переменных стандартная операция
    [solution_term] на runtime-терме совпадает с [instance]. *)
Lemma solution_term_runtime : forall (rho : variable -> runtime_term)
    (t : runtime_term),
  solution_term rho t = instance rho t.
Proof.
  intros rho t; induction t as [x|x|z|c|a IHa b IHb]; simpl;
    unfold instance; simpl; try reflexivity.
  - rewrite lift_runtime_runtime. reflexivity.
  - destruct z.
  - now rewrite IHa, IHb.
Qed.

(** Тождественное решение не меняет терм, включая связанные имена. *)
Lemma solution_term_identity : forall B (t : term B),
    solution_term (fun x => LVar x) t = t.
Proof. intros B t; induction t; simpl; congruence. Qed.

(** Решение преобразует и лексическое окружение, а не только формулу. *)
Definition solution_environment {B} (rho : variable -> runtime_term)
    (env : environment B) : environment B := fun x => instance rho (env x).

(** ** Границы образов решения

    Сначала ограничим образы заданного списка имён. Прямоугольник даёт
    границу для всех допустимых исходных имён сразу, в том числе если
    не перечислены имена, чьи значения хранит окружение. *)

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
    scoped_instance rho -> proof_term n level t ->
    proof_term (open_rectangle_bound n level rho) level (instance rho t).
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

(** Раскрытие преобразованного терма и окружения совпадает с применением
    решения к раскрытому исходному терму. Индукция по терму использует
    [instantiate_lift_runtime] для образа логической переменной; случай
    связанной переменной следует из преобразования окружения. *)
Lemma instantiate_solution_term : forall B (env : environment B) rho t,
    instantiate (solution_environment rho env) (solution_term rho t) =
      instance rho (instantiate env t).
Proof.
  intros B env rho t; induction t; simpl; try reflexivity.
  - apply instantiate_lift_runtime.
  - now rewrite IHt1, IHt2.
Qed.

(** Логические имена используемых значений окружения входят в список
    наблюдаемых переменных. *)
Definition environment_support_in {B} (env : environment B)
    (used : list B) observed :=
  forall b, In b used -> support_in (term_logical_support (env b)) observed.
