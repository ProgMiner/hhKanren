From Stdlib Require Import List Lia Setoid.
Import ListNotations.
Require Import Terms Kripke Pure.PureFormulas.
Require Rule.RuleFormulas Rule.RuleTranslation.

Module RF := RuleFormulas.
Module RT := RuleTranslation.

(** * Открытие связанных имён и телескоп свежих переменных

    Этот слой определяет синтаксическое открытие связанных имён формул
    расширенного синтаксиса [RuleFormulas] подстановкой runtime-термов:
    одиночное открытие внешнего связанного имени (под квантором
    существования или общности, а также внешнего слоя конструкции [GRule])
    и телескопическое открытие всех [n] имён посылки и заключения [GRule].
    Типизированные связанные имена делают подстановку заведомо
    capture-avoiding: новые связанные имена кванторов внутри формулы
    представлены новыми слоями [option], поэтому заменяется ровно тот слой,
    который соответствует открываемому связанному имени, а вложенные [GRule]
    корректно обрабатываются частичным отображением, спускающимся через
    [n] слоёв их собственных связанных имён. Доказываются сохранение
    корректности формул и согласованность с прямой семантикой
    [RuleTranslation.rule_forces_goal]. *)

(** ** Частичные отображения связанных имён

    Открытие подставляет runtime-терм вместо ровно одного класса имён;
    остальные имена сохраняются. Такое отображение удобно представлять
    частичной функцией [pm : B -> option C]: [None] означает «заменить лист
    вставленным runtime-термом», [Some c] — «переименовать в [c]». *)

(** Поднятие частичного отображения под один квантор: новое связанное имя
    [None] сохраняется, прежние имена обрабатываются рекурсивно, а результат
    поднимается ещё одним слоем [Some]. *)
Definition lift_pmap {B C} (pm : B -> option C) : option B -> option (option C) :=
  fun x => match x with
           | None => Some None
           | Some y => match pm y with
                       | None => None
                       | Some c => Some (Some c)
                       end
           end.

(** Поднятие частичного отображения через [n] слоёв телескопа [binders n B]:
    каждый внешний слой сохраняется, на глубине [n] действует [pm]. *)
Fixpoint binders_pmap {B C} (n : nat) (pm : B -> option C)
    : RF.binders n B -> option (RF.binders n C) :=
  match n with
  | O => pm
  | S n' => fun x => match x with
                     | None => Some None
                     | Some y => match binders_pmap n' pm y with
                                 | None => None
                                 | Some c => Some (Some c)
                                 end
                     end
  end.

(** [binders_pmap (S n')] совпадает с поднятием [binders_pmap n'] через
    [lift_pmap]: обе функции сохраняют внешнее имя и рекурсивно обрабатывают
    внутреннее. Равенство доказывается рефлексивностью по совпадению
    вычислений и используется в согласовании оценок для семантики. *)
Lemma binders_pmap_succ : forall B C (pm : B -> option C) n',
  binders_pmap (S n') pm = lift_pmap (binders_pmap n' pm).
Proof. reflexivity. Qed.

(** ** Открытие термов

    Заменяемые листья [BVar b] с [pm b = None] превращаются во вставленный
    runtime-терм [lift_runtime t]; остальные связанные имена переименовываются
    по [pm], свободные переменные и конструкторы сохраняются. *)
Fixpoint rename_open_term {B C} (pm : B -> option C) (t : runtime_term)
    (u : term B) : term C :=
  match u with
  | LVar x => LVar x
  | EVar x => EVar x
  | BVar b => match pm b with
              | None => lift_runtime t
              | Some c => BVar c
              end
  | Cst c => Cst c
  | Con a b => Con (rename_open_term pm t a) (rename_open_term pm t b)
  end.

(** Корректность вставленного runtime-терма совпадает с его корректностью
    как терма без связанных имён: вложение [lift_runtime] сохраняет обе
    компоненты определения [runtime_wf]. Индукция разбирает конструкторы
    терма; список идентификаторов пары раскладывается по компонентам. *)
Lemma formula_term_wf_lift_runtime : forall B n level (t : runtime_term),
  formula_term_wf n level (@lift_runtime B t) <->
  PureFormulas.runtime_wf n level t.
Proof.
  intros B n level t; induction t as [x|x|x|c|a IHa b IHb];
    unfold PureFormulas.runtime_wf in *; simpl in *.
  - split.
    + intros [A L]; split; [|exact L]. intros i [E|[]]; subst; exact A.
    + intros [A L]; split; auto. apply (A (fst x)); simpl; auto.
  - split.
    + intros [A L]; split; [|exact L]. intros i [E|[]]; subst; exact A.
    + intros [A L]; split; auto. apply (A (fst x)); simpl; auto.
  - destruct x.
  - split; [intros _; split; [intros i []|exact I]|intros _; exact I].
  - split.
    + intros [FA FB]; split.
      * intros i IAB. apply in_app_or in IAB. destruct IAB as [IA|IB].
        -- exact (proj1 (proj1 IHa FA) i IA).
        -- exact (proj1 (proj1 IHb FB) i IB).
      * split; [exact (proj2 (proj1 IHa FA))|exact (proj2 (proj1 IHb FB))].
    + intros [AB [SA SB]]; split.
      * apply (proj2 IHa). split; [|exact SA].
        intros i IA. exact (AB i (in_or_app _ _ _ (or_introl IA))).
      * apply (proj2 IHb). split; [|exact SB].
        intros i IB. exact (AB i (in_or_app _ _ _ (or_intror IB))).
Qed.

(** Открытый терм корректен, если корректен вставляемый runtime-терм:
    заменяемый лист обрабатывается предыдущей леммой, а сохранённые
    связанные имена корректны тривиально. *)
Lemma rename_open_term_wf : forall B C (pm : B -> option C)
    (t : runtime_term) n level,
  PureFormulas.runtime_wf n level t ->
  forall u : term B,
    formula_term_wf n level u ->
    formula_term_wf n level (rename_open_term pm t u).
Proof.
  intros B C pm t n level RW u; induction u as [x|x|b|c|a IHa b' IHb];
    simpl in *; intros W; auto.
  - destruct (pm b) as [c|].
    + exact I.
    + apply (proj2 (formula_term_wf_lift_runtime C n level t)); exact RW.
  - destruct W as [Wa Wb]; split; auto.
Qed.

(** Открытие не меняет термов без связанных имён: вставленный runtime-терм
    не содержит связанных листьев, поэтому его повторный проход любым
    частичным отображением тождественен. Индукция по строению терма. *)
Lemma rename_open_term_lift_runtime : forall B C (pm : B -> option C)
    (t : runtime_term) (u : runtime_term),
  rename_open_term pm t (@lift_runtime B u) = lift_runtime u.
Proof.
  intros B C pm t u; induction u as [x|x|x|c|a IHa b IHb]; simpl;
    try reflexivity.
  - destruct x.
  - now rewrite IHa, IHb.
Qed.

(** ** Открытие целей и программных формул

    Открытие действует конструктор в конструктор. Под квантором частичное
    отображение поднимается через [lift_pmap], поэтому связанное имя
    квантора сохраняется, а открываемое имя оказывается на новой глубине.
    В конструкции [GRule] запрос и продолжение открываются исходным
    отображением (они находятся вне области связанных имён), а посылка и
    заключение — отображением [binders_pmap n pm], спускающимся через [n]
    собственных связанных имён конструкции до открываемого внешнего слоя. *)
Fixpoint rename_open_goal {B C} (pm : B -> option C) (t : runtime_term)
    (g : RF.goal B) : RF.goal C :=
  (match g in RF.goal B return (B -> option C) -> runtime_term -> RF.goal C with
  | RF.GAtom p u => fun pm t => RF.GAtom p (rename_open_term pm t u)
  | RF.GEq a b => fun pm t =>
      RF.GEq (rename_open_term pm t a) (rename_open_term pm t b)
  | RF.GTrue => fun _ _ => RF.GTrue
  | RF.GFalse => fun _ _ => RF.GFalse
  | RF.GAnd a b => fun pm t =>
      RF.GAnd (rename_open_goal pm t a) (rename_open_goal pm t b)
  | RF.GOr a b => fun pm t =>
      RF.GOr (rename_open_goal pm t a) (rename_open_goal pm t b)
  | RF.GExists a => fun pm t => RF.GExists (rename_open_goal (lift_pmap pm) t a)
  | RF.GForall a => fun pm t => RF.GForall (rename_open_goal (lift_pmap pm) t a)
  | RF.GImplies d a => fun pm t =>
      RF.GImplies (rename_open_clause pm t d) (rename_open_goal pm t a)
  | RF.GRule q n a d k => fun pm t =>
      RF.GRule (rename_open_goal pm t q) n
        (rename_open_goal (binders_pmap n pm) t a)
        (rename_open_clause (binders_pmap n pm) t d)
        (rename_open_goal pm t k)
  end) pm t
(** Открытие программной формулы взаимно с открытием цели. *)
with rename_open_clause {B C} (pm : B -> option C) (t : runtime_term)
    (d : RF.clause B) : RF.clause C :=
  (match d in RF.clause B return (B -> option C) -> runtime_term -> RF.clause C with
  | RF.DAtom p u => fun pm t => RF.DAtom p (rename_open_term pm t u)
  | RF.DImplies g p u => fun pm t =>
      RF.DImplies (rename_open_goal pm t g) p (rename_open_term pm t u)
  | RF.DForall d => fun pm t => RF.DForall (rename_open_clause (lift_pmap pm) t d)
  | RF.DAnd d e => fun pm t =>
      RF.DAnd (rename_open_clause pm t d) (rename_open_clause pm t e)
  end) pm t.

(** ** Сохранение корректности формул *)

(** Открытие с любым частичным отображением сохраняет корректность цели и
    программной формулы, если корректен вставляемый runtime-терм: под
    кванторами поднятое отображение действует на подформуле по гипотезе
    индукции, а для посылки и заключения [GRule] — по гипотезе для типа
    [binders n B] с отображением [binders_pmap n pm]. *)
Theorem rename_open_wf :
  (forall B (g : RF.goal B), forall C (pm : B -> option C)
      (t : runtime_term) n level,
    PureFormulas.runtime_wf n level t ->
    RF.goal_wf n level g ->
    RF.goal_wf n level (rename_open_goal pm t g)) /\
  (forall B (d : RF.clause B), forall C (pm : B -> option C)
      (t : runtime_term) n level,
    PureFormulas.runtime_wf n level t ->
    RF.clause_wf n level d ->
    RF.clause_wf n level (rename_open_clause pm t d)).
Proof.
  apply RF.formula_mutual_ind.
  - intros B p u C pm t n level RW W.
    exact (rename_open_term_wf B C pm t n level RW _ W).
  - intros B a b C pm t n level RW [Wa Wb].
    split; apply rename_open_term_wf; auto.
  - intros B C pm t n level RW _. exact I.
  - intros B C pm t n level RW _. exact I.
  - intros B a Ha b Hb C pm t n level RW [W1 W2]. split; auto.
  - intros B a Ha b Hb C pm t n level RW [W1 W2]. split; auto.
  - intros B a Ha C pm t n level RW W.
    exact (Ha (option C) (lift_pmap pm) t n level RW W).
  - intros B a Ha C pm t n level RW W.
    exact (Ha (option C) (lift_pmap pm) t n level RW W).
  - intros B d Hd a Ha C pm t n level RW [Wd Wa]. split; auto.
  - intros B q Hq n a Ha d Hd k Hk C pm t n' level RW [Wq [Wa [Wd Wk]]].
    repeat split; auto.
  - intros B p u C pm t n level RW W.
    exact (rename_open_term_wf B C pm t n level RW _ W).
  - intros B g Hg p u C pm t n level RW [Wg Wu]. split; auto.
    apply rename_open_term_wf; auto.
  - intros B d Hd C pm t n level RW W.
    exact (Hd (option C) (lift_pmap pm) t n level RW W).
  - intros B d Hd e He C pm t n level RW [Wd We]. split; auto.
Qed.

(** ** Единичное открытие внешнего связанного имени

    Частный случай для открытия внешнего слоя [option]: отображение
    тождественно сохраняет [Some]-имена, а [None] заменяется вставленным
    runtime-термом. Именно эта операция соответствует выходу из-под
    квантора [GExists]/[GForall]/[DForall] или открытию внешнего слоя
    внешнего [GRule]. *)
Definition open_goal {B} (t : runtime_term) (g : RF.goal (option B))
    : RF.goal B :=
  rename_open_goal (fun x => x) t g.

(** Взаимный вариант единичного открытия для программных формул. *)
Definition open_clause {B} (t : runtime_term) (d : RF.clause (option B))
    : RF.clause B :=
  rename_open_clause (fun x => x) t d.

(** Единичное открытие сохраняет корректность цели. *)
Lemma open_goal_wf : forall B (t : runtime_term) (g : RF.goal (option B))
    n level,
  PureFormulas.runtime_wf n level t ->
  RF.goal_wf n level g -> RF.goal_wf n level (open_goal t g).
Proof.
  intros B t g n level RW W.
  exact (proj1 rename_open_wf (option B) g B (fun x => x) t n level RW W).
Qed.

(** Единичное открытие сохраняет корректность программной формулы. *)
Lemma open_clause_wf : forall B (t : runtime_term) (d : RF.clause (option B))
    n level,
  PureFormulas.runtime_wf n level t ->
  RF.clause_wf n level d -> RF.clause_wf n level (open_clause t d).
Proof.
  intros B t d n level RW W.
  exact (proj2 rename_open_wf (option B) d B (fun x => x) t n level RW W).
Qed.

(** ** Телескоп свежих переменных

    Конструкция [GRule query n premise conclusion continuation] связывает
    [n] имён посылки и заключения, не затрагивая запрос и продолжение.
    Их открытие — телескоп из [n] runtime-термов (свежих переменных):
    внешний слой [binders n B] получает голову списка, каждый следующий
    слой — следующий элемент. При исчерпании списка вставляется явно
    заданный термин по умолчанию [dflt]; леммы корректности требуют
    длины списка не меньше [n] (и корректности [dflt]), а семантика
    верна безусловно. *)
Fixpoint open_telescope_goal {B} (dflt : runtime_term)
    (ts : list runtime_term) (n : nat)
    : RF.goal (RF.binders n B) -> RF.goal B :=
  match n with
  | O => fun g => g
  | S n' => fun g => open_telescope_goal dflt (tl ts) n'
      (open_goal (hd dflt ts) g)
  end.

(** Телескопическое открытие программной формулы: тот же спуск по слоям
    [binders n B] с единичным открытием каждого слоя. *)
Fixpoint open_telescope_clause {B} (dflt : runtime_term)
    (ts : list runtime_term) (n : nat)
    : RF.clause (RF.binders n B) -> RF.clause B :=
  match n with
  | O => fun d => d
  | S n' => fun d => open_telescope_clause dflt (tl ts) n'
      (open_clause (hd dflt ts) d)
  end.

(** Пустой телескоп ничего не открывает: формула при пустом наборе слоёв
    возвращается без изменений. *)
Lemma open_telescope_goal_zero : forall B (dflt : runtime_term)
    (ts : list runtime_term) (g : RF.goal B),
  open_telescope_goal dflt ts 0 g = g.
Proof. reflexivity. Qed.

(** Аналогичное тождество для программной формулы. *)
Lemma open_telescope_clause_zero : forall B (dflt : runtime_term)
    (ts : list runtime_term) (d : RF.clause B),
  open_telescope_clause dflt ts 0 d = d.
Proof. reflexivity. Qed.

(** Константа, вставляемая при исчерпании списка, корректна при любых
    границе и уровне: идентификаторов у неё нет, ограничение области
    уровня тривиально. *)
Lemma runtime_wf_cst : forall n level (c : nat),
  PureFormulas.runtime_wf n level (Cst c).
Proof.
  intros n level c. unfold PureFormulas.runtime_wf; simpl.
  split; [intros i []|exact I].
Qed.

(** Голова непустого корректного списка остаётся корректным runtime-термом;
    для пустого списка голова равна явно заданному терму по умолчанию, чья
    корректность предъявляется отдельно. Тем самым выбор значения по
    умолчанию виден на каждом вызове и не зависит от скрытых констант. *)
Lemma runtime_wf_hd_default : forall n level (dflt : runtime_term)
    (ts : list runtime_term),
  PureFormulas.runtime_wf n level dflt ->
  Forall (PureFormulas.runtime_wf n level) ts ->
  PureFormulas.runtime_wf n level (hd dflt ts).
Proof.
  intros n level dflt ts D F. destruct ts as [|t0 ts'].
  - exact D.
  - exact (Forall_inv F).
Qed.

(** Хвост корректного списка сохраняет корректность всех своих элементов. *)
Lemma runtime_wf_tl : forall n level (ts : list runtime_term),
  Forall (PureFormulas.runtime_wf n level) ts ->
  Forall (PureFormulas.runtime_wf n level) (tl ts).
Proof.
  intros n level ts F. destruct ts as [|t0 ts'].
  - exact F.
  - exact (Forall_inv_tail F).
Qed.

(** Телескопическое открытие сохраняет корректность цели, если список
    свежих переменных достаточно длинен и все его элементы корректны:
    индукция по числу слоёв опирается на единичное открытие головы и
    гипотезу индукции для хвоста. *)
Lemma open_telescope_goal_wf : forall B (dflt : runtime_term)
    (ts : list runtime_term) n (g : RF.goal (RF.binders n B)) bound level,
  n <= length ts ->
  PureFormulas.runtime_wf bound level dflt ->
  Forall (PureFormulas.runtime_wf bound level) ts ->
  RF.goal_wf bound level g ->
  RF.goal_wf bound level (open_telescope_goal dflt ts n g).
Proof.
  intros B dflt ts n g bound level Len D F W. revert ts g Len F W.
  induction n as [|n IHn]; intros ts g Len F W.
  - exact W.
  - cbn [open_telescope_goal tl hd]. apply IHn.
    + destruct ts as [|t0 ts']; simpl in *; lia.
    + destruct ts as [|t0 ts']; [exact F|].
      exact (Forall_inv_tail F).
    + destruct ts as [|t0 ts']; simpl in Len; [lia|].
      exact (open_goal_wf (RF.binders n B) t0 g bound level
        (Forall_inv F) W).
Qed.

(** Телескопическое открытие сохраняет корректность программной формулы
    при тех же условиях на список свежих переменных. *)
Lemma open_telescope_clause_wf : forall B (dflt : runtime_term)
    (ts : list runtime_term) n (d : RF.clause (RF.binders n B)) bound level,
  n <= length ts ->
  PureFormulas.runtime_wf bound level dflt ->
  Forall (PureFormulas.runtime_wf bound level) ts ->
  RF.clause_wf bound level d ->
  RF.clause_wf bound level (open_telescope_clause dflt ts n d).
Proof.
  intros B dflt ts n d bound level Len D F W. revert ts d Len F W.
  induction n as [|n IHn]; intros ts d Len F W.
  - exact W.
  - cbn [open_telescope_clause tl hd]. apply IHn.
    + destruct ts as [|t0 ts']; simpl in *; lia.
    + destruct ts as [|t0 ts']; [exact F|].
      exact (Forall_inv_tail F).
    + destruct ts as [|t0 ts']; simpl in Len; [lia|].
      exact (open_clause_wf (RF.binders n B) t0 d bound level
        (Forall_inv F) W).
Qed.

(** ** Согласованность с семантикой

    Фиксируем модель Крипке и покажем, что открытие формулы соответствует
    оценке её связанных имён значениями вставленных runtime-термов:
    истинность открытой формулы при оценке [sigma] равносильна истинности
    исходной формулы при оценке, где каждое открываемое имя обозначает
    значение своего образа в [sigma]. *)
Section Semantics.
  Context (M : kripke_model).

  (** Значение вставленного runtime-терма не зависит от связанных имён
      оценки, поэтому вложение [lift_runtime] вычисляется как [eval_runtime].
      Индукция повторяет структуру терма; пустого разбора связанных имён
      здесь не требуется. *)
  Lemma eval_lift_runtime : forall B (sigma : valuation M B)
      (t : runtime_term),
    eval M sigma (lift_runtime t) = eval_runtime M sigma t.
  Proof.
    intros B sigma t; induction t as [x|x|x|c|a IHa b IHb];
      simpl; try reflexivity.
    - destruct x.
    - now rewrite IHa, IHb.
  Qed.

  (** Согласованность оценок для открытия: свободные переменные совпадают,
      сохраняемое связанное имя [pm b = Some c] обозначает в исходной оценке
      то же значение, что [c] в целевой, а заменяемое имя [pm b = None]
      обозначает в исходной оценке значение вставленного терма в целевой. *)
  Definition open_agree {B C} (pm : B -> option C) (t : runtime_term)
      (rho : valuation M B) (sigma : valuation M C) : Prop :=
    (forall x, logical_value M sigma x = logical_value M rho x) /\
    (forall x, eigen_value M sigma x = eigen_value M rho x) /\
    (forall b, match pm b with
               | None => bound_value M rho b = eval_runtime M sigma t
               | Some c => bound_value M rho b = bound_value M sigma c
               end).

  (** Добавление одного значения новой связанной переменной сохраняет
      согласованность: новое имя получает общее значение с обеих сторон,
      прежние имена проходят через поднятое отображение, а значение
      вставленного терма не меняется при расширении оценки. *)
  Lemma open_agree_lift {B C} {pm : B -> option C} {t : runtime_term}
      {rho : valuation M B} {sigma : valuation M C}
      (H : open_agree pm t rho sigma) (x : individual M) :
    open_agree (lift_pmap pm) t (extend M x rho) (extend M x sigma).
  Proof.
    destruct H as [L [E B']]; split; [|split].
    - intros x0; simpl; exact (L x0).
    - intros x0; simpl; exact (E x0).
    - intros [b|]; simpl.
      + pose proof (B' b) as Hb. destruct (pm b) as [c|];
          simpl in Hb |- *; rewrite ?eval_runtime_extend; auto.
      + reflexivity.
  Qed.

  (** Согласованность поднимается через телескоп [binders_valuation]:
      каждый слой телескопа получает общее значение, а на глубине [n]
      действует исходное отображение. Индукция по числу слоёв опирается
      на совпадение [binders_pmap (S n)] с поднятием [lift_pmap]. *)
  Lemma open_agree_binders {B C} {pm : B -> option C} {t : runtime_term}
      {rho : valuation M B} {sigma : valuation M C}
      (H : open_agree pm t rho sigma) n (f : nat -> individual M) :
    open_agree (binders_pmap n pm) t
      (RT.binders_valuation M n f rho) (RT.binders_valuation M n f sigma).
  Proof.
    revert n f; induction n as [|n IHn]; intros f.
    - exact H.
    - rewrite binders_pmap_succ.
      exact (open_agree_lift (IHn (fun i => f (S i))) (f 0)).
  Qed.

  (** При согласованных оценках открытие терма сохраняет его значение:
      заменяемый лист обозначает значение вставленного терма по условию
      согласованности, сохранённые имена совпадают по построению. *)
  Lemma rename_open_term_eval {B C} {pm : B -> option C} {t : runtime_term}
      {u : term B} {rho : valuation M B} {sigma : valuation M C}
      (H : open_agree pm t rho sigma) :
    eval M sigma (rename_open_term pm t u) = eval M rho u.
  Proof.
    destruct H as [L [E B']]; induction u as [x|x|b|c|a IHa b' IHb];
      simpl.
    - exact (L x).
    - exact (E x).
    - pose proof (B' b) as Hb. destruct (pm b) as [c|]; simpl in Hb |- *.
      + exact (eq_sym Hb).
      + rewrite eval_lift_runtime. exact (eq_sym Hb).
    - reflexivity.
    - now rewrite IHa, IHb.
  Qed.

  (** Открытие формулы семантически верно: истинность открытой цели или
      программной формулы при целевой оценке равносильна истинности
      исходной формулы при исходной оценке. Доказательство — взаимная
      индукция; под каждым квантором согласованность восстанавливается для
      расширенных оценок и поднятого отображения, а для посылки и
      заключения [GRule] — для оценок [binders_valuation] и отображения
      [binders_pmap]. *)
  Theorem rename_open_semantics :
    (forall B (g : RF.goal B) C (pm : B -> option C) (t : runtime_term)
        (rho : valuation M B) (sigma : valuation M C),
      open_agree pm t rho sigma ->
      forall w, RT.rule_forces_goal M w sigma (rename_open_goal pm t g) <->
                RT.rule_forces_goal M w rho g) /\
    (forall B (d : RF.clause B) C (pm : B -> option C) (t : runtime_term)
        (rho : valuation M B) (sigma : valuation M C),
      open_agree pm t rho sigma ->
      forall w, RT.rule_forces_clause M w sigma (rename_open_clause pm t d) <->
                RT.rule_forces_clause M w rho d).
  Proof.
    apply RF.formula_mutual_ind.
    - intros B p u C0 pm t rho sigma AG w.
      cbn [RT.rule_forces_goal rename_open_goal].
      now rewrite (rename_open_term_eval AG).
    - intros B a b C0 pm t rho sigma AG w.
      cbn [RT.rule_forces_goal rename_open_goal].
      rewrite !(rename_open_term_eval AG). reflexivity.
    - intros B C0 pm t rho sigma AG w. reflexivity.
    - intros B C0 pm t rho sigma AG w. reflexivity.
    - intros B a Ha b Hb C0 pm t rho sigma AG w; split.
      + intros [G1 G2]; split.
        * exact (proj1 (Ha C0 pm t rho sigma AG w) G1).
        * exact (proj1 (Hb C0 pm t rho sigma AG w) G2).
      + intros [G1 G2]; split.
        * exact (proj2 (Ha C0 pm t rho sigma AG w) G1).
        * exact (proj2 (Hb C0 pm t rho sigma AG w) G2).
    - intros B a Ha b Hb C0 pm t rho sigma AG w; split.
      + intros [G1|G2]; [left|right].
        * exact (proj1 (Ha C0 pm t rho sigma AG w) G1).
        * exact (proj1 (Hb C0 pm t rho sigma AG w) G2).
      + intros [G1|G2]; [left|right].
        * exact (proj2 (Ha C0 pm t rho sigma AG w) G1).
        * exact (proj2 (Hb C0 pm t rho sigma AG w) G2).
    - intros B a Ha C0 pm t rho sigma AG w; split.
      + intros [x [Dx G]]; exists x; split; [exact Dx|].
        exact (proj1 (Ha (option C0) (lift_pmap pm) t (extend M x rho)
          (extend M x sigma) (open_agree_lift AG x) w) G).
      + intros [x [Dx G]]; exists x; split; [exact Dx|].
        exact (proj2 (Ha (option C0) (lift_pmap pm) t (extend M x rho)
          (extend M x sigma) (open_agree_lift AG x) w) G).
    - intros B a Ha C0 pm t rho sigma AG w; split.
      + intros H' v x F Dx.
        exact (proj1 (Ha (option C0) (lift_pmap pm) t (extend M x rho)
          (extend M x sigma) (open_agree_lift AG x) v) (H' v x F Dx)).
      + intros H' v x F Dx.
        exact (proj2 (Ha (option C0) (lift_pmap pm) t (extend M x rho)
          (extend M x sigma) (open_agree_lift AG x) v) (H' v x F Dx)).
    - intros B d Hd a Ha C0 pm t rho sigma AG w; split; intros H' v F D.
      + exact (proj1 (Ha C0 pm t rho sigma AG v)
          (H' v F (proj2 (Hd C0 pm t rho sigma AG v) D))).
      + exact (proj2 (Ha C0 pm t rho sigma AG v)
          (H' v F (proj1 (Hd C0 pm t rho sigma AG v) D))).
    - intros B q Hq n a Ha d Hd k Hk C0 pm t rho sigma AG w; split.
      + intros [Q K]; split.
        * exact (proj1 (Hq C0 pm t rho sigma AG w) Q).
        * intros v F L.
          exact (proj1 (Hk C0 pm t rho sigma AG v)
            (K v F (fun u f S Ds A0 =>
              proj2 (Hd (RF.binders n C0) (binders_pmap n pm) t
                (RT.binders_valuation M n f rho)
                (RT.binders_valuation M n f sigma)
                (open_agree_binders AG n f) u)
              (L u f S Ds (proj1 (Ha (RF.binders n C0) (binders_pmap n pm) t
                (RT.binders_valuation M n f rho)
                (RT.binders_valuation M n f sigma)
                (open_agree_binders AG n f) u) A0))))).
      + intros [Q K]; split.
        * exact (proj2 (Hq C0 pm t rho sigma AG w) Q).
        * intros v F L.
          exact (proj2 (Hk C0 pm t rho sigma AG v)
            (K v F (fun u f S Ds A0 =>
              proj1 (Hd (RF.binders n C0) (binders_pmap n pm) t
                (RT.binders_valuation M n f rho)
                (RT.binders_valuation M n f sigma)
                (open_agree_binders AG n f) u)
              (L u f S Ds (proj2 (Ha (RF.binders n C0) (binders_pmap n pm) t
                (RT.binders_valuation M n f rho)
                (RT.binders_valuation M n f sigma)
                (open_agree_binders AG n f) u) A0))))).
    - intros B p u C0 pm t rho sigma AG w.
      cbn [RT.rule_forces_clause rename_open_clause].
      now rewrite (rename_open_term_eval AG).
    - intros B g Hg p u C0 pm t rho sigma AG w.
      cbn [RT.rule_forces_clause rename_open_clause].
      rewrite (rename_open_term_eval AG); split; intros H' v F G.
      + exact (H' v F (proj2 (Hg C0 pm t rho sigma AG v) G)).
      + exact (H' v F (proj1 (Hg C0 pm t rho sigma AG v) G)).
    - intros B d Hd C0 pm t rho sigma AG w; split.
      + intros H' v x F Dx.
        exact (proj1 (Hd (option C0) (lift_pmap pm) t (extend M x rho)
          (extend M x sigma) (open_agree_lift AG x) v) (H' v x F Dx)).
      + intros H' v x F Dx.
        exact (proj2 (Hd (option C0) (lift_pmap pm) t (extend M x rho)
          (extend M x sigma) (open_agree_lift AG x) v) (H' v x F Dx)).
    - intros B d Hd e He C0 pm t rho sigma AG w; split.
      + intros [D1 D2]; split.
        * exact (proj1 (Hd C0 pm t rho sigma AG w) D1).
        * exact (proj1 (He C0 pm t rho sigma AG w) D2).
      + intros [D1 D2]; split.
        * exact (proj2 (Hd C0 pm t rho sigma AG w) D1).
        * exact (proj2 (He C0 pm t rho sigma AG w) D2).
  Qed.

  (** Согласованность для единичного открытия: исходная оценка расширяется
      значением вставленного терма, вычисленным в целевой оценке; новое
      связанное имя обозначает это значение, прежние имена сохраняются.
      Условия проверяются разбором имени на внешний слой и глубинное. *)
  Lemma open_agree_outer {B} {t : runtime_term} {rho : valuation M B} :
    open_agree (fun x : option B => x) t
      (extend M (eval_runtime M rho t) rho) rho.
  Proof.
    split; [|split]; intros; try reflexivity.
    destruct b as [b|]; reflexivity.
  Qed.

  (** Единичное открытие семантически верно: истинность открытой цели при
      оценке [rho] равносильна истинности исходной цели при оценке, где
      новое связанное имя обозначает значение вставленного терма. *)
  Lemma open_goal_semantics : forall B (t : runtime_term)
      (g : RF.goal (option B)) (rho : valuation M B) w,
    RT.rule_forces_goal M w rho (open_goal t g) <->
    RT.rule_forces_goal M w (extend M (eval_runtime M rho t) rho) g.
  Proof.
    intros B t g rho w.
    exact (proj1 rename_open_semantics (option B) g B (fun x => x) t
      (extend M (eval_runtime M rho t) rho) rho open_agree_outer w).
  Qed.

  (** Взаимный вариант единичной семантики для программных формул. *)
  Lemma open_clause_semantics : forall B (t : runtime_term)
      (d : RF.clause (option B)) (rho : valuation M B) w,
    RT.rule_forces_clause M w rho (open_clause t d) <->
    RT.rule_forces_clause M w (extend M (eval_runtime M rho t) rho) d.
  Proof.
    intros B t d rho w.
    exact (proj2 rename_open_semantics (option B) d B (fun x => x) t
      (extend M (eval_runtime M rho t) rho) rho open_agree_outer w).
  Qed.

  (** Семантический двойник телескопического открытия: оценка, построенная
      рекурсией по числу слоёв, в точности повторяет рекурсию
      [open_telescope_goal]: внешний слой получает значение головы списка
       runtime-термов, внутренние слои — рекурсивное значение хвоста.
       При исчерпании списка используется заданный терм [dflt]. *)
  Fixpoint telescope_valuation {B} (dflt : runtime_term)
      (ts : list runtime_term) (n : nat) (rho : valuation M B) {struct n}
      : valuation M (RF.binders n B) :=
    match n as n0 return valuation M (RF.binders n0 B) with
    | O => rho
    | S n' => extend M (eval_runtime M rho (hd dflt ts))
        (telescope_valuation dflt (tl ts) n' rho)
    end.

  (** Свободные компоненты оценки [telescope_valuation] совпадают с
      исходной оценкой: телескоп добавляет только связанные значения. *)
  Lemma telescope_valuation_logical : forall B (dflt : runtime_term)
      (ts : list runtime_term) n (rho : valuation M B) x,
    logical_value M (telescope_valuation dflt ts n rho) x =
    logical_value M rho x.
  Proof.
    intros B dflt ts n; revert ts; induction n as [|n IHn]; intros ts rho x;
      simpl; auto.
  Qed.

  (** Eigen-компонента оценки [telescope_valuation] также совпадает с
      исходной оценкой. *)
  Lemma telescope_valuation_eigen : forall B (dflt : runtime_term)
      (ts : list runtime_term) n (rho : valuation M B) x,
    eigen_value M (telescope_valuation dflt ts n rho) x =
    eigen_value M rho x.
  Proof.
    intros B dflt ts n; revert ts; induction n as [|n IHn]; intros ts rho x;
      simpl; auto.
  Qed.

  (** Значение вставленного терма не меняется при переходе к оценке
      [telescope_valuation]. *)
  Lemma eval_runtime_telescope_valuation {B} (dflt : runtime_term)
      (ts : list runtime_term) n (rho : valuation M B) t :
    eval_runtime M (telescope_valuation dflt ts n rho) t =
    eval_runtime M rho t.
  Proof.
    exact (eval_runtime_logical_agrees M _ _ _ _ t
      (telescope_valuation_logical B dflt ts n rho)
      (telescope_valuation_eigen B dflt ts n rho)).
  Qed.

  (** Телескопическое открытие семантически верно: истинность открытой
      цели при оценке [rho] равносильна истинности исходной цели при оценке
      [telescope_valuation], где [i]-й слой обозначает значение [i]-го
      элемента списка свежих переменных. Индукция по числу слоёв опирается
      на единичную семантику и независимость значений вставленных термов
      от связанных имён оценки. *)
  Lemma open_telescope_goal_semantics : forall B (dflt : runtime_term)
      (ts : list runtime_term) n (g : RF.goal (RF.binders n B))
      (rho : valuation M B) w,
    RT.rule_forces_goal M w rho (open_telescope_goal dflt ts n g) <->
    RT.rule_forces_goal M w (telescope_valuation dflt ts n rho) g.
  Proof.
    intros B dflt ts n g rho w; revert ts g;
      induction n as [|n IHn]; intros ts g.
    - reflexivity.
    - destruct ts as [|t0 ts'].
      + cbn [open_telescope_goal tl hd].
        rewrite (IHn [] (open_goal dflt g)).
        rewrite open_goal_semantics.
        rewrite eval_runtime_telescope_valuation.
        reflexivity.
      + cbn [open_telescope_goal tl hd].
        rewrite (IHn ts' (open_goal t0 g)).
        rewrite open_goal_semantics.
        rewrite eval_runtime_telescope_valuation.
        reflexivity.
  Qed.

  (** Взаимный вариант телескопической семантики для программных формул. *)
  Lemma open_telescope_clause_semantics : forall B (dflt : runtime_term)
      (ts : list runtime_term) n (d : RF.clause (RF.binders n B))
      (rho : valuation M B) w,
    RT.rule_forces_clause M w rho (open_telescope_clause dflt ts n d) <->
    RT.rule_forces_clause M w (telescope_valuation dflt ts n rho) d.
  Proof.
    intros B dflt ts n d rho w; revert ts d;
      induction n as [|n IHn]; intros ts d.
    - reflexivity.
    - destruct ts as [|t0 ts'].
      + cbn [open_telescope_clause tl hd].
        rewrite (IHn [] (open_clause dflt d)).
        rewrite open_clause_semantics.
        rewrite eval_runtime_telescope_valuation.
        reflexivity.
      + cbn [open_telescope_clause tl hd].
        rewrite (IHn ts' (open_clause t0 d)).
        rewrite open_clause_semantics.
        rewrite eval_runtime_telescope_valuation.
        reflexivity.
  Qed.

End Semantics.
