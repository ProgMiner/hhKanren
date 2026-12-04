From Stdlib Require Import List Lia.
Require Import Terms.
Require TermBinders Rule.RuleFormulas.

Module RF := RuleFormulas.

(** * Связанные имена в формулах Rule

    Под одним квантором отображение поднимается на один слой [option].
    В [GRule] телескоп связан только в посылке и заключении. Открытие
    подставляет runtime-терм в выбранные листья; подстановка окружения
    допускает произвольный терм для каждого внешнего имени. *)

(** Формульное открытие использует термовое открытие и его сохранение
    корректности. *)
Notation lift_pmap :=
  Utils.lift_pmap (only parsing).
Notation rename_open_term pm t :=
  (TermBinders.rename_open_term pm t) (only parsing).
Notation rename_open_term_wf :=
  TermBinders.rename_open_term_wf (only parsing).
Notation rename_open_term_lift_runtime :=
  TermBinders.rename_open_term_lift_runtime (only parsing).
Notation runtime_wf_cst :=
  Terms.runtime_wf_cst (only parsing).
Notation runtime_wf_hd_default :=
  Terms.runtime_wf_hd_default (only parsing).
Notation runtime_wf_tl :=
  Terms.runtime_wf_tl (only parsing).

(** Поднятие частичного отображения через [n] слоёв телескопа [binders n B]:
    каждый внешний слой сохраняется, на глубине [n] действует [pm]. *)
Fixpoint binders_pmap {B C} (n : nat) (pm : B -> option C)
    : RF.binders n B -> option (RF.binders n C) :=
  match n with
  | O => pm
  | S n' => lift_pmap (binders_pmap n' pm)
  end.

(** [binders_pmap (S n')] совпадает с поднятием [binders_pmap n'] через
    [lift_pmap]: обе функции сохраняют внешнее имя и рекурсивно обрабатывают
    внутреннее. Равенство доказывается рефлексивностью по совпадению
    вычислений и используется в согласовании оценок для семантики. *)
Lemma binders_pmap_succ : forall B C (pm : B -> option C) n',
  binders_pmap (S n') pm = lift_pmap (binders_pmap n' pm).
Proof. reflexivity. Qed.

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
    Terms.runtime_term_wf n level t ->
    RF.goal_wf n level g ->
    RF.goal_wf n level (rename_open_goal pm t g)) /\
  (forall B (d : RF.clause B), forall C (pm : B -> option C)
      (t : runtime_term) n level,
    Terms.runtime_term_wf n level t ->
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
  Terms.runtime_term_wf n level t ->
  RF.goal_wf n level g -> RF.goal_wf n level (open_goal t g).
Proof.
  intros B t g n level RW W.
  exact (proj1 rename_open_wf (option B) g B (fun x => x) t n level RW W).
Qed.

(** Единичное открытие сохраняет корректность программной формулы. *)
Lemma open_clause_wf : forall B (t : runtime_term) (d : RF.clause (option B))
    n level,
  Terms.runtime_term_wf n level t ->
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
Fixpoint open_layers (F : Type -> Type)
    (open_one : forall B, runtime_term -> F (option B) -> F B)
    {B} (dflt : runtime_term) (ts : list runtime_term) (n : nat)
    : F (RF.binders n B) -> F B :=
  match n with
  | O => fun x => x
  | S n' => fun x => open_layers F open_one dflt (tl ts) n'
      (open_one (RF.binders n' B) (hd dflt ts) x)
  end.

(** Телескопическое открытие цели применяет [open_goal] к каждому слою. *)
Definition open_telescope_goal {B} (dflt : runtime_term)
    (ts : list runtime_term) (n : nat) (g : RF.goal (RF.binders n B))
    : RF.goal B :=
  open_layers RF.goal (@open_goal) dflt ts n g.

(** Телескопическое открытие программной формулы применяет [open_clause]. *)
Definition open_telescope_clause {B} (dflt : runtime_term)
    (ts : list runtime_term) (n : nat) (d : RF.clause (RF.binders n B))
    : RF.clause B :=
  open_layers RF.clause (@open_clause) dflt ts n d.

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


(** Телескопическое открытие сохраняет корректность цели, если список
    свежих переменных достаточно длинен и все его элементы корректны:
    индукция по числу слоёв опирается на единичное открытие головы и
    гипотезу индукции для хвоста. *)
Lemma open_telescope_goal_wf : forall B (dflt : runtime_term)
    (ts : list runtime_term) n (g : RF.goal (RF.binders n B)) bound level,
  n <= length ts ->
  Terms.runtime_term_wf bound level dflt ->
  Forall (Terms.runtime_term_wf bound level) ts ->
  RF.goal_wf bound level g ->
  RF.goal_wf bound level (open_telescope_goal dflt ts n g).
Proof.
  intros B dflt ts n g bound level Len D F W. revert ts g Len F W.
  induction n as [|n IHn]; intros ts g Len F W.
  - exact W.
  - cbn [open_telescope_goal open_layers tl hd]. apply IHn.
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
  Terms.runtime_term_wf bound level dflt ->
  Forall (Terms.runtime_term_wf bound level) ts ->
  RF.clause_wf bound level d ->
  RF.clause_wf bound level (open_telescope_clause dflt ts n d).
Proof.
  intros B dflt ts n d bound level Len D F W. revert ts d Len F W.
  induction n as [|n IHn]; intros ts d Len F W.
  - exact W.
  - cbn [open_telescope_clause open_layers tl hd]. apply IHn.
    + destruct ts as [|t0 ts']; simpl in *; lia.
    + destruct ts as [|t0 ts']; [exact F|].
      exact (Forall_inv_tail F).
    + destruct ts as [|t0 ts']; simpl in Len; [lia|].
      exact (open_clause_wf (RF.binders n B) t0 d bound level
        (Forall_inv F) W).
Qed.

(** ** Подстановка окружения *)

(** Последовательное поднятие через телескоп вложенного [GRule]. *)
Fixpoint binders_term_env {B C} (n : nat) (env : B -> term C)
    : RF.binders n B -> term (RF.binders n C) :=
  match n with
  | O => env
  | S k => TermBinders.lift_term_env (binders_term_env k env)
  end.


(** Раскрытие внешних имён цели под всеми внутренними связующими операторами. *)
Fixpoint subst_binders_goal {B C} (env : B -> term C) (g : RF.goal B)
    : RF.goal C :=
  (match g in RF.goal B0 return (B0 -> term C) -> RF.goal C with
   | RF.GAtom p t => fun e => RF.GAtom p (TermBinders.subst_binders_term e t)
   | RF.GEq a b => fun e =>
       RF.GEq (TermBinders.subst_binders_term e a) (TermBinders.subst_binders_term e b)
   | RF.GTrue => fun _ => RF.GTrue
   | RF.GFalse => fun _ => RF.GFalse
   | RF.GAnd a b => fun e =>
       RF.GAnd (subst_binders_goal e a) (subst_binders_goal e b)
   | RF.GOr a b => fun e =>
       RF.GOr (subst_binders_goal e a) (subst_binders_goal e b)
   | RF.GExists a => fun e => RF.GExists (subst_binders_goal (TermBinders.lift_term_env e) a)
   | RF.GForall a => fun e => RF.GForall (subst_binders_goal (TermBinders.lift_term_env e) a)
   | RF.GImplies d a => fun e =>
       RF.GImplies (subst_binders_clause e d) (subst_binders_goal e a)
   | RF.GRule q n a d k => fun e =>
       RF.GRule (subst_binders_goal e q) n
         (subst_binders_goal (binders_term_env n e) a)
         (subst_binders_clause (binders_term_env n e) d)
         (subst_binders_goal e k)
   end) env
(** Раскрытие программных формул взаимно с раскрытием целей. *)
with subst_binders_clause {B C} (env : B -> term C) (d : RF.clause B)
    : RF.clause C :=
  (match d in RF.clause B0 return (B0 -> term C) -> RF.clause C with
   | RF.DAtom p t => fun e => RF.DAtom p (TermBinders.subst_binders_term e t)
   | RF.DImplies g p t => fun e =>
       RF.DImplies (subst_binders_goal e g) p (TermBinders.subst_binders_term e t)
   | RF.DForall d => fun e => RF.DForall (subst_binders_clause (TermBinders.lift_term_env e) d)
   | RF.DAnd d e => fun f =>
       RF.DAnd (subst_binders_clause f d) (subst_binders_clause f e)
   end) env.

(** Окружение замыкания раскрывает все внешние имена в runtime-термы;
    связанные имена внутри формулы остаются типизированными. *)
Definition close_goal {B} (env : environment B) (g : RF.goal B)
    : RF.goal Empty_set :=
  subst_binders_goal env g.

(** Последовательное поднятие через телескоп сохраняет корректность. *)
Lemma binders_term_env_wf : forall k B C (env : B -> term C) n level,
  (forall b, PureFormulas.formula_term_wf n level (env b)) ->
  forall b, PureFormulas.formula_term_wf n level
    (binders_term_env k env b).
Proof.
  induction k as [|k IH]; intros B C env n level H b;
    cbn [binders_term_env].
  - apply H.
  - apply TermBinders.lift_term_env_wf. apply IH. exact H.
Qed.

(** Закрытие корректно под всеми внутренними связующими операторами. *)
Lemma subst_binders_formulas_wf :
  (forall B (g : RF.goal B) C (env : B -> term C) n level,
    (forall b, PureFormulas.formula_term_wf n level (env b)) ->
    RF.goal_wf n level g ->
    RF.goal_wf n level (subst_binders_goal env g)) /\
  (forall B (d : RF.clause B) C (env : B -> term C) n level,
    (forall b, PureFormulas.formula_term_wf n level (env b)) ->
    RF.clause_wf n level d ->
    RF.clause_wf n level (subst_binders_clause env d)).
Proof.
  apply RF.formula_mutual_ind; intros;
    cbn [RF.goal_wf RF.clause_wf subst_binders_goal
         subst_binders_clause] in *;
    intuition eauto using TermBinders.subst_binders_term_wf, TermBinders.lift_term_env_wf,
      binders_term_env_wf.
Qed.

(** Окружение для телескопа [binders n B]: чистое имя слоя получает
    безвредную константу (слой связан самим [GRule]), а имя с полезной
    нагрузкой [b : B] — значение [env b]: свободные внешние связанные
    имена сохраняют свои лексические значения и не заменяются фиктивной
    константой. *)
Fixpoint env_binders {B} (n : nat) (env : environment B)
    : environment (RF.binders n B) :=
  match n with
  | O => env
  | S n' => fun x => match x with
                     | None => Cst 0
                     | Some y => env_binders n' env y
                     end
  end.

(** ** Алгебра открытия формул *)

(** Поточечное равенство сохраняется при подъёме через телескоп;
    доказательство — индукция по числу его слоёв. *)
Lemma binders_pmap_agree : forall n B C (pm1 pm2 : B -> option C),
  (forall b, pm1 b = pm2 b) ->
  forall b : RF.binders n B,
    binders_pmap n pm1 b = binders_pmap n pm2 b.
Proof.
  intros n B C pm1 pm2 A.
  induction n as [|n IHn]; intros b; simpl; auto.
  destruct b as [b'|]; simpl; auto.
  rewrite IHn. reflexivity.
Qed.

(** Поточечно равные отображения дают одинаковое открытие формулы.
    Взаимная индукция поднимает равенство под кванторы и телескопы. *)
Theorem rename_open_agree :
  (forall B (g : RF.goal B), forall C (pm1 pm2 : B -> option C)
      (t : runtime_term),
    (forall b, pm1 b = pm2 b) ->
    rename_open_goal pm1 t g = rename_open_goal pm2 t g) /\
  (forall B (d : RF.clause B), forall C (pm1 pm2 : B -> option C)
      (t : runtime_term),
    (forall b, pm1 b = pm2 b) ->
    rename_open_clause pm1 t d = rename_open_clause pm2 t d).
Proof.
  apply RF.formula_mutual_ind.
  - intros B p u C pm1 pm2 t A; simpl.
    f_equal. apply TermBinders.rename_open_term_agree; exact A.
  - intros B a b C pm1 pm2 t A; simpl.
    rewrite (TermBinders.rename_open_term_agree B C pm1 pm2 t a A),
      (TermBinders.rename_open_term_agree B C pm1 pm2 t b A); reflexivity.
  - intros B C pm1 pm2 t _; simpl. reflexivity.
  - intros B C pm1 pm2 t _; simpl. reflexivity.
  - intros B a Ha b Hb C pm1 pm2 t A; simpl.
    rewrite (Ha C pm1 pm2 t A), (Hb C pm1 pm2 t A); reflexivity.
  - intros B a Ha b Hb C pm1 pm2 t A; simpl.
    rewrite (Ha C pm1 pm2 t A), (Hb C pm1 pm2 t A); reflexivity.
  - intros B a Ha C pm1 pm2 t A; simpl.
    rewrite (Ha (option C) (lift_pmap pm1) (lift_pmap pm2) t);
      [|intros [b|]; simpl; [rewrite (A b)|]; reflexivity].
    reflexivity.
  - intros B a Ha C pm1 pm2 t A; simpl.
    rewrite (Ha (option C) (lift_pmap pm1) (lift_pmap pm2) t);
      [|intros [b|]; simpl; [rewrite (A b)|]; reflexivity].
    reflexivity.
  - intros B d Hd a Ha C pm1 pm2 t A; simpl.
    rewrite (Hd C pm1 pm2 t A), (Ha C pm1 pm2 t A); reflexivity.
  - intros B q Hq n a Ha d Hd k Hk C pm1 pm2 t A; simpl.
    rewrite (Hq C pm1 pm2 t A), (Hk C pm1 pm2 t A).
    rewrite (Ha (RF.binders n C) (binders_pmap n pm1)
      (binders_pmap n pm2) t);
      [|apply binders_pmap_agree; exact A].
    rewrite (Hd (RF.binders n C) (binders_pmap n pm1)
      (binders_pmap n pm2) t);
      [|apply binders_pmap_agree; exact A].
    reflexivity.
  - intros B p u C pm1 pm2 t A; simpl.
    f_equal. apply TermBinders.rename_open_term_agree; exact A.
  - intros B g Hg p u C pm1 pm2 t A; simpl.
    rewrite (Hg C pm1 pm2 t A).
    f_equal. apply TermBinders.rename_open_term_agree; exact A.
  - intros B d Hd C pm1 pm2 t A; simpl.
    rewrite (Hd (option C) (lift_pmap pm1) (lift_pmap pm2) t);
      [|intros [b|]; simpl; [rewrite (A b)|]; reflexivity].
    reflexivity.
  - intros B d Hd e He C pm1 pm2 t A; simpl.
    rewrite (Hd C pm1 pm2 t A), (He C pm1 pm2 t A); reflexivity.
Qed.

(** Поднятие всюду определённого отображения через телескоп остаётся
    всюду определённым; доказательство разбирает слои индукцией. *)
Lemma binders_pmap_some : forall n B C (pm : B -> option C),
  (forall b, pm b <> None) ->
  forall b : RF.binders n B, binders_pmap n pm b <> None.
Proof.
  intros n B C pm N.
  induction n as [|n IHn]; intros b.
  - exact (N b).
  - simpl in b. destruct b as [b'|] eqn:Eb; simpl in *;
      try (intro E; discriminate).
    destruct (binders_pmap n pm b') as [c|] eqn:E.
    + intro H; discriminate.
    + intro H; exact (IHn b' E).
Qed.

(** Поднятие композиции частичных отображений совпадает с композицией
    поднятий. Индукция рассматривает сохранённое и заменяемое имя. *)
Lemma binders_pmap_comp : forall n B C D (pm1 : C -> option D)
    (pm2 : B -> option C) (b : RF.binders n B),
  (match binders_pmap n pm2 b with
   | None => None
   | Some c => binders_pmap n pm1 c
   end) =
  binders_pmap n
    (fun b0 => match pm2 b0 with
               | None => None
               | Some c => pm1 c
               end) b.
Proof.
  induction n as [|n IHn]; intros B C D pm1 pm2 b; simpl.
  - reflexivity.
  - simpl in b. destruct b as [b'|] eqn:Eb; simpl in *; auto.
    rewrite <- (IHn B C D pm1 pm2 b').
    destruct (binders_pmap n pm2 b') as [c|]; reflexivity.
Qed.

(** Если ни одно имя не заменяется, открытие не зависит от вставляемого
    runtime-терма. Взаимная индукция использует тот же факт для термов
    и сохранение условия под квантором и телескопом. *)
Theorem rename_open_default_irrel :
  (forall B (g : RF.goal B), forall C (pm : B -> option C)
      (t1 t2 : runtime_term),
    (forall b, pm b <> None) ->
    rename_open_goal pm t1 g = rename_open_goal pm t2 g) /\
  (forall B (d : RF.clause B), forall C (pm : B -> option C)
      (t1 t2 : runtime_term),
    (forall b, pm b <> None) ->
    rename_open_clause pm t1 d = rename_open_clause pm t2 d).
Proof.
  apply RF.formula_mutual_ind.
  - intros B p u C pm t1 t2 N; simpl.
    f_equal. apply TermBinders.rename_open_term_default_irrel; exact N.
  - intros B a b C pm t1 t2 N; simpl.
    rewrite !(TermBinders.rename_open_term_default_irrel B C pm t1 t2 _ N); reflexivity.
  - intros B C pm t1 t2 N; simpl. reflexivity.
  - intros B C pm t1 t2 N; simpl. reflexivity.
  - intros B a Ha b Hb C pm t1 t2 N; simpl.
    rewrite (Ha C pm t1 t2 N), (Hb C pm t1 t2 N); reflexivity.
  - intros B a Ha b Hb C pm t1 t2 N; simpl.
    rewrite (Ha C pm t1 t2 N), (Hb C pm t1 t2 N); reflexivity.
  - intros B a Ha C pm t1 t2 N; simpl.
    rewrite (Ha (option C) (lift_pmap pm) t1 t2).
    + reflexivity.
    + intros [b|] E; simpl in E.
      * destruct (pm b) as [c'|] eqn:Eb.
        -- discriminate E.
        -- exfalso. exact (N b Eb).
      * discriminate E.
  - intros B a Ha C pm t1 t2 N; simpl.
    rewrite (Ha (option C) (lift_pmap pm) t1 t2).
    + reflexivity.
    + intros [b|] E; simpl in E.
      * destruct (pm b) as [c'|] eqn:Eb.
        -- discriminate E.
        -- exfalso. exact (N b Eb).
      * discriminate E.
  - intros B d Hd a Ha C pm t1 t2 N; simpl.
    rewrite (Hd C pm t1 t2 N), (Ha C pm t1 t2 N); reflexivity.
  - intros B q Hq n a Ha d Hd k Hk C pm t1 t2 N; simpl.
    assert (Nn : forall b : RF.binders n B,
      binders_pmap n pm b <> None).
    { exact (binders_pmap_some n B C pm N). }
    rewrite (Hq C pm t1 t2 N), (Hk C pm t1 t2 N).
    rewrite (Ha (RF.binders n C) (binders_pmap n pm) t1 t2 Nn).
    rewrite (Hd (RF.binders n C) (binders_pmap n pm) t1 t2 Nn).
    reflexivity.
  - intros B p u C pm t1 t2 N; simpl.
    f_equal. apply TermBinders.rename_open_term_default_irrel; exact N.
  - intros B g Hg p u C pm t1 t2 N; simpl.
    rewrite (Hg C pm t1 t2 N).
    f_equal. apply TermBinders.rename_open_term_default_irrel; exact N.
  - intros B d Hd C pm t1 t2 N; simpl.
    rewrite (Hd (option C) (lift_pmap pm) t1 t2).
    + reflexivity.
    + intros [b|] E; simpl in E.
      * destruct (pm b) as [c'|] eqn:Eb.
        -- discriminate E.
        -- exfalso. exact (N b Eb).
      * discriminate E.
  - intros B d Hd e He C pm t1 t2 N; simpl.
    rewrite (Hd C pm t1 t2 N), (He C pm t1 t2 N); reflexivity.
Qed.

(** Композиция двух [rename_open] с общим вставляемым термином [t]:
    вставленные образы не содержат связанных листьев, поэтому внешний
    обход их не трогает, а совпадение дефолтов на ветвях [None] делает
    композицию безусловной (единый дефолт [t] с обеих сторон). *)
Theorem rename_open_comp :
  (forall B (g : RF.goal B), forall C (pm2 : B -> option C)
      D (pm1 : C -> option D) (t : runtime_term),
    rename_open_goal pm1 t (rename_open_goal pm2 t g) =
    rename_open_goal
      (fun b => match pm2 b with
                | None => None
                | Some c => pm1 c
                end) t g) /\
  (forall B (d : RF.clause B), forall C (pm2 : B -> option C)
      D (pm1 : C -> option D) (t : runtime_term),
    rename_open_clause pm1 t (rename_open_clause pm2 t d) =
    rename_open_clause
      (fun b => match pm2 b with
                | None => None
                | Some c => pm1 c
                end) t d).
Proof.
  apply RF.formula_mutual_ind.
  - intros B p u C pm2 D pm1 t; simpl.
    f_equal. apply TermBinders.rename_open_term_comp.
  - intros B a b C pm2 D pm1 t; simpl.
    rewrite !TermBinders.rename_open_term_comp; reflexivity.
  - intros B C pm2 D pm1 t; simpl. reflexivity.
  - intros B C pm2 D pm1 t; simpl. reflexivity.
  - intros B a Ha b Hb C pm2 D pm1 t; simpl.
    rewrite (Ha C pm2 D pm1 t), (Hb C pm2 D pm1 t); reflexivity.
  - intros B a Ha b Hb C pm2 D pm1 t; simpl.
    rewrite (Ha C pm2 D pm1 t), (Hb C pm2 D pm1 t); reflexivity.
  - intros B a Ha C pm2 D pm1 t; simpl.
    rewrite (Ha (option C) (lift_pmap pm2) (option D)
      (lift_pmap pm1) t).
    f_equal.
    apply (proj1 rename_open_agree).
    intros [b|]; simpl; try reflexivity.
    destruct (pm2 b) as [c|]; reflexivity.
  - intros B a Ha C pm2 D pm1 t; simpl.
    rewrite (Ha (option C) (lift_pmap pm2) (option D)
      (lift_pmap pm1) t).
    f_equal.
    apply (proj1 rename_open_agree).
    intros [b|]; simpl; try reflexivity.
    destruct (pm2 b) as [c|]; reflexivity.
  - intros B d Hd a Ha C pm2 D pm1 t; simpl.
    rewrite (Hd C pm2 D pm1 t), (Ha C pm2 D pm1 t); reflexivity.
  - intros B q Hq n a Ha d Hd k Hk C pm2 D pm1 t; simpl.
    rewrite (Hq C pm2 D pm1 t), (Hk C pm2 D pm1 t).
    rewrite (Ha (RF.binders n C) (binders_pmap n pm2) (RF.binders n D)
      (binders_pmap n pm1) t).
    rewrite (Hd (RF.binders n C) (binders_pmap n pm2) (RF.binders n D)
      (binders_pmap n pm1) t).
    f_equal.
    + apply (proj1 rename_open_agree).
      intros b. apply binders_pmap_comp.
    + apply (proj2 rename_open_agree).
      intros b. apply binders_pmap_comp.
  - intros B p u C pm2 D pm1 t; simpl.
    f_equal. apply TermBinders.rename_open_term_comp.
  - intros B g Hg p u C pm2 D pm1 t; simpl.
    rewrite (Hg C pm2 D pm1 t).
    f_equal. apply TermBinders.rename_open_term_comp.
  - intros B d Hd C pm2 D pm1 t; simpl.
    rewrite (Hd (option C) (lift_pmap pm2) (option D)
      (lift_pmap pm1) t).
    f_equal.
    apply (proj2 rename_open_agree).
    intros [b|]; simpl; try reflexivity.
    destruct (pm2 b) as [c|]; reflexivity.
  - intros B d Hd e He C pm2 D pm1 t; simpl.
    rewrite (Hd C pm2 D pm1 t), (He C pm2 D pm1 t); reflexivity.
Qed.

(** ** Подстановка σ в формулы без захвата связанных имён *)
Fixpoint sigma_subst_goal {B} (sigma : variable -> runtime_term)
  (g : RF.goal B) : RF.goal B :=
  (match g in RF.goal B0 return RF.goal B0 with
   | RF.GAtom p t => RF.GAtom p (solution_term sigma t)
   | RF.GEq a b => RF.GEq (solution_term sigma a) (solution_term sigma b)
   | RF.GTrue => RF.GTrue
   | RF.GFalse => RF.GFalse
   | RF.GAnd a b => RF.GAnd (sigma_subst_goal sigma a) (sigma_subst_goal sigma b)
   | RF.GOr a b => RF.GOr (sigma_subst_goal sigma a) (sigma_subst_goal sigma b)
   | RF.GExists a => RF.GExists (sigma_subst_goal sigma a)
   | RF.GForall a => RF.GForall (sigma_subst_goal sigma a)
   | RF.GImplies d a =>
       RF.GImplies (sigma_subst_clause sigma d) (sigma_subst_goal sigma a)
   | RF.GRule q n a d k =>
       RF.GRule (sigma_subst_goal sigma q) n (sigma_subst_goal sigma a)
         (sigma_subst_clause sigma d) (sigma_subst_goal sigma k)
   end)

with sigma_subst_clause {B} (sigma : variable -> runtime_term)
  (d : RF.clause B) : RF.clause B :=
  (match d in RF.clause B0 return RF.clause B0 with
   | RF.DAtom p t => RF.DAtom p (solution_term sigma t)
   | RF.DImplies g p t =>
       RF.DImplies (sigma_subst_goal sigma g) p (solution_term sigma t)
    | RF.DForall d => RF.DForall (sigma_subst_clause sigma d)
    | RF.DAnd d e => RF.DAnd (sigma_subst_clause sigma d) (sigma_subst_clause sigma e)
    end).

(** Подстановка сохраняет корректность формул, если образ каждого
    корректного логического листа корректен на тех же границе и уровне.
    Связанные имена не заменяются, поэтому под кванторами и телескопами
    действует то же условие на подстановку. *)
Theorem sigma_subst_wf :
  (forall B (g : RF.goal B), forall n l (sig : variable -> runtime_term),
    (forall y, PureFormulas.formula_term_wf n l (@LVar Empty_set y) ->
                Terms.runtime_term_wf n l (sig y)) ->
    RF.goal_wf n l g -> RF.goal_wf n l (sigma_subst_goal sig g)) /\
  (forall B (d : RF.clause B), forall n l (sig : variable -> runtime_term),
    (forall y, PureFormulas.formula_term_wf n l (@LVar Empty_set y) ->
                Terms.runtime_term_wf n l (sig y)) ->
    RF.clause_wf n l d -> RF.clause_wf n l (sigma_subst_clause sig d)).
Proof.
  apply RF.formula_mutual_ind.
  - intros B p u n l sig Hs W.
    simpl. apply TermBinders.solution_term_wf; auto.
  - intros B a b n l sig Hs [Wa Wb]. simpl. split;
      apply TermBinders.solution_term_wf; auto.
  - intros B n l sig Hs _. exact I.
  - intros B n l sig Hs _. exact I.
  - intros B a Ha b Hb n l sig Hs [Wa Wb]. simpl. split; auto.
  - intros B a Ha b Hb n l sig Hs [Wa Wb]. simpl. split; auto.
  - intros B a Ha n l sig Hs W. simpl. auto.
  - intros B a Ha n l sig Hs W. simpl. auto.
  - intros B d Hd a Ha n l sig Hs [Wd Wa]. simpl. split; auto.
  - intros B q Hq n a Ha d Hd k0 Hk0 n0 l sig Hs [Wq [Wa [Wd Wk0]]].
    simpl. repeat split; auto.
  - intros B p u n l sig Hs W.
    simpl. apply TermBinders.solution_term_wf; auto.
  - intros B g Hg p u n l sig Hs [Wg Wu]. simpl. split.
    + auto.
    + apply TermBinders.solution_term_wf; auto.
  - intros B d Hd n l sig Hs W. simpl. auto.
  - intros B d Hd e He n l sig Hs [Wd We]. simpl. split; auto.
Qed.
