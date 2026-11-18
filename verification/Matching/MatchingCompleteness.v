From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution Matching.Matching.

(** * Что означают успех и отказ сопоставления

    Полнота здесь относится к этому однонаправленному сопоставителю, а не
    к унификации или поиску в целом. Её синтаксическая форма утверждает:
    если цель есть буквальный образ образца относительно подстановки, фиксирующей жёсткие
    переменные, а хранилище согласовано с образами на выделенных переменных,
    то сопоставление успешно, и результат сохраняет точное синтаксическое
    согласие связей. Идемпотентность не требуется. Модельный вариант
    полноты (та же подстановка моделирует результат) выводится из
    синтаксической формы с помощью доменного ограничения и сохранения
    хранилища: идемпотентность как раз превращает синтаксическое согласие
    связей в модель. Это реляционный аналог полноты [matchingF_complete]
    референса. Наконец, конечный отказ здесь — синтаксический вердикт
    одностороннего сопоставителя, а не опровержение унификации: приводится
    явный контрпример, где отказ сопоставления сосуществует с моделью пары. *)

(** ** Условия полноты успеха *)

(** Подстановка фиксирует жёсткие переменные: вне [bindable] она тождественна.
    Это одностороннее условие: образцовые переменные вне [bindable] не
    могут быть заменены, поэтому их вхождения требуют синтаксического
    совпадения с целью. *)
Definition rigid_fix (rho : variable -> runtime_term) (bindable : list variable)
    : Prop :=
  forall x, ~ In x bindable -> rho x = LVar x.

(** Идемпотентная подстановка: повторное применение не меняет образы. *)
Definition idempotent (rho : variable -> runtime_term) : Prop :=
  forall x, instance rho (rho x) = rho x.

(** Хранилище согласовано с подстановкой на выделенных переменных: видимая
    связь выделенной переменной хранит её точный синтаксический образ. Без
    этого условия проверка повторного вхождения требовала бы сравнения
    семантических образов, а не синтаксических термов. *)
Definition store_agrees (bindable : list variable)
    (rho : variable -> runtime_term) (s : StoreImpl.t) : Prop :=
  forall x, In x bindable ->
    forall c, StoreImpl.lookup x s = Some c -> c = rho x.

(** ** Основная полнота: синтаксическая

    Если цель есть буквальный образ образца
    относительно подстановки, фиксирующей жёсткие переменные, а хранилище
    согласовано с образами на выделенных переменных, то сопоставление успешно,
    и результат остаётся согласованным: видимая связь каждой выделенной
    переменной хранит её точный синтаксический образ. Идемпотентность здесь
    не требуется: успех опирается только на синтаксические равенства;
    единственная семантическая цена — перенос модели на результат, для
    которого идемпотентность нужна (см. [match_term_model_complete] ниже).
    Индукция по образцу с обобщением цели и хранилища. *)
Lemma match_term_complete : forall bindable a b s rho,
    rigid_fix rho bindable ->
    store_agrees bindable rho s ->
    b = instance rho a ->
    exists out, match_term bindable a b s = Some out /\
      store_agrees bindable rho out.
Proof.
  intros bindable a; induction a as [x|x|z|c|a1 IH1 a2 IH2];
    intros b s rho FR AGR E; cbn [match_term].
  - (* Образец — логическая переменная. *)
    destruct (in_dec variable_eq_dec x bindable) as [X|X].
    + destruct (StoreImpl.lookup x s) as [c|] eqn:L.
      * (* Повторное вхождение: согласованность даёт синтаксическое
           равенство сохранённого образа и цели. *)
        exists s; split; [|exact AGR].
        destruct (runtime_term_eq_dec c b) as [Ecb|Ecb].
        { reflexivity. }
        exfalso. apply Ecb.
        rewrite (AGR x X c L), E. reflexivity.
      * (* Новая связь: ставится ровно образ подстановки. *)
        exists (StoreImpl.set x b s); split.
        { reflexivity. }
        intros y Y u Lu.
        destruct (variable_eq_dec y x) as [Ey|NE].
        { rewrite Ey in Lu. rewrite StoreImpl.lookup_set_eq in Lu.
          inversion Lu; subst u. rewrite Ey. exact E. }
        rewrite StoreImpl.lookup_set_neq in Lu by exact NE.
        eapply AGR; eauto.
    + (* Жёсткая переменная: цель обязана быть той же переменной. *)
      exists s; split; [|exact AGR].
      destruct (runtime_term_eq_dec (LVar x) b) as [Ex|Ex].
      { reflexivity. }
      exfalso. apply Ex. rewrite E; simpl. symmetry. exact (FR x X).
  - (* eigen-переменная жёстка. *)
    exists s; split; [|exact AGR].
    destruct (runtime_term_eq_dec (EVar x) b) as [Ex|Ex].
    { reflexivity. }
    exfalso. apply Ex. rewrite E. reflexivity.
  - (* Связанных имён в runtime-термах нет. *)
    destruct z.
  - (* Константа жёстка. *)
    exists s; split; [|exact AGR].
    destruct (runtime_term_eq_dec (Cst c) b) as [Ex|Ex].
    { reflexivity. }
    exfalso. apply Ex. rewrite E. reflexivity.
  - (* Пара образца: образ цели раскладывается на образы компонент. *)
    destruct b as [y|y|z'|d|b1 b2].
    + discriminate E.
    + discriminate E.
    + destruct z'.
    + discriminate E.
    + injection E as E1 E2.
      destruct (IH1 b1 s rho FR AGR E1) as [mid [Hm AGRm]].
      destruct (IH2 b2 mid rho FR AGRm E2) as [out [Ho AGRo]].
      exists out; split; [|exact AGRo].
      rewrite Hm. exact Ho.
Qed.

(** Если цель есть буквальный образ образца относительно идемпотентной
    подстановки [rho], фиксирующей жёсткие переменные, хранилище
    моделируется [rho] и согласовано с ним на выделенных переменных, то
    сопоставление успешно, и та же подстановка моделирует результат. Это
    усиление [match_term_complete]: идемпотентность позволяет превратить
    синтаксическое согласие связей в модель результата. *)
Lemma match_term_model_complete : forall bindable a b s rho,
    store_model rho s ->
    rigid_fix rho bindable ->
    idempotent rho ->
    store_agrees bindable rho s ->
    b = instance rho a ->
    exists out, match_term bindable a b s = Some out /\ store_model rho out.
Proof.
  intros bindable a b s rho M FR ID AGR E.
  destruct (match_term_complete bindable a b s rho FR AGR E)
    as [out [Ho AGRo]].
  exists out; split; [exact Ho|].
  intros y u Lu.
  destruct (StoreImpl.lookup y s) as [c|] eqn:LS.
  - pose proof (match_term_extends _ _ _ _ _ Ho y c LS) as Lc.
    rewrite Lc in Lu. inversion Lu; subst u.
    apply M; exact LS.
  - assert (Y : In y bindable) by (eapply match_term_domain; eauto).
    rewrite (AGRo y Y u Lu). symmetry. exact (ID y).
Qed.

(** Частный случай полноты для пустого хранилища: никакой согласованности
    связывать не нужно, поскольку пустое хранилище видимых связей не имеет.
    Как и в [matchingF_complete] референса, сопоставление здесь стартует
    с пустой средой; точное утверждение задаётся его предпосылками ниже. *)
Corollary match_term_model_complete_empty : forall bindable a b rho,
    rigid_fix rho bindable ->
    idempotent rho ->
    b = instance rho a ->
    exists out, match_term bindable a b StoreImpl.empty = Some out /\
      store_model rho out.
Proof.
  intros bindable a b rho FR ID E.
  apply match_term_model_complete; auto.
  - intros x t L; rewrite StoreImpl.lookup_empty in L; discriminate L.
  - intros x X c L; rewrite StoreImpl.lookup_empty in L; discriminate L.
Qed.

(** ** Отказ — не опровержение унификации *)

(** Конечный отказ сопоставления совместим с существованием модели: жёсткая
    переменная образца [LVar (0,0)] не совпадает с константой синтаксически,
    поэтому односторонний сопоставитель отказывает, хотя подстановка
    [(0,0) ↦ Cst 1] унифицирует ту же пару и моделирует её. Отказ здесь —
    синтаксический вердикт matching, а не семантическое опровержение. *)
Lemma match_term_none_not_refutation :
  exists bindable a b s,
    match_term bindable a b s = None /\
    exists rho, store_model rho s /\ instance rho a = instance rho b.
Proof.
  exists ([] : list variable), (LVar (0, 0)), (Cst 1), StoreImpl.empty.
  split.
  - cbn [match_term].
    destruct (runtime_term_eq_dec (LVar (0, 0)) (Cst 1)) as [E|E].
    + discriminate E.
    + reflexivity.
  - exists (fun _ => Cst 1); split.
    + intros x t L; rewrite StoreImpl.lookup_empty in L; discriminate L.
    + reflexivity.
Qed.
