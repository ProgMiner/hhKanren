From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution Matching.Matching.

(** * Что означают успех и отказ сопоставления

    Полнота сопоставления относится к односторонним подстановкам,
    фиксирующим жёсткие имена и согласованным с уже записанными образами.
    Если такая подстановка превращает образец в цель, отказ невозможен.
    Существование унификатора — более слабое условие. Например, при
    пустых [bindable] и хранилище образец [LVar (0, 0)] не сопоставляется
    с [Cst 1], хотя подстановка константы вместо переменной уравнивает
    эти термы. *)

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

    Если цель получена применением подстановки, фиксирующей жёсткие
    имена, и входные записи для ключей из [bindable] буквально совпадают
    с её образами, сопоставление успешно. Записи результата для этих
    ключей по-прежнему совпадают с образами. Для этого не требуется
    идемпотентность подстановки. *)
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

(** Пусть дополнительно подстановка моделирует входное хранилище
    и идемпотентна. Тогда она моделирует и успешный результат: старые
    уравнения сохраняются, а для нового ключа записан его образ, который
    остаётся неизменным при повторном применении подстановки. *)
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
