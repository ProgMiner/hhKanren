From Stdlib Require Import List Arith Lia Bool.
Import ListNotations.
Require Import Terms Kripke Pure.PureFormulas Pure.PureSemantics
  Pure.Uniform.PureUniform.
Require Export Pure.PureGroundCoding Pure.Herbrand.PureHerbrandSyntax.

(** * Миры и области модели Эрбрана

    Многомировая конструкция отражает два возможных расширения доказательной
    ситуации: добавление программной формулы и введение свежего параметра.
    Мир содержит конечный контекст замыканий и границы доступной сигнатуры;
    корректность контекста фиксируется непосредственно в записи. *)
Record herbrand_world : Type := {
  hw_bound : nat;
  hw_level : nat;
  hw_context : context;
  hw_context_wf : context_wf hw_bound hw_level hw_context;
  hw_context_ground : herbrand_ground_context hw_context
}.

(** ** Расширение контекста и сигнатуры мира *)

(** Будущий мир расширяет обе границы и сохраняет все замыкания контекста. *)
Definition herbrand_future (w v : herbrand_world) : Prop :=
  hw_bound w <= hw_bound v /\ hw_level w <= hw_level v /\
  (forall c, In c (hw_context w) -> In c (hw_context v)).

(** Отношение будущего рефлексивно. *)
Lemma herbrand_future_refl : forall w, herbrand_future w w.
Proof. unfold herbrand_future; intuition. Qed.

(** Отношение будущего транзитивно. *)
Lemma herbrand_future_trans : forall u v w,
    herbrand_future u v -> herbrand_future v w -> herbrand_future u w.
Proof. unfold herbrand_future; intros; intuition eauto; lia. Qed.

(** Пустой ground-контекст задаёт мир при любых границах сигнатуры. *)
Lemma herbrand_empty_world : forall n l, exists w : herbrand_world,
    hw_bound w = n /\ hw_level w = l /\ hw_context w = [].
Proof.
  intros n l.
  exists {| hw_bound := n; hw_level := l; hw_context := [];
            hw_context_wf := Forall_nil _;
            hw_context_ground := fun c H => match H with end |}.
  auto.
Qed.

(** Добавление корректного ground-замыкания даёт допустимый будущий мир:
    это именно расширение, необходимое в правиле импликации. *)
Lemma herbrand_extend_ground_world : forall w c,
    closure_wf (hw_bound w) (hw_level w) c ->
    herbrand_ground_clause (closure_clause c) = closure_clause c ->
    herbrand_ground_environment (closure_env c) ->
    exists v, herbrand_future w v /\ hw_bound v = hw_bound w /\
      hw_level v = hw_level w /\ hw_context v = c :: hw_context w.
Proof.
  intros w c W C E.
  assert (G : herbrand_ground_context (c :: hw_context w)).
  { intros x [<-|I]; [auto|exact (hw_context_ground w x I)]. }
  exists {| hw_bound := hw_bound w; hw_level := hw_level w;
            hw_context := c :: hw_context w;
            hw_context_wf := Forall_cons c W (hw_context_wf w);
            hw_context_ground := G |}.
  simpl; unfold herbrand_future; simpl; intuition.
Qed.

(** Границы сигнатуры можно расширить, не изменяя ground-контекст;
    в частности, это позволяет выбрать свежий параметр для всеобщей цели. *)
Lemma herbrand_expand_signature : forall w n l,
    hw_bound w <= n -> hw_level w <= l ->
    exists v, herbrand_future w v /\ hw_bound v = n /\ hw_level v = l /\
      hw_context v = hw_context w.
Proof.
  intros w n l N L.
  assert (W : context_wf n l (hw_context w)).
  { eapply context_wf_mono; eauto using hw_context_wf. }
  exists {| hw_bound := n; hw_level := l; hw_context := hw_context w;
            hw_context_wf := W; hw_context_ground := hw_context_ground w |}.
  simpl; unfold herbrand_future; simpl; intuition.
Qed.

(** Параметр на прежней границе принадлежит расширенной на единицу области. *)
Lemma herbrand_fresh_signature : forall w,
    exists v, herbrand_future w v /\ hw_bound v = S (hw_bound w) /\
      hw_level v = S (hw_level w) /\ hw_context v = hw_context w /\
      runtime_term_wf (hw_bound v) (hw_level v)
        (EVar (hw_bound w, S (hw_level w))).
Proof.
  intros w.
  destruct (herbrand_expand_signature w (S (hw_bound w)) (S (hw_level w))
    ltac:(lia) ltac:(lia)) as [v [F [N [L C]]]].
  exists v; split; [exact F|]. split; [exact N|]. split; [exact L|].
  split; [exact C|]. rewrite N, L; split;
    [unfold ids_below; simpl; intros i [<-|[]]; lia|simpl; lia].
Qed.

(** ** Области термов и их монотонность *)

(** Область содержит в точности термы, чьи параметры допустимы относительно
    границы идентификаторов и уровня данного мира. *)
Definition herbrand_domain (w : herbrand_world) (t : herbrand_term) : Prop :=
  runtime_term_wf (hw_bound w) (hw_level w) (herbrand_runtime t).

(** Любая константа доступна в каждом мире. *)
Lemma herbrand_constant_in : forall w c, herbrand_domain w (HConst c).
Proof. intros; split; simpl; [unfold ids_below; simpl; intuition|exact I]. Qed.

(** Пара доступных термов также доступна. *)
Lemma herbrand_pair_in : forall w a b,
    herbrand_domain w a -> herbrand_domain w b ->
    herbrand_domain w (HPair a b).
Proof.
  intros w a b [A B] [C D]; split; simpl; auto.
  apply ids_below_pair; auto.
Qed.

(** При расширении сигнатуры область растёт. *)
Lemma herbrand_domain_future : forall w v t,
    herbrand_future w v -> herbrand_domain w t -> herbrand_domain v t.
Proof.
  intros w v t [N [L C]] [I S]; split.
  - eapply ids_below_mono; eauto.
  - eapply scoped_term_mono; eauto.
Qed.
