From Stdlib Require Import List Sorting.Permutation.
Import ListNotations.
Require Import Terms HM.Program.HMProgram.
Require Rule.RuleFormulas Rule.Preparation.RulePreparationDerive.

Module RF := RuleFormulas.

(** * Предоставленный лексический префикс

    Внешняя схема имеет один факт [binding] под конечным телескопом.
    Eigen-ключ записан непосредственно в голове. Тип факта допускает
    собственные кванторы и свободные логические имена, но схема не может
    вводить цели или новые правила. Эти предпосылки нужны для контроля
    поиска; соответствие предоставленных кадров декларативному Γ
    устанавливается отдельным отношением представимости. *)
Fixpoint hm_supplied_binding {B} (key : variable) (d : RF.clause B) : Prop :=
  match d with
  | RF.DAtom p head => p = hm_binding /\ exists typ, head = Con (EVar key) typ
  | RF.DForall body => hm_supplied_binding key body
  | _ => False
  end.

(** Закрытие логической переменной не изменяет жёсткий eigen-ключ. *)
Lemma hm_supplied_binding_close : forall B (c : RF.clause B) key,
  hm_supplied_binding key c -> forall x sh ms,
    hm_supplied_binding key (RulePreparationDerive.closeCen x sh ms c).
Proof.
  intros B c. induction c; intros key Shape x sh ms; simpl in *;
    try contradiction.
  - destruct Shape as [-> [typ ->]]. split; [reflexivity|eexists; reflexivity].
  - now apply IHc.
Qed.

(** Конечное закрытие схемы сохраняет её одноатомную линейную форму. *)
Lemma hm_supplied_binding_close_many : forall xs B (c : RF.clause B) key,
  hm_supplied_binding key c ->
  hm_supplied_binding key (RulePreparationDerive.close_many xs c).
Proof.
  induction xs as [|x xs IH]; intros B c key Shape.
  - exact Shape.
  - unfold RulePreparationDerive.close_many in *. simpl.
    unfold RulePreparationDerive.close_body.
    apply hm_supplied_binding_close. now apply IH.
Qed.

(** По одному предоставленному замыканию на каждый попарно различный
    ключ; порядок соответствует списку имён в аргументе среды. *)
Inductive hm_supplied_stack : list variable -> RF.context -> Prop :=
| hm_supplied_empty : hm_supplied_stack [] []
| hm_supplied_push : forall key keys c local,
    hm_supplied_stack keys local -> ~ In key keys ->
    hm_supplied_binding key (RF.closure_clause c) ->
    hm_supplied_stack (key :: keys) (c :: local).

(** Предоставленные кадры можно сопоставить различным ключам в порядке
    целевой среды. Этот порядок предназначен для чтения лексических
    позиций и не предписывает менять порядок клауз при поиске. *)
Definition hm_supplied_frames (keys : list variable) (local : RF.context) :=
  exists ordered, Permutation local ordered /\ hm_supplied_stack keys ordered.

(** Уже согласованный порядок даёт тривиальное свидетельство. *)
Lemma hm_supplied_frames_of_stack : forall keys local,
  hm_supplied_stack keys local -> hm_supplied_frames keys local.
Proof.
  intros keys local Stack. exists local. now split.
Qed.

(** В упорядоченном представлении попарная различность ключей независима
    от их покадрового сопоставления с замыканиями. *)
Local Lemma hm_supplied_stack_pairing : forall keys local,
  hm_supplied_stack keys local <->
  NoDup keys /\
  Forall2 (fun key c => hm_supplied_binding key (RF.closure_clause c))
    keys local.
Proof.
  intros keys local. split.
  - intro Stack. induction Stack as [|key keys c local Stack [Uniq Pair] New H];
      split; now constructor.
  - intros [Uniq Pair]. induction Pair as [|key c keys local Head Tail IH].
    + constructor.
    + inversion Uniq. now constructor; auto.
Qed.

(** Каждая перестановка целевых ключей допустима при том же самом
    входном контексте: переставляется только доказательное сопоставление. *)
Lemma hm_supplied_frames_permute_keys : forall keys keys' local,
  Permutation keys keys' ->
  hm_supplied_frames keys local -> hm_supplied_frames keys' local.
Proof.
  intros keys keys' local KeyPerm (ordered & Perm & Stack).
  apply hm_supplied_stack_pairing in Stack as [Unique Pair].
  destruct (Permutation_Forall2 KeyPerm Pair) as (ordered' & Perm' & Pair').
  exists ordered'. split; [etransitivity; eassumption|].
  apply hm_supplied_stack_pairing. split; [|exact Pair'].
  now apply (Permutation_NoDup KeyPerm).
Qed.

(** Буквальная eigen-голова схемы ограничена сырой границей самой клаузы. *)
Lemma hm_supplied_binding_wf :
    forall B (d : RF.clause B) key old level,
    hm_supplied_binding key d -> RF.clause_wf old level d ->
    fst key < old /\ snd key <= level.
Proof.
  intros B d. induction d; intros key old level Shape WF;
    cbn [hm_supplied_binding RF.clause_wf] in *; try contradiction.
  - destruct Shape as [_ [typ Eq]]. subst t.
    exact (proj1 WF).
  - eauto.
Qed.
