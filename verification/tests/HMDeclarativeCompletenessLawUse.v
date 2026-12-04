From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms HM.Program.HMProgram HM.Cover.HMCoverEncoding
  HM.Declarative.HMDeclarativeSyntax HM.Declarative.HMDeclarativeEncoding.

(** * Кодирование HM-типов для переноса действительного применения закона

    Временные константы представляют молодые имена и лежат вне диапазона
    типовых тегов. Поэтому декодирование не меняет построение типа и
    действует на образы остатка по отдельности. *)

(** Все константы кода HM-типа принадлежат фиксированному диапазону тегов. *)
Lemma hm_decl_type_code_constants : forall names t c,
  In c (term_constants (encode_type names t)) -> c <= 14.
Proof.
  intros names t. induction t; intros c Member; simpl in Member.
  - contradiction.
  - destruct Member as [E|[]]. subst. lia.
  - destruct Member as [E|[]]. subst. lia.
  - unfold tarrow in Member. simpl in Member.
    destruct Member as [E|Member]; [subst; lia|].
    apply in_app_or in Member as [A|B]; [apply IHt1 in A|apply IHt2 in B]; lia.
  - unfold tpair in Member. simpl in Member.
    destruct Member as [E|Member]; [subst; lia|].
    apply in_app_or in Member as [A|B]; [apply IHt1 in A|apply IHt2 in B]; lia.
Qed.

(** Интервал кодирования выше тегов типов: декодирование после кодирования
    восстанавливает любой декларативный тип, включая молодые переменные. *)
Lemma hm_decl_type_decode_encode : forall names t base xs,
  14 < base ->
  hm_cover_decode base xs (hm_cover_encode base xs (encode_type names t)) =
    encode_type names t.
Proof.
  intros names t base xs Fresh. apply hm_cover_decode_encode.
  intros c Member. left. pose proof (hm_decl_type_code_constants names t c Member).
  lia.
Qed.

(** Декодирование сохраняет типовые конструкторы и потому коммутирует с
    применением остатка к закодированному принципиальному HM-типу.
    Составное отображение на листьях не объявляется scoped-подстановкой. *)
Lemma hm_decl_decode_instance_type : forall names t delta base xs,
  14 < base ->
  hm_cover_decode base xs (Terms.subst_logical delta (encode_type names t)) =
    Terms.subst_logical (fun x => hm_cover_decode base xs (delta x))
      (encode_type names t).
Proof.
  intros names t. induction t; intros delta base xs Fresh;
    unfold hm_cover_decode in *; simpl.
  - reflexivity.
  - unfold tint. simpl. destruct (base <=? 11) eqn:E; [apply Nat.leb_le in E; lia|reflexivity].
  - unfold tbool. simpl. destruct (base <=? 12) eqn:E; [apply Nat.leb_le in E; lia|reflexivity].
  - unfold tarrow. simpl.
    destruct (base <=? 13) eqn:E; [apply Nat.leb_le in E; lia|].
    now rewrite IHt1, IHt2.
  - unfold tpair. simpl.
    destruct (base <=? 14) eqn:E; [apply Nat.leb_le in E; lia|].
    now rewrite IHt1, IHt2.
Qed.
