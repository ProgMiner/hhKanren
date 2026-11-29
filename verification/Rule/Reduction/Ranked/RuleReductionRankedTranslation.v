From Stdlib Require Import List.
Require Import Terms.
Require Rule.RuleFormulas Rule.RuleGuard Rule.RuleTranslationSyntax.
Require Export Rule.Reduction.Ranked.RuleReductionRankedSyntax.

(** * Помеченный перевод Rule и его стирание

    Помеченный перевод сохраняет форму чистой секвенции, отмечая
    только внешние конъюнкции, порождённые [GRule]. Стирание возвращает
    тот же чистый перевод, поэтому его логическая семантика не меняется.
    Метки пригодятся для разбора доказательства, а не для управления
    операционными переходами. *)

(** Переименование связанных имён сохраняет все метки, включая метки
    внутри программных формул и под произвольным числом кванторов. *)
Fixpoint marked_rename_goal {B C} (f : B -> C) (g : marked_goal B)
    : marked_goal C :=
  (match g in marked_goal X return (X -> C) -> marked_goal C with
  | MGAtom p t => fun f => MGAtom p (RuleGuard.guard_rename_term f t)
  | MGEq a b => fun f => MGEq (RuleGuard.guard_rename_term f a)
      (RuleGuard.guard_rename_term f b)
  | MGTrue => fun _ => MGTrue
  | MGFalse => fun _ => MGFalse
  | MGAnd tag a b => fun f =>
      MGAnd tag (marked_rename_goal f a) (marked_rename_goal f b)
  | MGOr a b => fun f => MGOr (marked_rename_goal f a) (marked_rename_goal f b)
  | MGExists a => fun f => MGExists
      (marked_rename_goal (RuleGuard.guard_lift f) a)
  | MGForall a => fun f => MGForall
      (marked_rename_goal (RuleGuard.guard_lift f) a)
  | MGImplies d a => fun f =>
      MGImplies (marked_rename_clause f d) (marked_rename_goal f a)
  end) f
with marked_rename_clause {B C} (f : B -> C) (d : marked_clause B)
    : marked_clause C :=
  (match d in marked_clause X return (X -> C) -> marked_clause C with
  | MDAtom p t => fun f => MDAtom p (RuleGuard.guard_rename_term f t)
  | MDImplies g p t => fun f =>
      MDImplies (marked_rename_goal f g) p (RuleGuard.guard_rename_term f t)
  | MDForall a => fun f => MDForall
      (marked_rename_clause (RuleGuard.guard_lift f) a)
  | MDAnd a b => fun f =>
      MDAnd (marked_rename_clause f a) (marked_rename_clause f b)
  end) f.

(** Переименование коммутирует со стиранием для обеих категорий. *)
Lemma erase_marked_rename :
  (forall B (g : marked_goal B) C (f : B -> C),
    erase_goal (marked_rename_goal f g) =
      RuleGuard.guard_rename_goal f (erase_goal g)) /\
  (forall B (d : marked_clause B) C (f : B -> C),
    erase_clause (marked_rename_clause f d) =
      RuleGuard.guard_rename_clause f (erase_clause d)).
Proof.
  apply marked_formula_ind; intros; simpl;
    repeat match goal with
    | H : forall C (f : _ -> C), _ = _ |- _ => rewrite H
    end; reflexivity.
Qed.

(** Охрана добавляет условие к каждой голове; её служебная конъюнкция
    не является переводом [GRule] и поэтому не помечается. *)
Fixpoint marked_guard {B} (a : marked_goal B) (d : marked_clause B)
    : marked_clause B :=
  (match d in marked_clause X return marked_goal X -> marked_clause X with
  | MDAtom p t => fun a => MDImplies a p t
  | MDImplies b p t => fun a => MDImplies (MGAnd false a b) p t
  | MDForall body => fun a => MDForall (marked_guard
      (marked_rename_goal Some a) body)
  | MDAnd x y => fun a => MDAnd (marked_guard a x) (marked_guard a y)
  end) a.

(** Стирание охраны даёт в точности обычную охрану. *)
Lemma erase_marked_guard : forall B (d : marked_clause B) a,
  erase_clause (marked_guard a d) =
  RuleGuard.pure_guard (erase_goal a) (erase_clause d).
Proof.
  intros B d. induction d; intros a0; simpl;
    try reflexivity.
  - rewrite IHd, (proj1 erase_marked_rename). reflexivity.
  - now rewrite IHd1, IHd2.
Qed.

(** Замыкание телескопа всеобщих кванторов без изменения меток. *)
Fixpoint marked_guard_close {B} (n : nat) :
    marked_clause (RuleFormulas.binders n B) -> marked_clause B :=
  match n with
  | O => fun d => d
  | S n' => fun d => marked_guard_close n' (MDForall d)
  end.

(** Охрана и телескоп образуют помеченный закон rule. *)
Definition marked_law {B} n
    (a : marked_goal (RuleFormulas.binders n B))
    (d : marked_clause (RuleFormulas.binders n B)) : marked_clause B :=
  marked_guard_close n (marked_guard a d).

(** Стирание телескопа совпадает с телескопом исходного перевода. *)
Lemma erase_marked_guard_close : forall B n
    (d : marked_clause (RuleFormulas.binders n B)),
  erase_clause (marked_guard_close n d) =
  RuleTranslationSyntax.guard_close n (erase_clause d).
Proof.
  intros B n. induction n as [|n IH]; intros d; simpl; auto.
Qed.

(** Стирание помеченного закона совпадает с исходным законом. *)
Lemma erase_marked_law : forall B n
    (a : marked_goal (RuleFormulas.binders n B))
    (d : marked_clause (RuleFormulas.binders n B)),
  erase_clause (marked_law n a d) =
  RuleTranslationSyntax.law n (erase_goal a) (erase_clause d).
Proof.
  intros. unfold marked_law, RuleTranslationSyntax.law.
  now rewrite erase_marked_guard_close, erase_marked_guard.
Qed.

(** Композиционный перевод полного языка rule: ровно внешняя конъюнкция
    каждого [GRule] получает метку; запрос, закон и продолжение переводятся
    рекурсивно, включая вложенные rule в телах программных формул. *)
Fixpoint marked_translate_goal {B} (g : RuleFormulas.goal B) : marked_goal B :=
  match g with
  | RuleFormulas.GAtom p t => MGAtom p t
  | RuleFormulas.GEq a b => MGEq a b
  | RuleFormulas.GTrue => MGTrue
  | RuleFormulas.GFalse => MGFalse
  | RuleFormulas.GAnd a b =>
      MGAnd false (marked_translate_goal a) (marked_translate_goal b)
  | RuleFormulas.GOr a b =>
      MGOr (marked_translate_goal a) (marked_translate_goal b)
  | RuleFormulas.GExists a => MGExists (marked_translate_goal a)
  | RuleFormulas.GForall a => MGForall (marked_translate_goal a)
  | RuleFormulas.GImplies d a =>
      MGImplies (marked_translate_clause d) (marked_translate_goal a)
  | RuleFormulas.GRule q n a d k =>
      MGAnd true (marked_translate_goal q)
        (MGImplies (marked_law n (marked_translate_goal a)
          (marked_translate_clause d)) (marked_translate_goal k))
  end
with marked_translate_clause {B} (d : RuleFormulas.clause B)
    : marked_clause B :=
  match d with
  | RuleFormulas.DAtom p t => MDAtom p t
  | RuleFormulas.DImplies g p t => MDImplies (marked_translate_goal g) p t
  | RuleFormulas.DForall d => MDForall (marked_translate_clause d)
  | RuleFormulas.DAnd a b =>
      MDAnd (marked_translate_clause a) (marked_translate_clause b)
  end.

(** Стирание композиционного перевода буквально совпадает с [translate_goal]
    и [translate_clause] для полного расширенного синтаксиса. *)
Theorem erase_marked_translate :
  (forall B (g : RuleFormulas.goal B),
    erase_goal (marked_translate_goal g) = RuleTranslationSyntax.translate_goal g) /\
  (forall B (d : RuleFormulas.clause B),
    erase_clause (marked_translate_clause d) = RuleTranslationSyntax.translate_clause d).
Proof.
  apply RuleFormulas.formula_mutual_ind; intros;
    cbn [marked_translate_goal marked_translate_clause erase_goal erase_clause
      RuleTranslationSyntax.translate_goal RuleTranslationSyntax.translate_clause];
    try rewrite erase_marked_law; congruence.
Qed.

(** Перевод замыкания сохраняет лексическое окружение и все метки в теле. *)
Definition marked_translate_closure (c : RuleFormulas.closure) :
    marked_closure :=
  {| marked_binders := RuleFormulas.closure_binders c;
     marked_body := marked_translate_clause (RuleFormulas.closure_clause c);
     marked_env := RuleFormulas.closure_env c |}.

(** Перевод программы сохраняет порядок и кратность её замыканий. *)
Definition marked_translate_context (d : RuleFormulas.context) :
    marked_context := map marked_translate_closure d.

(** Стирание переведённого замыкания даёт обычный перевод замыкания. *)
Lemma erase_marked_translate_closure : forall c,
  erase_closure (marked_translate_closure c) =
  RuleTranslationSyntax.translate_closure c.
Proof.
  intros [B d e]. unfold erase_closure, marked_translate_closure,
    RuleTranslationSyntax.translate_closure. simpl.
  rewrite (proj2 erase_marked_translate B d). reflexivity.
Qed.

(** То же совпадение сохраняется для произвольного программного контекста. *)
Lemma erase_marked_translate_context : forall d,
  erase_context (marked_translate_context d) =
  RuleTranslationSyntax.translate_context d.
Proof.
  intros d. unfold erase_context, marked_translate_context,
    RuleTranslationSyntax.translate_context. rewrite map_map.
  apply map_ext. apply erase_marked_translate_closure.
Qed.
