From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Matching.Matching Rule.MatchingSyntax.RuleMatchingSyntax Rule.MatchingSyntax.RuleMatchingSyntaxSoundness Rule.MatchingSyntax.RuleMatchingSyntaxExtends Rule.MatchingSyntax.RuleMatchingSyntaxProjections
  Rule.RuleFormulas.

Module RF := RuleFormulas.
Module S := RuleMatchingSyntax.
Module M := Matching.

(** * Раскрытие и подстановка в формулах

    Определения раскрытия и подстановки заданы отдельно от слоя
    [RulePreparationDerive]. [reveal_goal] поднимает [opening] под кванторами и
    телескопом так же, как [RuleMatchingSyntax.match_gpair] при
    сопоставлении. Подстановка действует на логические переменные и
    сохраняет связанные синтаксические имена, поэтому захвата не происходит. *)

(** ** Раскрытие внешних связанных переменных в формулах *)
Fixpoint reveal_goal {B} (op : S.opening B) (g : RF.goal B) : RF.goal B :=
  (match g in RF.goal B0 return S.opening B0 -> RF.goal B0 with
   | RF.GAtom p t => fun o => RF.GAtom p (S.reveal_term o t)
   | RF.GEq a b => fun o => RF.GEq (S.reveal_term o a) (S.reveal_term o b)
   | RF.GTrue => fun _ => RF.GTrue
   | RF.GFalse => fun _ => RF.GFalse
   | RF.GAnd a b => fun o =>
       RF.GAnd (reveal_goal o a) (reveal_goal o b)
   | RF.GOr a b => fun o =>
       RF.GOr (reveal_goal o a) (reveal_goal o b)
   | RF.GExists a => fun o =>
       RF.GExists (reveal_goal (S.option_opening o) a)
   | RF.GForall a => fun o =>
       RF.GForall (reveal_goal (S.option_opening o) a)
   | RF.GImplies d a => fun o =>
       RF.GImplies (reveal_clause o d) (reveal_goal o a)
   | RF.GRule q n a d k => fun o =>
       RF.GRule (reveal_goal o q) n
         (reveal_goal (S.binders_opening o n) a)
         (reveal_clause (S.binders_opening o n) d)
         (reveal_goal o k)
   end) op

with reveal_clause {B} (op : S.opening B) (d : RF.clause B) : RF.clause B :=
  (match d in RF.clause B0 return S.opening B0 -> RF.clause B0 with
   | RF.DAtom p t => fun o => RF.DAtom p (S.reveal_term o t)
   | RF.DImplies g p t => fun o =>
       RF.DImplies (reveal_goal o g) p (S.reveal_term o t)
   | RF.DForall d => fun o =>
       RF.DForall (reveal_clause (S.option_opening o) d)
   | RF.DAnd d e => fun o =>
       RF.DAnd (reveal_clause o d) (reveal_clause o e)
   end) op.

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

(** Раскрытие не меняет поднятый runtime-терм (в нём нет связанных переменных). *)
Lemma reveal_lift_runtime {B} (op : S.opening B) (r : runtime_term) :
  S.reveal_term op (lift_runtime r : term B) = lift_runtime r.
Proof.
  induction r as [x|x|z|c|a IHa b IHb];
    cbn [lift_runtime S.reveal_term].
  - reflexivity. - reflexivity. - destruct z. - reflexivity.
  - rewrite IHa, IHb. reflexivity.
Qed.

(** ** Порядок σ и раскрытия env

    Перестановка [solution_term] и [reveal_term] неверна на внешних [BVar]:
    пусть [op b = Some (LVar y)] и [sigma y = Cst 0]. Тогда
    [solution_term sigma (reveal_term op (BVar b)) = Cst 0], а
    [reveal_term op (solution_term sigma (BVar b)) = LVar y].
    Поскольку [match_goal_full] сопоставляет уже раскрытые термы, нужный
    порядок для рассматриваемого равенства — сначала раскрытие, затем σ. *)
(** ** Граница доказанных формульных свойств

    Ниже доказаны случаи атома и равенства для пар целей, а также сохранение
    хранилища для произвольных пар. Общие звуковость и полнота
    [match_goal_full] и [match_clause_full] доказаны в последующем модуле
    [RuleMatchingSyntaxFullSpec] относительно допустимых односторонних
    runtime-подстановок, но не в этом модуле. *)
(** ** Атомарная корректность (σ после раскрытия)

    Считывающая подстановка результата применяется к уже раскрытой левой
    формуле и сравнивается с раскрытой правой формулой. *)
(** Раскрытие env сохраняет вхождения свободных логических переменных:
    если [x] входит в исходный терм, оно входит и в раскрытый. *)
Lemma occurs_syntax_reveal_mono : forall B (op : S.opening B) x t,
  occurs_syntax x t -> occurs_syntax x (S.reveal_term op t).
Proof.
  intros B op x t; induction t as [y|y|b|c|a IHa b' IHb]; cbn [S.reveal_term occurs_syntax].
  - exact (fun H => H). - exact (fun H => H). - intro H; contradiction. - exact (fun H => H).
  - intros [H|H]; [left; auto|right; auto].
Qed.

(** ** Звуковость пар на атомарных случаях *)
Lemma match_gpair_sound_atom : forall (B:Type) n t u op beq bindable s out,
  S.match_gpair op beq bindable (S.gpAtom n t u) s = Some out ->
  sigma_subst_goal (M.match_image bindable out)
    (reveal_goal op (@RuleMatchingSyntaxProjections.left_goal B (S.gpAtom n t u))) =
  reveal_goal op (@RuleMatchingSyntaxProjections.right_goal B (S.gpAtom n t u)).
Proof.
  intros B n t u op beq bindable s out H.
  cbn [S.match_gpair] in H.
  destruct (Nat.eq_dec n n) as [E|E]; [|contradiction].
  cbn [RuleMatchingSyntaxProjections.left_goal RuleMatchingSyntaxProjections.right_goal
       reveal_goal sigma_subst_goal].
  change (RF.GAtom n (solution_term (M.match_image bindable out)
            (S.reveal_term op t)) = RF.GAtom n (S.reveal_term op u)).
  f_equal. eapply @match_term_full_sound_general; exact H.
Qed.

(** Для равенства последовательно сопоставляются две пары термов. Расширение
    промежуточного хранилища сохраняет образ первой пары на втором шаге. *)
Lemma match_gpair_sound_eq : forall (B:Type) a b c d op beq bindable s out,
  S.match_gpair op beq bindable (S.gpEq a b c d) s = Some out ->
  sigma_subst_goal (M.match_image bindable out)
    (reveal_goal op (@RuleMatchingSyntaxProjections.left_goal B (S.gpEq a b c d))) =
  reveal_goal op (@RuleMatchingSyntaxProjections.right_goal B (S.gpEq a b c d)).
Proof.
  intros B a b c d op beq bindable s out H.
  cbn [S.match_gpair] in H.
  destruct (S.match_term_full beq bindable (S.reveal_term op a)
              (S.reveal_term op c) s) as [mid|] eqn:M1; [|discriminate].
  cbn [RuleMatchingSyntaxProjections.left_goal RuleMatchingSyntaxProjections.right_goal reveal_goal sigma_subst_goal].
  change (RF.GEq (solution_term (M.match_image bindable out) (S.reveal_term op a))
                 (solution_term (M.match_image bindable out) (S.reveal_term op b)) =
          RF.GEq (S.reveal_term op c) (S.reveal_term op d)).
  assert (EXT : lookup_extends mid out) by
    exact (@RuleMatchingSyntaxSoundness.match_term_full_extends B bindable beq
      (S.reveal_term op b) (S.reveal_term op d) mid out H).
  f_equal.
  + rewrite (@solution_term_image_agree B bindable (S.reveal_term op a) mid out EXT
      (fun z Oz Z => @RuleMatchingSyntaxSoundness.match_term_full_occurs_bound B bindable beq
         (S.reveal_term op a) (S.reveal_term op c) s mid M1 z Z Oz)).
    exact (@match_term_full_sound_general B bindable beq _ _ s mid M1).
  + exact (@match_term_full_sound_general B bindable beq _ _ mid out H).
Qed.
(** ** Сохранение хранилища на формульных парах

    Из взаимного результата для пар получаем его две проекции: успешное
    сопоставление сохраняет видимые входные связи как для целей, так и для
    программных формул. Эти леммы не утверждают полноту сопоставления. *)
Lemma match_gpair_extends : forall B (op : S.opening B) (beq : S.eq_dec B)
  bindable p s out,
  S.match_gpair op beq bindable p s = Some out -> lookup_extends s out.
Proof.
  pose proof RuleMatchingSyntaxExtends.gpair_cpair_extends_conj as H.
  intros B op beq bindable p s out X. exact ((proj1 H B) p op beq bindable s out X).
Qed.

(** Аналогичное сохранение для пары программных формул. *)
Lemma match_cpair_extends : forall B (op : S.opening B) (beq : S.eq_dec B)
  bindable p s out,
  S.match_cpair op beq bindable p s = Some out -> lookup_extends s out.
Proof.
  pose proof RuleMatchingSyntaxExtends.gpair_cpair_extends_conj as H.
  intros B op beq bindable p s out X. exact ((proj2 H B) p op beq bindable s out X).
Qed.



(** ** Вхождения связываемых переменных в формульных парах

    Свойство о наличии связи для каждой логической переменной из [bindable],
    встречающейся в левой раскрытой формуле при успешном сопоставлении,
    доказано позднее в [RuleMatchingSyntaxFullSpec], но не в этом модуле. *)
(** Вхождения логической переменной в формулы *)
Fixpoint occurs_goal (x : variable) {B} (g : RF.goal B) : Prop :=
  match g with
  | RF.GAtom _ t => occurs_syntax x t
  | RF.GEq a b => occurs_syntax x a \/ occurs_syntax x b
  | RF.GTrue | RF.GFalse => False
  | RF.GAnd a b | RF.GOr a b => occurs_goal x a \/ occurs_goal x b
  | RF.GExists a | RF.GForall a => occurs_goal x a
  | RF.GImplies d a => occurs_clause x d \/ occurs_goal x a
  | RF.GRule q _ a d k =>
      occurs_goal x q \/ occurs_goal x a \/ occurs_clause x d \/ occurs_goal x k
  end
with occurs_clause (x : variable) {B} (d : RF.clause B) : Prop :=
  match d with
  | RF.DAtom _ t => occurs_syntax x t
  | RF.DImplies g _ t => occurs_goal x g \/ occurs_syntax x t
  | RF.DForall d => occurs_clause x d
  | RF.DAnd d e => occurs_clause x d \/ occurs_clause x e
  end.
