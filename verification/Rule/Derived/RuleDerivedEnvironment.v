From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Substitution.SubstitutionNormal Pure.Uniform.PureUniformLemmaReuse
  Rule.RuleTranslation Rule.Preparation.RulePreparation Rule.Reduction.Syntactic.RuleReductionSyntacticBridge
  Rule.Reduction.Syntactic.RuleReductionSyntacticMatching Rule.Derived.RuleDerivedOpening.

Module RF := RuleFormulas.
Module RP := RulePreparation.
Module RT := RuleTranslation.

(** * Подстановка связанных имён в чистые формулы *)

(** Подстановка связанных имён термами над новым типом имён. Под каждым
    квантором подстановка поднимается, поэтому новое имя не захватывается. *)
Fixpoint full_env_goal {B C : Type} (f : B -> term C) (g : goal B) : goal C :=
  (match g in goal X return (X -> term C) -> goal C with
   | GAtom p t => fun h => GAtom p (RP.subst_binders_term h t)
   | GEq a b => fun h =>
       GEq (RP.subst_binders_term h a) (RP.subst_binders_term h b)
   | GTrue => fun _ => GTrue
   | GFalse => fun _ => GFalse
   | GAnd a b => fun h => GAnd (full_env_goal h a) (full_env_goal h b)
   | GOr a b => fun h => GOr (full_env_goal h a) (full_env_goal h b)
   | GExists a => fun h => GExists (full_env_goal (RP.lift_term_env h) a)
   | GForall a => fun h => GForall (full_env_goal (RP.lift_term_env h) a)
   | GImplies d a => fun h =>
       GImplies (full_env_clause h d) (full_env_goal h a)
   end) f
(** Аналогичный обход программных формул взаимно рекурсивен с целями. *)
with full_env_clause {B C : Type} (f : B -> term C) (d : clause B) : clause C :=
  (match d in clause X return (X -> term C) -> clause C with
   | DAtom p t => fun h => DAtom p (RP.subst_binders_term h t)
   | DImplies g p t => fun h =>
       DImplies (full_env_goal h g) p (RP.subst_binders_term h t)
   | DForall d => fun h => DForall (full_env_clause (RP.lift_term_env h) d)
   | DAnd a b => fun h => DAnd (full_env_clause h a) (full_env_clause h b)
   end) f.

(** Инстанцирование заменённого терма равно инстанцированию исходного
    терма составленным окружением; равенство типа имён не требуется. *)
Lemma full_env_instantiate_term : forall B C (f : B -> term C)
    (e : environment C) (t : term B),
  apply_bound_env e (RP.subst_binders_term f t) =
  apply_bound_env (fun b => apply_bound_env e (f b)) t.
Proof.
  unfold TermBinders.subst_binders_term.
  intros B C f e t; induction t; simpl; try reflexivity.
  now rewrite IHt1, IHt2.
Qed.

(** Последовательные переименования связанных имён терма сливаются
    структурно, без равенства самих функций переименования. *)
Lemma full_env_rename_term_compose : forall B C E (f : C -> E)
    (g : B -> C) (t : term B),
  RuleGuard.rename_binders_term f (RuleGuard.rename_binders_term g t) =
  RuleGuard.rename_binders_term (fun b => f (g b)) t.
Proof.
  unfold TermBinders.rename_binders_term.
  intros B C E f g t; induction t; simpl; try reflexivity.
  now rewrite IHt1, IHt2.
Qed.

(** Согласованная подстановка имён коммутирует с их переименованием
    на термах; условие на образы сформулировано поточечно. *)
Lemma full_env_rename_term_natural :
  forall B C D E (u : B -> C) (v : D -> E)
    (f : C -> term E) (h : B -> term D),
  (forall b, f (u b) = RuleGuard.rename_binders_term v (h b)) ->
  forall t,
    RP.subst_binders_term f (RuleGuard.rename_binders_term u t) =
    RuleGuard.rename_binders_term v (RP.subst_binders_term h t).
Proof.
  unfold TermBinders.subst_binders_term, TermBinders.rename_binders_term.
  intros B C D E u v f h Agree t; induction t; simpl; try reflexivity.
  - apply Agree.
  - now rewrite IHt1, IHt2.
Qed.

(** Поточечное согласование сохраняется при одновременном поднятии
    подстановок и переименований под квантор. *)
Lemma full_env_rename_lift_natural :
  forall B C D E (u : B -> C) (v : D -> E)
    (f : C -> term E) (h : B -> term D),
  (forall b, f (u b) = RuleGuard.rename_binders_term v (h b)) ->
  forall b,
    RP.lift_term_env f (option_map u b) =
    RuleGuard.rename_binders_term (option_map v)
      (RP.lift_term_env h b).
Proof.
  intros B C D E u v f h Agree [b|]; simpl; [|reflexivity].
  rewrite Agree, !full_env_rename_term_compose. reflexivity.
Qed.

(** Натуральность переименования распространяется на все чистые цели и
    программные формулы, включая импликацию и кванторы. *)
Lemma full_env_rename_formulas_natural :
  (forall B (g : goal B), forall C D E (u : B -> C) (v : D -> E)
      (f : C -> term E) (h : B -> term D),
    (forall b, f (u b) = RuleGuard.rename_binders_term v (h b)) ->
    full_env_goal f (RuleGuard.rename_binders_goal u g) =
    RuleGuard.rename_binders_goal v (full_env_goal h g)) /\
  (forall B (d : clause B), forall C D E (u : B -> C) (v : D -> E)
      (f : C -> term E) (h : B -> term D),
    (forall b, f (u b) = RuleGuard.rename_binders_term v (h b)) ->
    full_env_clause f (RuleGuard.rename_binders_clause u d) =
    RuleGuard.rename_binders_clause v (full_env_clause h d)).
Proof.
  apply formula_mutual_ind; intros; simpl;
    try reflexivity;
    try solve [f_equal; eauto using full_env_rename_term_natural,
      full_env_rename_lift_natural].
Qed.

(** Подстановка коммутирует со сдвигом охраны под программным квантором. *)
Corollary full_env_guard_shift : forall B C (f : B -> term C) (g : goal B),
  full_env_goal (RP.lift_term_env f) (RuleGuard.rename_binders_goal Some g) =
  RuleGuard.rename_binders_goal Some (full_env_goal f g).
Proof.
  intros B C f g.
  apply (proj1 full_env_rename_formulas_natural).
  intros b. reflexivity.
Qed.

(** Охрана программной формулы коммутирует с раскрытием имён. В случае
    программного квантора используется натуральность сдвига охраняющей цели. *)
Lemma full_env_pure_guard : forall B (d : clause B),
  forall C (f : B -> term C) a,
    full_env_clause f (RuleGuard.pure_guard a d) =
    RuleGuard.pure_guard (full_env_goal f a) (full_env_clause f d).
Proof.
  intros B d; induction d as [B p t|B g p t|B d IH|B d IH e IHe];
    intros C f a; simpl.
  - reflexivity.
  - reflexivity.
  - f_equal. rewrite IH, full_env_guard_shift. reflexivity.
  - f_equal; auto.
Qed.

(** Раскрытие внешних имён проходит через весь телескоп закона,
    сохраняя каждое введённое им имя связанным. *)
Lemma full_env_guard_close : forall B n C (f : B -> term C)
    (d : clause (RF.binders n B)),
  full_env_clause f (RT.guard_close n d) =
  RT.guard_close n (full_env_clause (RP.binders_term_env n f) d).
Proof.
  intros B n; induction n as [|n IH]; intros C f d; simpl.
  - reflexivity.
  - apply IH.
Qed.

(** Раскрытие коммутирует с полным законом, включая охрану и телескоп. *)
Lemma full_env_law : forall B n C (f : B -> term C)
    (a : goal (RF.binders n B)) (d : clause (RF.binders n B)),
  full_env_clause f (RT.law n a d) =
  RT.law n (full_env_goal (RP.binders_term_env n f) a)
    (full_env_clause (RP.binders_term_env n f) d).
Proof.
  intros. unfold RT.law.
  rewrite full_env_guard_close, full_env_pure_guard. reflexivity.
Qed.

(** Корректная подстановка связанных имён сохраняет корректность терма. *)
Lemma full_env_term_wf : forall B C (f : B -> term C) n l,
  (forall b, formula_term_wf n l (f b)) ->
  forall t, formula_term_wf n l t ->
    formula_term_wf n l (RP.subst_binders_term f t).
Proof.
  unfold TermBinders.subst_binders_term, TermBinders.formula_term_wf.
  intros B C f n l F t; induction t; simpl; intros W; auto.
  destruct W; split; auto.
Qed.

(** Подъём корректной подстановки под один связующий оператор корректен. *)
Lemma full_env_lift_wf : forall B C (f : B -> term C) n l,
  (forall b, formula_term_wf n l (f b)) ->
  forall b, formula_term_wf n l (RP.lift_term_env f b).
Proof.
  intros B C f n l F [b|]; simpl; auto.
  apply (proj2 (RuleGuard.rename_binders_term_wf _ _ (f b) (@Some C) n l)).
  apply F.
Qed.

(** Сохранение корректности для всех целей и программных формул. *)
Lemma full_env_formulas_wf :
  (forall B (g : goal B), forall C (f : B -> term C) n l,
    (forall b, formula_term_wf n l (f b)) -> goal_wf n l g ->
    goal_wf n l (full_env_goal f g)) /\
  (forall B (d : clause B), forall C (f : B -> term C) n l,
    (forall b, formula_term_wf n l (f b)) -> clause_wf n l d ->
    clause_wf n l (full_env_clause f d)).
Proof.
  apply formula_mutual_ind; intros; simpl in *;
    intuition eauto using full_env_term_wf, full_env_lift_wf.
Qed.

(** Поднятие отображения совместимо с добавлением нового значения
    окружения, в том числе если остальные имена раскрываются разными термами. *)
Lemma full_env_lift_instantiate : forall B C (f : B -> term C)
    (e : environment C) w b,
  apply_bound_env (extend_environment w e) (RP.lift_term_env f b) =
  extend_environment w (fun x => apply_bound_env e (f x)) b.
Proof.
  intros B C f e w [b|]; simpl; [|reflexivity].
  unfold TermBinders.rename_binders_term.
  induction (f b); simpl; try reflexivity.
  now rewrite IHt1, IHt2.
Qed.

(** Подстановка, тождественная на именах, сохраняет произвольный терм. *)
Lemma full_env_identity_term : forall B (f : B -> term B),
  (forall b, f b = BVar b) ->
  forall t, RP.subst_binders_term f t = t.
Proof.
  unfold TermBinders.subst_binders_term.
  intros B f F t; induction t; simpl; try reflexivity.
  - apply F.
  - now rewrite IHt1, IHt2.
Qed.

(** Подстановки, совпадающие на именах, дают одинаковый результат на
    термах и формулах без обращения к равенству функций. *)
Lemma full_env_term_pointwise : forall B C (f h : B -> term C),
  (forall b, f b = h b) ->
  forall t, RP.subst_binders_term f t = RP.subst_binders_term h t.
Proof.
  unfold TermBinders.subst_binders_term.
  intros B C f h Eq t; induction t; simpl; try reflexivity.
  - apply Eq.
  - now rewrite IHt1, IHt2.
Qed.

(** Поточечное согласование подстановок сохраняется под всеми
    связующими операторами целей и программных формул. *)
Lemma full_env_formulas_pointwise :
  (forall B (g : goal B), forall C (f h : B -> term C),
    (forall b, f b = h b) -> full_env_goal f g = full_env_goal h g) /\
  (forall B (d : clause B), forall C (f h : B -> term C),
    (forall b, f b = h b) -> full_env_clause f d = full_env_clause h d).
Proof.
  apply formula_mutual_ind; intros; simpl; try reflexivity;
    try solve [f_equal; eauto using full_env_term_pointwise].
  all: f_equal; apply H; intros [b|]; simpl; [now rewrite H0|reflexivity].
Qed.

(** Любая подстановка связанных имён сохраняет вложенный runtime-терм. *)
Lemma full_env_subst_lift_runtime : forall B C (f : B -> term C)
    (t : runtime_term),
  RP.subst_binders_term f (lift_runtime t) = lift_runtime t.
Proof.
  unfold TermBinders.subst_binders_term.
  intros B C f t; induction t as [x|x|b|c|a IHa d IHd]; simpl;
    try reflexivity.
  - destruct b.
  - now rewrite IHa, IHd.
Qed.

(** Замена логических переменных и раскрытие связанных имён коммутируют,
    если образы раскрываемых имён согласованы поточечно. *)
Lemma full_env_solution_term : forall B C (f h : B -> term C) rho,
  (forall b, f b = solution_term rho (h b)) ->
  forall t,
    RP.subst_binders_term f (solution_term rho t) =
    solution_term rho (RP.subst_binders_term h t).
Proof.
  unfold TermBinders.subst_binders_term.
  intros B C f h rho Agree t.
  induction t as [x|x|b|c|a IHa d IHd]; simpl; try reflexivity.
  - apply full_env_subst_lift_runtime.
  - apply Agree.
  - now rewrite IHa, IHd.
Qed.

(** Согласование образов сохраняется при проходе под квантор. *)
Lemma full_env_solution_lift : forall B C (f h : B -> term C) rho,
  (forall b, f b = solution_term rho (h b)) ->
  forall b, RP.lift_term_env f b =
    solution_term rho (RP.lift_term_env h b).
Proof.
  intros B C f h rho Agree [b|]; simpl; [|reflexivity].
  rewrite Agree.
  symmetry. apply RuleReductionSyntacticBridge.solution_rename_binders_term.
Qed.

(** Коммутация распространяется на произвольные цели и программные
    формулы; в частности, она применима к переводу вложенного [GRule]. *)
Lemma full_env_solution_formulas :
  (forall B (g : goal B), forall C (f h : B -> term C) rho,
    (forall b, f b = solution_term rho (h b)) ->
    full_env_goal f (solution_goal rho g) =
      solution_goal rho (full_env_goal h g)) /\
  (forall B (d : clause B), forall C (f h : B -> term C) rho,
    (forall b, f b = solution_term rho (h b)) ->
    full_env_clause f (solution_clause rho d) =
      solution_clause rho (full_env_clause h d)).
Proof.
  apply formula_mutual_ind; intros; simpl;
    try reflexivity;
    try solve [f_equal; eauto using full_env_solution_term,
      full_env_solution_lift].
Qed.

(** Композиция раскрытия одного класса связанных имён и произвольной
    подстановки остальных имён на термах. *)
Lemma full_env_open_term : forall B C D (pm : B -> option C) w
    (f : C -> term D) (h : B -> term D),
  (forall b, h b =
    match pm b with Some c => f c | None => lift_runtime w end) ->
  forall t,
    RP.subst_binders_term f (RuleInstantiation.rename_open_term pm w t) =
    RP.subst_binders_term h t.
Proof.
  unfold TermBinders.rename_open_term, TermBinders.subst_binders_term.
  intros B C D pm w f h Agree t.
  induction t as [x|x|b|c|a IHa d IHd]; simpl; try reflexivity.
  - rewrite Agree. destruct (pm b); [reflexivity|].
    apply full_env_subst_lift_runtime.
  - now rewrite IHa, IHd.
Qed.

(** Согласование двух раскрытий сохраняется под квантором. *)
Lemma full_env_open_lift : forall B C D (pm : B -> option C) w
    (f : C -> term D) (h : B -> term D),
  (forall b, h b =
    match pm b with Some c => f c | None => lift_runtime w end) ->
  forall b, RP.lift_term_env h b =
    match RuleInstantiation.lift_pmap pm b with
    | Some c => RP.lift_term_env f c
    | None => lift_runtime w
    end.
Proof.
  intros B C D pm w f h Agree [b|]; simpl; [|reflexivity].
  rewrite Agree. destruct (pm b); simpl; [reflexivity|].
  apply RuleReductionSyntacticBridge.rename_binders_lift_runtime.
Qed.

(** Композиция раскрытий формулируется взаимно для всех чистых целей и
    программных формул, без каких-либо ограничений на вложенные кванторы. *)
Lemma full_env_open_formulas :
  (forall B (g : goal B), forall C D (pm : B -> option C) w
      (f : C -> term D) (h : B -> term D),
    (forall b, h b =
      match pm b with Some c => f c | None => lift_runtime w end) ->
    full_env_goal f (pure_open_goal pm w g) = full_env_goal h g) /\
  (forall B (d : clause B), forall C D (pm : B -> option C) w
      (f : C -> term D) (h : B -> term D),
    (forall b, h b =
      match pm b with Some c => f c | None => lift_runtime w end) ->
    full_env_clause f (pure_open_clause pm w d) = full_env_clause h d).
Proof.
  apply formula_mutual_ind; intros; simpl; try reflexivity;
    try solve [f_equal; eauto using full_env_open_term, full_env_open_lift].
Qed.

(** Частное раскрытие окружением после открытия равно раскрытию исходным
    составленным окружением. *)
Corollary full_env_close_open :
  (forall B (g : goal B), forall C (pm : B -> option C) w (e : environment C),
    full_env_goal e (pure_open_goal pm w g) =
    full_env_goal (RuleReductionSyntacticBridge.env_of_pmap pm w e) g) /\
  (forall B (d : clause B), forall C (pm : B -> option C) w (e : environment C),
    full_env_clause e (pure_open_clause pm w d) =
    full_env_clause (RuleReductionSyntacticBridge.env_of_pmap pm w e) d).
Proof.
  split; intros; [apply (proj1 full_env_open_formulas)|
    apply (proj2 full_env_open_formulas)]; intros b;
    unfold RuleReductionSyntacticBridge.env_of_pmap;
    destruct (pm b); simpl; try reflexivity;
    symmetry; apply lift_runtime_runtime.
Qed.

(** Закрытие окружения коммутирует с runtime-подстановкой для всех чистых
    целей и программных формул, включая внутренние кванторы и импликации. *)
Corollary full_env_close_solution :
  (forall B (g : goal B) (e : environment B) rho,
    full_env_goal (solution_environment rho e) (solution_goal rho g) =
    solution_goal rho (full_env_goal e g)) /\
  (forall B (d : clause B) (e : environment B) rho,
    full_env_clause (solution_environment rho e) (solution_clause rho d) =
    solution_clause rho (full_env_clause e d)).
Proof.
  split; intros.
  - apply (proj1 full_env_solution_formulas). intros b.
    symmetry. apply Terms.solution_term_runtime.
  - apply (proj2 full_env_solution_formulas). intros b.
    symmetry. apply Terms.solution_term_runtime.
Qed.

(** Тождественная на именах подстановка сохраняет обе категории формул. *)
Lemma full_env_identity_formulas :
  (forall B (g : goal B) f,
    (forall b, f b = BVar b) -> full_env_goal f g = g) /\
  (forall B (d : clause B) f,
    (forall b, f b = BVar b) -> full_env_clause f d = d).
Proof.
  apply formula_mutual_ind; intros; simpl; f_equal;
    eauto using full_env_identity_term.
  all: apply H; intros [b|]; simpl; [now rewrite H0|reflexivity].
Qed.
