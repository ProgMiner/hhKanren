From Stdlib Require Import List Sorting.Permutation.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Substitution.SubstitutionNormal Rule.RuleFormulas
  Rule.Preparation.RulePreparation Rule.Preparation.RulePreparationDerive
  Rule.Reduction.Syntactic.RuleReductionSyntacticBridge.

Module RF := RuleFormulas.
Module RD := RulePreparationDerive.

(** * Символическое обобщение без входного хранилища

    Для изучения продолжения после [GRule] отделяем построение производной
    программной формулы от конкретного исполнения. [theta] — одновременная
    подстановка решения запроса, а [matching] — частичная функция связей
    сопоставления. Она сохраняет и домен: сравнения образа с тождественным
    недостаточно, поскольку явная тождественная связь тоже является записью.

    Конкретная [RulePreparation.prepare] выделяет список свежих логических
    переменных текущего уровня и раскрывает ими телескоп посылки и
    заключения. Затем она раскрывает внешнее лексическое окружение,
    сохраняя внутренние связанные переменные, нормализует образец и запрос
    и запускает полный формульный matcher. Свежесть относительно хранилища
    и запроса требует гипотез корректности узла; само выделение даёт
    границы и попарную различность имён. Успех подготовки при существовании
    допустимого одностороннего решения доказан отдельно в
    [RulePreparationFullSpec.prepare_full_complete]; он не означает успеха
    последующего поиска.

    Здесь же [vs], открытые формулы и [matching] задаются параметрами:
    символическая свежесть не возникает автоматически из их произвольного
    выбора. [LVar] обозначает логическую, [EVar] — eigen-переменную,
    [BVar] — связанную переменную; значения окружения и образы подстановок
    являются runtime-термами. Поддержка контекста учитывает его клаузы
    и их окружения; для обобщения имеет значение принадлежность имени
    этой поддержке, а не порядок выбора клауз при исполнении. *)

(** Список свободных логических имён образа терма при [theta] и
    лексическом окружении: [LVar] раскрывается подстановкой, [BVar] —
    окружением с последующим применением [theta], [EVar] не добавляет
    логических имён. Порядок и повторы списка сохраняются. *)
Fixpoint symbolic_term_support {B} (theta : variable -> runtime_term)
    (env : environment B) (t : term B) : list variable :=
  match t with
  | LVar x => term_logical_support (theta x)
  | EVar _ => []
  | BVar b => term_logical_support (instance theta (env b))
  | Cst _ => []
  | Con a b =>
      symbolic_term_support theta env a ++ symbolic_term_support theta env b
  end.

(** Взаимный обход списков имён цели и программной формулы охватывает все
    части вложенного [GRule]. При входе под квантор или телескоп новое
    связанное имя получает константу, не вносящую свободных логических
    имён; внешние значения окружения сохраняются. Это приём вычисления
    списка, а не раскрытие квантора в самой формуле. *)
Fixpoint symbolic_goal_support {B} (theta : variable -> runtime_term)
    (env : environment B) (g : RF.goal B) : list variable :=
  match g in RF.goal B0 return environment B0 -> list variable with
  | RF.GAtom _ t => fun e => symbolic_term_support theta e t
  | RF.GEq a b => fun e =>
      symbolic_term_support theta e a ++ symbolic_term_support theta e b
  | RF.GTrue | RF.GFalse => fun _ => []
  | RF.GAnd a b | RF.GOr a b => fun e =>
      symbolic_goal_support theta e a ++ symbolic_goal_support theta e b
  | RF.GExists a | RF.GForall a => fun e =>
      symbolic_goal_support theta
        (fun x => match x with None => Cst 0 | Some b => e b end) a
  | RF.GImplies d a => fun e =>
      symbolic_clause_support theta e d ++ symbolic_goal_support theta e a
  | RF.GRule q n a d k => fun e =>
      symbolic_goal_support theta e q ++
      symbolic_goal_support theta (RD.env_binders n e) a ++
      symbolic_clause_support theta (RD.env_binders n e) d ++
      symbolic_goal_support theta e k
  end env
with symbolic_clause_support {B} (theta : variable -> runtime_term)
    (env : environment B) (d : RF.clause B) : list variable :=
  match d in RF.clause B0 return environment B0 -> list variable with
  | RF.DAtom _ t => fun e => symbolic_term_support theta e t
  | RF.DImplies g _ t => fun e =>
      symbolic_goal_support theta e g ++ symbolic_term_support theta e t
  | RF.DForall a => fun e =>
      symbolic_clause_support theta
        (fun x => match x with None => Cst 0 | Some b => e b end) a
  | RF.DAnd a b => fun e =>
      symbolic_clause_support theta e a ++ symbolic_clause_support theta e b
  end env.

(** Список логических имён образов программных формул лексического
    контекста после [theta], с конкатенацией списков замыканий. *)
Definition symbolic_context_support (theta : variable -> runtime_term)
    (ctx : RF.context) : list variable :=
  flat_map (fun c => symbolic_clause_support theta
    (RF.closure_env c) (RF.closure_clause c)) ctx.

(** Конкретная символическая производная [C]. Из имён образов открытых
    посылки [a] и заключения [d] исключаются выделенные [vs], получая
    [captured]. Из имён образа запроса [q] исключаются имена образа
    контекста и затем [captured]; это проектное ограничение обобщения.
    К результату добавляются выделенные имена без записи в [matching],
    повторы удаляются и по полученному списку выполняется закрытие.
    К заключению сначала применяется образ [matching], затем [theta].

    Это определение не предполагает ни состояния, ни исполнения и само
    не устанавливает истинность или выводимость производной. Использование
    этой клаузы в выводе продолжения требует отдельного контракта: для
    общего Rule он предъявляется в теореме полноты, а для HM доказывается
    на достижимых позициях. *)
Definition symbolic_derived {B} (theta : variable -> runtime_term)
    (matching : variable -> option runtime_term)
    (env : environment B) (q a : RF.goal B) (d : RF.clause B)
    (vs : list variable) (ctx : RF.context) : RF.clause B :=
  let captured := RD.list_minus
    (symbolic_goal_support theta env a ++
     symbolic_clause_support theta env d) vs in
  let general := RD.list_minus
    (RD.list_minus (symbolic_goal_support theta env q)
      (symbolic_context_support theta ctx)) captured in
  let remain := filter
    (fun x => match matching x with None => true | Some _ => false end) vs in
  let quantified := nodup variable_eq_dec (general ++ remain) in
  let image := fun x => match matching x with
    | None => LVar x | Some t => t end in
  RD.close_many quantified
    (RD.sigma_subst_clause theta (RD.sigma_subst_clause image d)).

(** Перестановка старых клауз меняет лишь порядок перечисления их
    поддержки. Вычитание проверяет принадлежность, поэтому список
    обобщаемых имён и закрытая производная буквально те же. *)
Lemma symbolic_derived_context_permutation :
  forall B theta matching (env : environment B) q a d vs ctx ctx',
  Permutation ctx ctx' ->
  symbolic_derived theta matching env q a d vs ctx =
  symbolic_derived theta matching env q a d vs ctx'.
Proof.
  intros B theta matching env q a d vs ctx ctx' Perm.
  assert (Same : forall x,
    In x (symbolic_context_support theta ctx) <->
    In x (symbolic_context_support theta ctx')).
  { intros x. unfold symbolic_context_support. rewrite !in_flat_map.
    split; intros (c & Member & Support); exists c; split; try exact Support.
    - exact (Permutation_in _ Perm Member).
    - exact (Permutation_in _ (Permutation_sym Perm) Member). }
  assert (Minus : forall xs,
    RD.list_minus xs (symbolic_context_support theta ctx) =
    RD.list_minus xs (symbolic_context_support theta ctx')).
  { intro xs. unfold RD.list_minus. apply filter_ext. intro x.
    specialize (Same x).
    destruct (in_dec variable_eq_dec x (symbolic_context_support theta ctx)),
      (in_dec variable_eq_dec x (symbolic_context_support theta ctx'));
      [reflexivity|tauto|tauto|reflexivity]. }
  unfold symbolic_derived. now rewrite Minus.
Qed.

(** Список имён символического терма совпадает со списком реализации, в том
    числе по порядку и кратности. *)
Lemma symbolic_term_support_normal :
  forall B (t : term B) s (S : store_normalizes s) (env : environment B),
  symbolic_term_support (normal_substitution s S) env t =
  RD.term_free_norm s S env t.
Proof.
  intros B t. induction t; intros s S env; simpl; try reflexivity.
  - now rewrite (instance_normal_substitution s (normal_substitution s S)
      (normal_substitution_correct s S) (env b) (normal_form s S (env b))
      (normal_form_correct s S (env b))).
  - now rewrite IHt1, IHt2.
Qed.

(** То же совпадение для полного взаимного синтаксиса. *)
Lemma symbolic_support_normal :
  (forall B (g : RF.goal B) s (S : store_normalizes s) env,
    symbolic_goal_support (normal_substitution s S) env g =
    RD.goal_free_norm s S env g) /\
  (forall B (d : RF.clause B) s (S : store_normalizes s) env,
    symbolic_clause_support (normal_substitution s S) env d =
    RD.clause_free_norm s S env d).
Proof.
  apply RF.formula_mutual_ind; intros; simpl;
    repeat rewrite symbolic_term_support_normal;
    repeat match goal with
    | H : forall s (S : store_normalizes s) env, _ = _ |- _ =>
        rewrite H
    end; reflexivity.
Qed.

(** Список имён целого контекста также совпадает точно: индукция по
    контексту использует равенство для программных формул. *)
Lemma symbolic_context_support_normal :
  forall s (S : store_normalizes s) ctx,
  symbolic_context_support (normal_substitution s S) ctx =
  RD.context_free_support s S ctx.
Proof.
  intros s S ctx. unfold symbolic_context_support, RD.context_free_support.
  induction ctx as [|[B d env] ctx IH]; simpl; [reflexivity|].
  rewrite (proj2 symbolic_support_normal B d s S env), IH. reflexivity.
Qed.

(** Мост к конкретному [derive_ctx]: [theta] берётся как каноническая
    нормальная подстановка нормализуемого промежуточного хранилища, а
    [matching] — как чтение записей отдельного хранилища [sigma],
    передаваемого как результат сопоставления.
    Доказательство переписывает списки имён и использует совпадение
    нормализации с подстановкой в программную формулу.

    Равенство синтаксическое и справедливо для указанных аргументов;
    оно не доказывает, что [sigma] получено успешной [prepare], что
    промежуточное состояние достижимо, или что выполняется гипотеза
    достаточности продолжения. Эти обязательства относятся к связи с
    поиском и условной полноте, а не следуют из одного этого моста. *)
Theorem symbolic_derived_derive_ctx :
  forall B mid (S : store_normalizes (store mid)) (env : environment B)
    (q a : RF.goal B) (d : RF.clause B) vs sigma ctx,
  symbolic_derived (normal_substitution (store mid) S)
    (fun x => StoreImpl.lookup x sigma) env q a d vs ctx =
  RD.derive_ctx mid S env q a d vs sigma ctx.
Proof.
  intros B mid S env q a d vs sigma ctx.
  unfold symbolic_derived, RD.derive_ctx, RD.derive.
  rewrite !symbolic_context_support_normal.
  rewrite !(proj1 symbolic_support_normal),
    !(proj2 symbolic_support_normal).
  rewrite (proj2 RuleReductionSyntacticBridge.bridge_norm_sigma_subst).
  reflexivity.
Qed.
