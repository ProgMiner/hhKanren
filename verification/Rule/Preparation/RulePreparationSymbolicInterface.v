From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Pure.PureFormulas Pure.PureSolution Pure.Uniform.PureUniform
  Rule.RuleFormulas Rule.MatchingSyntax.RuleMatchingSyntax
  Rule.MatchingSyntax.RuleMatchingSyntaxFullSpec.

Module RF := RuleFormulas.
Module PF := PureFormulas.
Module MS := RuleMatchingSyntax.
Module Spec := RuleMatchingSyntaxFullSpec.

(** * Локальный перенос к символической производной

    При доказательстве полноты недостаточно знать, что запрос и сопоставление
    успешны: продолжение должно остаться выводимым после замены исходного
    закона конкретной производной программной формулой. Ниже это требование
    сформулировано как гипотеза об отдельной секвенции, а не выведено из
    успешности подготовки. Символическое построение производной и его связь
    с [derive_ctx] описаны в [RulePreparationSymbolicGeneralization].

    В термах различаются логическая переменная [LVar], eigen-переменная
    [EVar] и связанная переменная [BVar]; runtime-терм не содержит свободных
    связанных переменных. Формулы интерфейса принадлежат полному чистому
    переводу: вложенные конструкции [GRule] не исключаются.

    [symbolic_continuation_sufficient] — отдельный интерфейс замены закона
    производной при уже данных решении запроса и остаточной подстановке.
    Направление противоположно равномерному сведению корректности:
    от исходного закона к производной. Здесь фиксируется только форма
    такого переноса. Теорема полноты использует индексированный
    [guided_indexed_local_rule_for], где дополнительно нужны выбор позиции
    запроса при каноническом входе и убывание ранговой меры. *)

(** Одна остаточная подстановка факторизует целевую на всех старых
    идентификаторах, независимо от уровня имени. *)
Definition symbolic_factor (bound : nat)
    (target query residual : variable -> runtime_term) : Prop :=
  forall x, fst x < bound ->
    subst_logical residual (query x) = target x.

(** Локальный контракт для конкретной символической производной [derived].
    [uniform] выражает выводимость чистой секвенции, а не непосредственно
    истинность в произвольной модели. [query_solution] — допустимая
    подстановка, при которой запрос выводим из [base]; [target] делает
    выводимым продолжение из [law :: base]. Три подстановки удовлетворяют
    [scoped_instance], и одна [residual] факторизует [target] через
    [query_solution] на всех идентификаторах ниже [old]. При этих гипотезах
    контракт требует выводимость продолжения из [derived] и образа [base],
    сначала при [query_solution], затем при [residual].

    Это только локальный интерфейс: параметр [derived] здесь ещё не
     фиксирован. Родственный контракт [local_symbolic_rule] подставляет
     конкретную символическую производную. Ни ответ поиска, ни
    исполнение, ни произвольное входное хранилище не предполагаются. *)
Definition symbolic_continuation_sufficient {B}
    (base : PF.context) (env : environment B) (level old : nat)
    (query continuation : PF.goal B) (law derived : PF.closure) : Prop :=
  forall bound target query_solution residual,
    scoped_instance target ->
    scoped_instance query_solution ->
    scoped_instance residual ->
    symbolic_factor old target query_solution residual ->
    uniform bound level (solution_context query_solution base) B
      (solution_environment query_solution env)
      (solution_goal query_solution query) ->
    uniform bound level (solution_context target (law :: base)) B
      (solution_environment target env)
      (solution_goal target continuation) ->
    uniform bound level
      (solution_context residual (derived :: solution_context query_solution base))
      B (solution_environment residual
        (solution_environment query_solution env))
      (solution_goal residual (solution_goal query_solution continuation)).

(** Факторизация сохраняет каждое старое имя; ограничение на уровень
    намеренно отсутствует. *)
Lemma symbolic_factor_old_name : forall old target query residual x,
  symbolic_factor old target query residual -> fst x < old ->
  subst_logical residual (query x) = target x.
Proof. intros; eauto. Qed.

(** Декларативная разрешимость одностороннего сопоставления гарантирует
    непринятие отказа полным matcher для произвольной цели, включая вложенный
    [GRule]. Это чисто синтаксический факт и не обещание ответа запроса. *)
Lemma symbolic_matching_not_rejected :
  forall B (env : environment B) beq xs g h s sigma,
  Spec.goal_solution env xs s g h sigma ->
  exists out, MS.match_goal_full env beq xs g h s = Some out.
Proof.
  intros. eapply (proj1 Spec.matching_full_complete); eauto.
Qed.
