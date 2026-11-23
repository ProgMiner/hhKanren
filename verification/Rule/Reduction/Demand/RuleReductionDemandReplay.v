From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Pure.PureFormulas Pure.Uniform.PureUniform
  Pure.Uniform.PureUniformStructural
  Rule.Reduction.Demand.RuleReductionDemandAnnotations.

(** * Нулевая ветвь воспроизведения обращений

    Здесь закон и производная уже находятся под одной и той же подстановкой.
    Если выбранный исходный вывод совсем не обращается к отмеченному закону,
    закон удаляется, а корректная производная добавляется структурным
    ослаблением. Никакой контракт переноса атомов не предполагается.

    Этот результат не обрабатывает положительное число обращений, не
    отождествляет разные подстановки и не устанавливает продуктивного ранга.
    В частности, он не является доказательством центрального случая Rule
    для произвольного [symbolic_invariant]. Условная глобальная ранговая
    полнота опирается на отдельные предпосылки и не следует из этой нулевой
    ветви; положительные обращения требуют дополнительного рассуждения. *)

(** Выбранный вывод без обращений к закону можно воспроизвести с любой
    корректной производной вместо него, сохраняя остальные данные секвенции:
    сначала удаляется неиспользованное вхождение, затем применяется
    структурное ослабление. *)
Theorem demand_replay_zero :
  forall n l law derived base B (env : environment B) g,
  closure_wf n l derived ->
  demand_uniform n l
    ((true, law) :: map (fun c => (false, c)) base) B env g 0 ->
  uniform n l (derived :: base) B env g.
Proof.
  intros n l law derived base B env g W D.
  apply uniform_context_add; [exact W|].
  eapply derived_zero_demand_elimination; exact D.
Qed.

(** Каждый исходный вывод допускает разметку; если выбранная разметка
    имеет нулевой счётчик, предыдущее воспроизведение применимо.
    Счётчик относится к исходному выводу, а не к произвольному выводу
    результата и не является мерой продуктивности Rule. Разметка даёт
    некоторый счётчик, но не гарантирует, что он равен нулю. *)
Theorem demand_replay_annotate :
  forall n l law derived base B (env : environment B) g,
  closure_wf n l derived ->
  uniform n l (law :: base) B env g ->
  exists count,
    demand_uniform n l
      ((true, law) :: map (fun c => (false, c)) base) B env g count /\
    (count = 0 -> uniform n l (derived :: base) B env g).
Proof.
  intros n l law derived base B env g W U.
  destruct (derived_context_has_demand n l law base B env g U) as [count D].
  exists count. split; [exact D|].
  intro E. subst count. eapply demand_replay_zero; eauto.
Qed.
