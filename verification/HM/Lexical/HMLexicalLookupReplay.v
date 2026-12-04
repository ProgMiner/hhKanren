From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Pure.PureFormulas HM.Program.HMProgram
  HM.Lexical.HMLexicalHeads HM.Lexical.HMLexicalLookup.
Require Import Rule.Reduction.Ranked.RuleReductionRankedUniform.

(** * Точный перенос рангового вывода поиска в старый контекст

    Из вывода [lookup] можно удалить сегмент локальных связываний при
    явных условиях на головы и форму сохранённых клауз. В отличие от
    одной лишь однозначности результата здесь строится новый ранговый
    вывод и сохраняются его точные высота и ранг. *)

(** ** Структурные условия переноса и взаимная индукция *)

(** Все правила с головой [lookup] вызывают только один атом [lookup].
    Остальные клаузы и тела произвольны; под кванторами и конъюнкциями
    проверяются все ветви. *)
Fixpoint hm_lookup_replay_shape {B} (c : marked_clause B) : Prop :=
  match c with
  | MDAtom _ _ => True
  | MDImplies g p _ =>
      p = hm_lookup ->
      match g with
      | MGAtom q _ => q = hm_lookup
      | _ => False
      end
  | MDForall c' => hm_lookup_replay_shape c'
  | MDAnd a b => hm_lookup_replay_shape a /\ hm_lookup_replay_shape b
  end.

(** Достаточное структурное условие для удаления формул: все клаузы
    источника имеют нужную форму, а клаузы с головой [lookup] остаются
    буквально в целевом контексте вместе со своими окружениями. *)
Definition hm_lookup_replay_context (source target : marked_context) : Prop :=
  forall c, In c source ->
    hm_lookup_replay_shape (marked_body c) /\
    (In hm_lookup (hm_marked_heads (marked_body c)) -> In c target).

(** Взаимная индукция по настоящему ранговому выводу. Лемма для обратной
    цепочки взаимна с леммой для атома, так как рекурсивная клауза поиска
    вызывает следующий атом [lookup]. *)
Theorem hm_lookup_replay_mutual :
  (forall h r n l source B (env : environment B) g,
    ranked_uniform h r n l source B env g ->
    forall target, hm_lookup_replay_context source target ->
    match g with
    | MGAtom p _ => p = hm_lookup -> ranked_uniform h r n l target B env g
    | _ => True
    end) /\
  (forall h r n l source B (env : environment B) c p t,
    ranked_uniform_back h r n l source B env c p t ->
    forall target, hm_lookup_replay_context source target ->
      hm_lookup_replay_shape c -> p = hm_lookup ->
      ranked_uniform_back h r n l target B env c p t).
Proof.
  apply ranked_uniform_mutind; intros; simpl in *; try exact I.
  - subst p. eapply RU_atom.
    + apply (proj2 (H0 c i)). eapply hm_marked_back_head. exact r0.
    + eapply H; [exact H0|apply (proj1 (H0 c i))|reflexivity].
  - now apply RUB_fact.
  - apply RUB_rule; [exact e0|].
    specialize (H1 H2).
    destruct g; simpl in *; try contradiction.
    subst n0. now apply H.
  - apply RUB_and_l. eapply H; [exact H0|tauto|exact H2].
  - apply RUB_and_r. eapply H; [exact H0|tauto|exact H2].
  - eapply RUB_forall; [exact p0|]. eapply H; eauto.
Qed.

(** Формула без головы [lookup] автоматически имеет требуемую форму. *)
Lemma hm_lookup_replay_no_head : forall B (c : marked_clause B),
    ~ In hm_lookup (hm_marked_heads c) -> hm_lookup_replay_shape c.
Proof.
  intros B c. induction c; simpl; intros H; auto.
  - intros E. subst. exfalso. apply H. auto.
  - split; [apply IHc1|apply IHc2]; intro I; apply H;
      apply in_or_app; auto.
Qed.

(** Подстановка не изменяет предикаты и форму тел правил поиска. *)
Lemma hm_lookup_replay_shape_solution : forall B (c : marked_clause B) rho,
    hm_lookup_replay_shape c ->
    hm_lookup_replay_shape (marked_solution_clause rho c).
Proof.
  intros B c. induction c; intros rho H; simpl in *; auto.
  - intros E. specialize (H E). destruct m; simpl in *; auto.
  - destruct H. split; auto.
Qed.

(** Каждая статическая клауза HM сохраняет форму поиска при произвольной
    подстановке: две lookup-клаузы являются фактом и линейным правилом. *)
Lemma hm_program_lookup_replay_shape : forall c rho,
    In c hm_program ->
    hm_lookup_replay_shape (marked_solution_clause rho (marked_translate_clause c)).
Proof.
  intros c rho H. apply hm_lookup_replay_shape_solution.
  unfold hm_program in H. simpl in H.
  destruct H as [E|[E|H]].
  - subst c. simpl. exact I.
  - subst c. simpl. auto.
  - apply hm_lookup_replay_no_head.
    repeat destruct H as [E|H]; try contradiction; subst c;
      cbn [marked_translate_clause hm_marked_heads type_int type_bool type_var
        type_lam type_app type_pair type_let].
    all: unfold hm_lookup, hm_typeof; simpl; intuition discriminate.
Qed.

(** Ветвящееся локальное связывание не имеет голов поиска; свойства его
    произвольных тел и специализаций при этом не используются. *)
Lemma hm_keyed_tree_no_lookup_head :
    forall B (c : marked_clause B) env key,
    hm_environment_keyed_tree key env c ->
    ~ In hm_lookup (hm_marked_heads c).
Proof.
  intros B c. induction c; intros env key K; simpl in *.
  - destruct K as [E _]. unfold hm_lookup, hm_binding in *. intuition congruence.
  - destruct K as [E _]. unfold hm_lookup, hm_binding in *. intuition congruence.
  - apply IHc with (env := extend_environment (Cst 0) env) (key := key).
    apply K.
  - destruct K as [A B0]. intro I. apply in_app_or in I.
    destruct I as [I|I].
    + exact (IHc1 env key A I).
    + exact (IHc2 env key B0 I).
Qed.

(** ** Удаление поздних связываний из контекста *)

(** Удаляемый префикс может состоять из любых локальных связываний;
    старый хвост сохраняется целиком, а его клаузы поиска имеют указанную
    линейную форму. Свежесть ключей для этой леммы не требуется. *)
Lemma hm_lookup_replay_context_later :
    forall later old,
    (forall c, In c later ->
      exists key, hm_environment_keyed_tree key (marked_env c) (marked_body c)) ->
    (forall c, In c old -> hm_lookup_replay_shape (marked_body c)) ->
    hm_lookup_replay_context (later ++ old) old.
Proof.
  intros later old Later Old c Member.
  apply in_app_or in Member. destruct Member as [L|O].
  - destruct (Later c L) as [key K].
    assert (N : ~ In hm_lookup (hm_marked_heads (marked_body c))).
    { eapply hm_keyed_tree_no_lookup_head; exact K. }
    split; [now apply hm_lookup_replay_no_head|contradiction].
  - split; auto.
Qed.

(** Удаление поздних локальных связываний из настоящего рангового
    вывода поиска сохраняет его высоту, ранг, оценку и результат. *)
Theorem hm_lookup_replay_delete_later :
    forall h r n l later old B (env : environment B) t,
    (forall c, In c later ->
      exists key, hm_environment_keyed_tree key (marked_env c) (marked_body c)) ->
    (forall c, In c old -> hm_lookup_replay_shape (marked_body c)) ->
    ranked_uniform h r n l (later ++ old) B env (MGAtom hm_lookup t) ->
    ranked_uniform h r n l old B env (MGAtom hm_lookup t).
Proof.
  intros h r n l later old B env t Later Old D.
  pose proof (proj1 hm_lookup_replay_mutual h r n l (later ++ old)
    B env (MGAtom hm_lookup t) D old
    (hm_lookup_replay_context_later later old Later Old)) as H.
  now apply H.
Qed.

(** Все замыкания статической программы после произвольной подстановки
    имеют форму, допускающую перенос поиска. *)
Lemma hm_static_lookup_replay_shape : forall rho c,
    In c (marked_solution_context rho (marked_translate_context hm_context)) ->
    hm_lookup_replay_shape (marked_body c).
Proof.
  intros rho c H.
  unfold marked_solution_context, marked_translate_context, hm_context in H.
  repeat rewrite map_map in H.
  apply in_map_iff in H. destruct H as [d [E Member]]. subst c.
  cbn [marked_solution_closure marked_translate_closure].
  now apply hm_program_lookup_replay_shape.
Qed.

(** Полная лексическая форма: старые и новые локальные клаузы могут быть
    произвольными связываниями с любыми телами; статическая программа и все
    старые клаузы сохраняются дословно. *)
Theorem hm_lexical_lookup_replay :
    forall h r n l rho later oldlocal B (env : environment B) t,
    (forall c, In c later ->
      exists key, hm_environment_keyed_tree key (marked_env c) (marked_body c)) ->
    (forall c, In c oldlocal ->
      exists key, hm_environment_keyed_tree key (marked_env c) (marked_body c)) ->
    ranked_uniform h r n l
      (later ++ oldlocal ++
        marked_solution_context rho (marked_translate_context hm_context))
      B env (MGAtom hm_lookup t) ->
    ranked_uniform h r n l
      (oldlocal ++ marked_solution_context rho (marked_translate_context hm_context))
      B env (MGAtom hm_lookup t).
Proof.
  intros h r n l rho later oldlocal B env t Later Old D.
  eapply hm_lookup_replay_delete_later; [exact Later| |exact D].
  intros c Member. apply in_app_or in Member. destruct Member as [L|P].
  - destruct (Old c L) as [key K].
    apply hm_lookup_replay_no_head.
    eapply hm_keyed_tree_no_lookup_head; exact K.
  - now apply hm_static_lookup_replay_shape with (rho := rho).
Qed.

(** При вложенной лямбде или [let] новые локальные предположения стоят
    перед удаляемым поздним сегментом. Их необходимо сохранить, а не
    ошибочно удалить вместе с поздними связываниями. *)
Theorem hm_lookup_replay_retain_prefix :
    forall h r n l keep later old B (env : environment B) t,
    (forall c, In c keep ->
      exists key, hm_environment_keyed_tree key (marked_env c) (marked_body c)) ->
    (forall c, In c later ->
      exists key, hm_environment_keyed_tree key (marked_env c) (marked_body c)) ->
    (forall c, In c old -> hm_lookup_replay_shape (marked_body c)) ->
    ranked_uniform h r n l (keep ++ later ++ old) B env (MGAtom hm_lookup t) ->
    ranked_uniform h r n l (keep ++ old) B env (MGAtom hm_lookup t).
Proof.
  intros h r n l keep later old B env t Keep Later Old D.
  assert (Shape : hm_lookup_replay_context (keep ++ later ++ old) (keep ++ old)).
  { intros c Member. apply in_app_or in Member. destruct Member as [K|Rest].
    - destruct (Keep c K) as [key Keyed].
      split.
      + apply hm_lookup_replay_no_head.
        eapply hm_keyed_tree_no_lookup_head; exact Keyed.
      + intros _. apply in_or_app. now left.
    - apply in_app_or in Rest. destruct Rest as [L|O].
      + destruct (Later c L) as [key Keyed].
        assert (NoHead : ~ In hm_lookup (hm_marked_heads (marked_body c))).
        { eapply hm_keyed_tree_no_lookup_head; exact Keyed. }
        split; [now apply hm_lookup_replay_no_head|contradiction].
      + split; [now apply Old|].
        intros _. apply in_or_app. now right. }
  pose proof (proj1 hm_lookup_replay_mutual h r n l (keep ++ later ++ old)
    B env (MGAtom hm_lookup t) D (keep ++ old) Shape) as H.
  now apply H.
Qed.
