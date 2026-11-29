From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Pure.PureFormulas Pure.PureSolution HM.Program.HMProgram
  HM.Lexical.HMLexical.
Require Import Rule.Reduction.Ranked.RuleReductionRankedUniform.

(** * Жёсткие головы локальных формул в ранговом выводе

    Эта грамматика допускает произвольные тела правил, типовые термы,
    кванторы и метки в телах. Ограничена только голова локального имени.
    Поэтому леммы применимы к законам и выведенным схемам лишь после
    отдельного доказательства принадлежности соответствующей формулы
    грамматике; такое происхождение здесь не предполагается автоматически. *)

(** Все головы формулы являются связываниями одного жёсткого ключа.
    Конъюнкция отсутствует, но телескоп кванторов произвольной длины
    и произвольное чистое тело закона допускаются. *)
Fixpoint hm_marked_keyed (key : variable) {B}
    (c : marked_clause B) : Prop :=
  match c with
  | MDAtom p h | MDImplies _ p h =>
      p = hm_binding /\ exists t, h = Con (EVar key) t
  | MDForall c' => hm_marked_keyed key c'
  | MDAnd _ _ => False
  end.

(** Подстановка сохраняет жёсткий ключ при произвольных образах и уровнях,
    не ограничивая свободные переменные тела и типа. *)
Lemma hm_marked_keyed_solution : forall key B (c : marked_clause B),
    hm_marked_keyed key c -> forall rho,
    hm_marked_keyed key (marked_solution_clause rho c).
Proof.
  intros key B c. induction c; intros H rho; simpl in *.
  - destruct H as [-> [u ->]]. split; [reflexivity|eexists; reflexivity].
  - destruct H as [-> [u ->]]. split; [reflexivity|eexists; reflexivity].
  - now apply IHc.
  - contradiction.
Qed.

(** Предикаты атомарных голов формулы, без анализа её тел. *)
Fixpoint hm_marked_heads {B} (c : marked_clause B) : list nat :=
  match c with
  | MDAtom p _ | MDImplies _ p _ => [p]
  | MDForall c' => hm_marked_heads c'
  | MDAnd a b => hm_marked_heads a ++ hm_marked_heads b
  end.

(** Обратный ранговый вывод может выбрать только перечисленную голову. *)
Lemma hm_marked_back_head : forall h r n l ctx B (env : environment B)
    (c : marked_clause B) p arg,
    ranked_uniform_back h r n l ctx B env c p arg ->
    In p (hm_marked_heads c).
Proof.
  intros h r n l ctx B env c p arg H.
  induction H; simpl; auto using in_or_app.
Qed.

(** Подстановка меняет термы, но не предикаты голов. *)
Lemma hm_marked_heads_solution : forall B (c : marked_clause B) rho,
    hm_marked_heads (marked_solution_clause rho c) = hm_marked_heads c.
Proof.
  intros B c. induction c; intros rho; simpl; auto.
  now rewrite IHc1, IHc2.
Qed.

(** Все девять исходных клауз имеют только ожидаемые предикаты голов:
    две клаузы поиска и семь клауз типизации. *)
Lemma hm_program_marked_heads :
    map (fun c => hm_marked_heads (marked_translate_clause c)) hm_program =
    [[hm_lookup]; [hm_lookup]; [hm_typeof]; [hm_typeof]; [hm_typeof];
     [hm_typeof]; [hm_typeof]; [hm_typeof]; [hm_typeof]].
Proof. reflexivity. Qed.

(** Программная формула не может непосредственно вывести локальное
    связывание. Чтобы заключить, откуда оно приходит в конкретном выводе,
    нужно отдельно ограничить остальные формулы его контекста. *)
Lemma hm_program_no_binding_back : forall c h r n l ctx
    (env : environment Empty_set) arg,
    In c hm_program ->
    ~ ranked_uniform_back h r n l ctx Empty_set env
        (marked_translate_clause c) hm_binding arg.
Proof.
  intros c h r n l ctx env arg H HB.
  apply hm_marked_back_head in HB.
  assert (Hin : In (hm_marked_heads (marked_translate_clause c))
      (map (fun c => hm_marked_heads (marked_translate_clause c))
        hm_program)) by (apply in_map_iff; exists c; auto).
  rewrite hm_program_marked_heads in Hin. simpl in Hin.
  repeat destruct Hin as [Hin|Hin]; try contradiction;
    rewrite <- Hin in HB; simpl in HB;
    unfold hm_binding, hm_lookup, hm_typeof in HB; intuition congruence.
Qed.

(** Отсутствие локального связывания в программе сохраняется после любой
    подстановки, в том числе с неограниченными образами и уровнями. *)
Lemma hm_program_solution_no_binding_back : forall c h r n l ctx
    (env : environment Empty_set) rho arg,
    In c hm_program ->
    ~ ranked_uniform_back h r n l ctx Empty_set env
        (marked_solution_clause rho (marked_translate_clause c))
        hm_binding arg.
Proof.
  intros c h r n l ctx env rho arg H HB.
  apply hm_marked_back_head in HB. rewrite hm_marked_heads_solution in HB.
  assert (Hin : In (hm_marked_heads (marked_translate_clause c))
      (map (fun c => hm_marked_heads (marked_translate_clause c))
        hm_program)) by (apply in_map_iff; exists c; auto).
  rewrite hm_program_marked_heads in Hin. simpl in Hin.
  repeat destruct Hin as [Hin|Hin]; try contradiction;
    rewrite <- Hin in HB; simpl in HB;
    unfold hm_binding, hm_lookup, hm_typeof in HB; intuition congruence.
Qed.

(** Монолитный факт и схема локальной грамматики имеют их объявленный ключ. *)
Lemma hm_local_marked_keyed : forall b,
    hm_marked_keyed (hm_local_key b)
      (marked_translate_clause (hm_local_clause b)).
Proof. intros [k t|k t]; simpl; split; eauto. Qed.

(** Исходный чистый закон [let] имеет тот же жёсткий ключ; наличие тела
    не превращает его голову в предикат типизации или поиска. *)
Lemma hm_let_law_marked_keyed : forall value names key,
    hm_marked_keyed key (marked_translate_clause (hm_let_law value names key)).
Proof. intros; simpl; split; [reflexivity|eauto]. Qed.

(** При обратном ранговом выводе из локальной формулы предикат и ключ
    определяются её головой; высота, ранг, контекст, свидетели кванторов
    и терм типа произвольны. *)
Lemma hm_marked_keyed_back : forall h r n l ctx B (env : environment B)
    (c : marked_clause B) p arg key,
    ranked_uniform_back h r n l ctx B env c p arg ->
    hm_marked_keyed key c ->
    p = hm_binding /\ exists ty, arg = Con (EVar key) ty.
Proof.
  intros h r n l ctx B env c p arg key H.
  induction H; intros K; simpl in K; try contradiction.
  - destruct K as [-> [u ->]]. simpl. split; [reflexivity|eauto].
  - destruct K as [-> [u ->]]. simpl. split; [reflexivity|eauto].
  - now apply IHranked_uniform_back.
Qed.

(** Ни одна локальная формула грамматики не может вывести атом поиска или
    типизации; утверждение сохраняется после произвольной подстановки. *)
Lemma hm_local_solution_no_lookup_or_typeof :
    forall h r n l ctx B (env : environment B) (c : marked_clause B)
      key rho p arg,
    hm_marked_keyed key c -> (p = hm_lookup \/ p = hm_typeof) ->
    ~ ranked_uniform_back h r n l ctx B env (marked_solution_clause rho c)
        p arg.
Proof.
  intros h r n l ctx B env c key rho p arg K P D.
  apply hm_marked_keyed_back with (key := key) in D.
  - destruct D as [E _]. unfold hm_binding, hm_lookup, hm_typeof in *.
    intuition congruence.
  - now apply hm_marked_keyed_solution.
Qed.

(** Новый ключ, отсутствующий в сохранённой среде, не применим к имени,
    найденному по любому её корректному индексу; подстановка произвольна. *)
Lemma hm_fresh_key_excludes_old_lookup :
    forall xs i old key h r n l ctx B (env : environment B)
      (c : marked_clause B) rho ty,
    nth_error xs i = Some old -> ~ In key xs ->
    hm_marked_keyed key c ->
    ~ ranked_uniform_back h r n l ctx B env (marked_solution_clause rho c)
        hm_binding (Con (EVar old) ty).
Proof.
  intros xs i old key h r n l ctx B env c rho ty N Fresh K.
  intros H.
  assert (K' := hm_marked_keyed_solution key B c K rho).
  apply hm_marked_keyed_back with (key := key) in H; auto.
  destruct H as [_ [u E]].
  assert (key = old) by congruence. subst key.
  apply Fresh. eapply nth_error_In; eauto.
Qed.

(** Другой ключ не может быть использован при обратном выводе конкретного
    атома связывания, даже если тип атома содержит произвольный терм. *)
Lemma hm_marked_keyed_back_other : forall h r n l ctx B
    (env : environment B) (c : marked_clause B) key old ty,
    key <> old -> hm_marked_keyed key c ->
    ~ ranked_uniform_back h r n l ctx B env c hm_binding
        (Con (EVar old) ty).
Proof.
  intros h r n l ctx B env c key old ty Different K H.
  apply hm_marked_keyed_back with (key := key) in H; auto.
  destruct H as [_ [t E]]. inversion E. congruence.
Qed.

(** Удаляемый хвост содержит только локальные формулы с ключами вне старой
    среды. Тогда ни одно его замыкание не может быть выбранным в узле
    обратного вывода для связывания найденного старого имени. Окружения
    замыканий, тело, ранг и уровни произвольны. *)
Lemma hm_later_context_cannot_bind_old :
    forall later xs i old h r n l ctx cl ty,
    nth_error xs i = Some old ->
    (forall c, In c later ->
       exists key, ~ In key xs /\ hm_marked_keyed key (marked_body c)) ->
    In cl later ->
    ~ ranked_uniform_back h r n l ctx (marked_binders cl) (marked_env cl)
        (marked_body cl) hm_binding (Con (EVar old) ty).
Proof.
  intros later xs i old h r n l ctx cl ty N Shape Member D.
  destruct (Shape cl Member) as [key [Fresh Keyed]].
  apply hm_marked_keyed_back with (key := key) in D; auto.
  destruct D as [_ [u E]].
  assert (key = old) by congruence. subst key.
  apply Fresh. eapply nth_error_In; eauto.
Qed.
