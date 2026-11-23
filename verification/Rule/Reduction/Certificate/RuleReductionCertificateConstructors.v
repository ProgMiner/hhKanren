From Stdlib Require Import List Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution Pure.PureFormulas
  Rule.RuleFormulas Rule.Search.RuleSearch Rule.Search.Invariants.RuleSearchInvariants
  Rule.Search.Scheduling.RuleSearchScheduling Rule.Reduction.Certificate.RuleReductionCertificateFinite
  Unification.Unification.

Module RF := RuleFormulas.
Module RS := RuleSearch.
Module Inv := RuleSearchInvariants.
Module Sched := RuleSearchScheduling.
Module Cert := RuleReductionCertificateFinite.

(** * Логические правила конечного сертификата

    Эти леммы собирают сертификат непосредственно из сертификатов
    непосредственных подзадач. Они действуют для полного языка, включая
    вложенные [GRule], и не утверждают существование подсертификатов. Вместе
    с [finite_certificate_forward] они описывают сборку выбранной ветви,
    после чего [finite_certificate_answer] переносит её ответ в исполнение.
    Для сумм корректность даёт готовность невыбранной ветви, а не её успех. *)

(** Конъюнкция последовательно использует конкретный промежуточный ответ.
    Шаг раскрытия и структурная корректность произведения позволяют
    соединить сертификаты первой цели и продолжения на этом состоянии. *)
Lemma certificate_and : forall B ctx (env : environment B) level a b s mid out,
  RS.leaf_wf ctx env level (RF.GAnd a b) s ->
  Cert.finite_certificate (RS.RLeaf ctx env level a s) mid ->
  Cert.finite_certificate (RS.RLeaf ctx env level b mid) out ->
  Cert.finite_certificate (RS.RLeaf ctx env level (RF.GAnd a b) s) out.
Proof.
  intros B ctx env level a b s mid out W A B0.
  eapply Cert.Cert_leaf_step; [apply RS.Step_and|].
  eapply Cert.Cert_product with (bound := next_id s) (mid := mid).
  - change (Inv.tree_structural (next_id s)
      (Sched.and_product B ctx env level a b s)).
    now apply Sched.and_product_structural.
  - exact A.
  - exact B0.
Qed.

(** Левая ветвь дизъюнкции обслуживается при корректном листе справа. *)
Lemma certificate_or_left : forall B ctx (env : environment B) level a b s out,
  RS.leaf_wf ctx env level (RF.GOr a b) s ->
  Cert.finite_certificate (RS.RLeaf ctx env level a s) out ->
  Cert.finite_certificate (RS.RLeaf ctx env level (RF.GOr a b) s) out.
Proof.
  intros B ctx env level a b s out W A.
  eapply Cert.Cert_leaf_step; [apply RS.Step_or|].
  eapply Cert.Cert_sum_left; [|exact A].
  apply Inv.leaf_future_ready.
  unfold RS.leaf_wf in *. simpl in *. tauto.
Qed.

(** Аналогичный результат для правой ветви. *)
Lemma certificate_or_right : forall B ctx (env : environment B) level a b s out,
  RS.leaf_wf ctx env level (RF.GOr a b) s ->
  Cert.finite_certificate (RS.RLeaf ctx env level b s) out ->
  Cert.finite_certificate (RS.RLeaf ctx env level (RF.GOr a b) s) out.
Proof.
  intros B ctx env level a b s out W A.
  eapply Cert.Cert_leaf_step; [apply RS.Step_or|].
  eapply Cert.Cert_sum_right; [|exact A].
  apply Inv.leaf_future_ready.
  unfold RS.leaf_wf in *. simpl in *. tauto.
Qed.

(** Квантор существования использует фактическое свежее имя: один шаг поиска
    поднимает сертификат раскрытого тела к исходной цели. *)
Lemma certificate_exists : forall B ctx (env : environment B) level g s out,
  Cert.finite_certificate
    (RS.RLeaf ctx (extend_environment (fst (fresh level s)) env) level g
      (snd (fresh level s))) out ->
  Cert.finite_certificate (RS.RLeaf ctx env level (RF.GExists g) s) out.
Proof.
  intros. eapply Cert.Cert_leaf_step; [apply RS.Step_exists|eassumption].
Qed.

(** Всеобщая цель использует фактическую свежую eigen-переменную. *)
Lemma certificate_forall : forall B ctx (env : environment B) level g s out,
  Cert.finite_certificate
    (RS.RLeaf ctx (extend_environment (EVar (next_id s, S level)) env)
      (S level) g {| store := store s; next_id := S (next_id s) |}) out ->
  Cert.finite_certificate (RS.RLeaf ctx env level (RF.GForall g) s) out.
Proof.
  intros. eapply Cert.Cert_leaf_step; [apply RS.Step_forall|eassumption].
Qed.

(** Импликация добавляет ровно исходное лексическое замыкание. *)
Lemma certificate_implies : forall B ctx (env : environment B) level d g s out,
  Cert.finite_certificate (RS.RLeaf
    ({| RF.closure_binders := B; RF.closure_clause := d;
        RF.closure_env := env |} :: ctx) env level g s) out ->
  Cert.finite_certificate (RS.RLeaf ctx env level (RF.GImplies d g) s) out.
Proof.
  intros. eapply Cert.Cert_leaf_step; [apply RS.Step_implies|eassumption].
Qed.

(** Всеобщая программная формула раскрывается фактическим свежим именем. *)
Lemma certificate_back_forall :
  forall B ctx (env : environment B) level d p t s out,
  Cert.finite_certificate
    (RS.RBackchain ctx (extend_environment (fst (fresh level s)) env)
      level d p t (snd (fresh level s))) out ->
  Cert.finite_certificate (RS.RBackchain ctx env level (RF.DForall d) p t s) out.
Proof.
  intros. eapply Cert.Cert_back_step; [apply RS.Step_back_forall|eassumption].
Qed.

(** После унификации головы правило обратной цепочки передаёт точное
    промежуточное состояние сертификату тела. *)
Lemma certificate_back_rule :
  forall B ctx (env : environment B) level body p head t s mid out,
  unify [(instantiate env head, t)] s (Some mid) ->
  Cert.finite_certificate (RS.RLeaf ctx env level body mid) out ->
  Cert.finite_certificate
    (RS.RBackchain ctx env level (RF.DImplies body p head) p t s) out.
Proof.
  intros B ctx env level body p head t s mid out Unify Body.
  eapply Cert.Cert_back_step.
  - eapply RS.Step_back_implies_success; [reflexivity|exact Unify].
  - exact Body.
Qed.

(** Конъюнкция программных формул выбирает левую обратную цепочку. *)
Lemma certificate_back_and_left :
  forall B ctx (env : environment B) level a b p t s out,
  RS.backchain_wf ctx env level (RF.DAnd a b) t s ->
  Cert.finite_certificate (RS.RBackchain ctx env level a p t s) out ->
  Cert.finite_certificate (RS.RBackchain ctx env level (RF.DAnd a b) p t s) out.
Proof.
  intros B ctx env level a b p t s out W A.
  eapply Cert.Cert_back_step; [apply RS.Step_back_and|].
  eapply Cert.Cert_sum_left; [|exact A].
  eapply Inv.structural_future_ready with (bound := next_id s).
  simpl. split; [|lia].
  unfold RS.backchain_wf in *. simpl in *. tauto.
Qed.

(** Конъюнкция программных формул выбирает правую обратную цепочку. *)
Lemma certificate_back_and_right :
  forall B ctx (env : environment B) level a b p t s out,
  RS.backchain_wf ctx env level (RF.DAnd a b) t s ->
  Cert.finite_certificate (RS.RBackchain ctx env level b p t s) out ->
  Cert.finite_certificate (RS.RBackchain ctx env level (RF.DAnd a b) p t s) out.
Proof.
  intros B ctx env level a b p t s out W A.
  eapply Cert.Cert_back_step; [apply RS.Step_back_and|].
  eapply Cert.Cert_sum_right; [|exact A].
  eapply Inv.structural_future_ready with (bound := next_id s).
  simpl. split; [|lia].
  unfold RS.backchain_wf in *. simpl in *. tauto.
Qed.

(** Выбранная формула конечного списка программных замыканий сохраняет
    свой сертификат при справедливом переборе всего списка. Индукция по
    списку выбирает голову либо рекурсивно хвост; корректность обеспечивает
    готовность соседней ветви в каждом случае. *)
Lemma certificate_select_member :
  forall remaining ctx level p target s c out,
  In c remaining -> RS.select_wf ctx remaining level target s ->
  Cert.finite_certificate
    (RS.RBackchain ctx (RF.closure_env c) level
      (RF.closure_clause c) p target s) out ->
  Cert.finite_certificate (RS.RSelect ctx remaining level p target s) out.
Proof.
  induction remaining as [|[B clause env] tail IH];
    intros ctx level p target s c out Member W Back.
  - contradiction.
  - destruct (Inv.select_cons_wf ctx B clause env tail level target s W)
      as [WB WT].
    eapply Cert.Cert_select_step; [apply RS.Step_select_cons|].
    destruct Member as [Equal|Member].
    + subst c. simpl in Back.
      eapply Cert.Cert_sum_left; [|exact Back].
      eapply Inv.structural_future_ready with (bound := next_id s).
      simpl. split; [exact WT|lia].
    + eapply Cert.Cert_sum_right.
      * eapply Inv.structural_future_ready with (bound := next_id s).
        simpl. split; [exact WB|lia].
      * eapply IH; eauto.
Qed.

(** Атом использует выбранное замыкание из текущего контекста, не
    предполагая успеха других программных формул. *)
Lemma certificate_atom_member : forall B ctx (env : environment B) level p t s c out,
  RS.leaf_wf ctx env level (RF.GAtom p t) s ->
  In c ctx ->
  Cert.finite_certificate
    (RS.RBackchain ctx (RF.closure_env c) level (RF.closure_clause c)
      p (instantiate env t) s) out ->
  Cert.finite_certificate (RS.RLeaf ctx env level (RF.GAtom p t) s) out.
Proof.
  intros B ctx env level p t s c out W Member Back.
  eapply Cert.Cert_leaf_step.
  - eapply RS.Step_atom. reflexivity.
  - eapply certificate_select_member; [exact Member| |exact Back].
    eapply Inv.atom_select_wf; [exact W|reflexivity].
Qed.
