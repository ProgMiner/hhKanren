From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Export Pure.Uniform.PureUniformCut.

Require Import Pure.Uniform.PureUniformLemmaReuse tests.PureUniformStructuralExamples.

(** ** Сравнение со старой схемой на конкретном примере

    Старая схема [atom_redundant] ложна уже для факта, который *уже*
    присутствует в программе: она требует избыточности и при пустом
    суффиксе. Новая предпосылка в этом же случае выполняется, и разрез
    работает ([uniform_context_cut_member]). Это конкретная иллюстрация
    того, что локализация по суффиксу [d0] — не косметика. *)

Lemma unit_fact_not_atom_redundant : ~ atom_redundant unit_fact.
Proof.
  intros H.
  apply unit_fact_absent.
  exact (H 0 0 [] [] Empty_set closed_environment 0 (Cst 0)
           unit_fact_uniform).
Qed.

(** А новая предпосылка для того же факта выполнена, если он есть в [d0]. *)
Lemma unit_fact_realizable :
    clause_realizable_below unit_fact [unit_fact].
Proof.
  apply realizable_below_of_member. left; reflexivity.
Qed.

(** И разрез работает: дубликат в голове контекста устраним. *)
Corollary unit_fact_cut :
  forall n l B (e : environment B) g,
    uniform n l (unit_fact :: [unit_fact]) B e g ->
    uniform n l [unit_fact] B e g.
Proof.
  intros n l B e g U.
  exact (uniform_context_cut_head unit_fact [unit_fact]
           unit_fact_realizable n l B e g U).
Qed.

(** ** Отрицательный результат: голова, которой нет в программе

    Содержательная доказуемость тела программной формулы не даёт разреза. В первом
    порядке атомарный вывод требует замыкания контекста с подходящей
    головой; формула с новой головой порождает атомы, которых в базовом
    контексте нет. Поэтому предпосылка [clause_realizable_below] для такой
    формулы ложна, и разрез неприменим — это точная граница метода.

    Ниже: правило с тривиально доказуемым телом [GTrue] и новой головой с
    предикатом [0] и аргументом [Cst 0]; его обратная цепочка существует
    даже в пустом контексте, но голова в нём не выводима. *)

(** Замыкание правила с истинным телом и атомарной головой [0 (Cst 0)]. *)
Definition fresh_rule : closure :=
  {| closure_binders := Empty_set;
     closure_clause := DImplies GTrue 0 (Cst 0);
     closure_env := closed_environment |}.

(** Тело тривиально доказуемо в любом контексте. *)
Lemma fresh_rule_body : forall n l (d : context),
    uniform n l d Empty_set closed_environment GTrue.
Proof. intros; apply U_true. Qed.

(** Обратная цепочка программной формулы существует в любом контексте: раскрытая голова
    совпадает с целью, а тело выводится правилом [U_true]. *)
Lemma fresh_rule_backchain : forall n l (d : context),
    uniform_back n l d Empty_set closed_environment
      (DImplies GTrue 0 (Cst 0)) 0 (instantiate closed_environment (Cst 0)).
Proof.
  intros n l d. eapply UB_rule.
  - reflexivity.
  - apply U_true.
Qed.

(** В контексте с этой программной формулой голова выводима. *)
Lemma fresh_head_uniform :
    uniform 1 0 [fresh_rule] Empty_set closed_environment (GAtom 0 (Cst 0)).
Proof.
  eapply U_atom.
  - left; reflexivity.
  - apply fresh_rule_backchain.
Qed.

(** В пустом контексте — нет. *)
Lemma fresh_head_absent : forall n l,
    ~ uniform n l [] Empty_set closed_environment (GAtom 0 (Cst 0)).
Proof.
  intros n l U. exact (uniform_atom_empty_context n l Empty_set
                         closed_environment 0 (Cst 0) U).
Qed.

(** Предпосылка разреза для этой программной формулы ложна: обратная цепочка в пустом
    контексте есть, а вывода головы в пустом контексте нет. *)
Lemma fresh_rule_not_realizable :
    ~ clause_realizable_below fresh_rule [].
Proof.
  intros Real.
  exact (fresh_head_absent 1 0
           (Real 1 0 [] Empty_set closed_environment 0 (Cst 0)
              (fresh_rule_backchain 1 0 []))).
Qed.

(** Покрывающая форма ложна по эквивалентности. *)
Corollary fresh_rule_not_covered :
    ~ clause_covered_below fresh_rule [].
Proof.
  intros Cov. apply fresh_rule_not_realizable.
  apply realizable_of_covered; exact Cov.
Qed.

(** Старая схема [atom_redundant] для этой программной формулы тоже ложна — именно
    потому, что требует избыточности и при пустом суффиксе. *)
Lemma fresh_rule_not_atom_redundant : ~ atom_redundant fresh_rule.
Proof.
  intros H.
  apply (fresh_head_absent 1 0).
  exact (H 1 0 [] [] Empty_set closed_environment 0 (Cst 0)
           fresh_head_uniform).
Qed.

(** Итоговая формулировка блокера: тело доказуемо, атом с формулой выводим,
    без формулы — нет. Значит, никакая предпосылка, говорящая только о
    доказуемости тела (или о выводимости атомов «при наличии [c]»), разрез
    не обосновывает. *)
Theorem fresh_rule_cut_fails :
  (forall n l (d : context), uniform n l d Empty_set closed_environment GTrue) /\
  uniform 1 0 [fresh_rule] Empty_set closed_environment (GAtom 0 (Cst 0)) /\
  ~ uniform 1 0 [] Empty_set closed_environment (GAtom 0 (Cst 0)).
Proof.
  split; [exact fresh_rule_body|split].
  - exact fresh_head_uniform.
  - apply fresh_head_absent.
Qed.


(** Всеобщая реализуемость даже при непустом контексте ложна: закон с
    предикатом [1] не выводит голову производной формулы с предикатом [0].
    Следовательно, для настоящего rule-шага необходима связь конкретной
    производной формулы с законом, а не произвольный выбор двух замыканий. *)
Theorem arbitrary_derived_realizable_false :
  ~ (forall (law derived : closure) (C : context),
       clause_realizable_below derived (law :: C)).
Proof.
  assert (Pred : forall n l d B (e : environment B) (g : clause B) p t,
      uniform_back n l d B e g p t ->
      match g with
      | DImplies _ q _ => p = q
      | _ => True
      end).
  { intros n l d B e g p t U. destruct U; simpl; auto. }
  intros H.
  set (law := {| closure_binders := Empty_set;
                 closure_clause := DImplies GTrue 1 (Cst 0);
                 closure_env := closed_environment |}).
  pose proof (H law fresh_rule []) as Real.
  pose proof (Real 1 0 [] Empty_set closed_environment 0 (Cst 0)
    (fresh_rule_backchain 1 0 [law])) as U.
  apply uniform_atom_inv in U.
  destruct U as [c [I Bk]].
  simpl in I. destruct I as [E|[]]. subst c.
  unfold law in Bk. cbn in Bk.
  pose proof (Pred 1 0 [law] Empty_set closed_environment
    (DImplies GTrue 1 (Cst 0)) 0
    (instantiate closed_environment (Cst 0)) Bk) as Contra.
  discriminate Contra.
Qed.

