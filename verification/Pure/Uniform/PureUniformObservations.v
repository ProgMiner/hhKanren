From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Pure.PureFormulas.
Require Export Pure.Uniform.PureUniform.

(** * Наблюдения над формой равномерного вывода

    Правила предыдущей главы определяют возможный последний шаг по форме
    цели. Зафиксируем это обращение правил в удобном зависимом виде: для
    указанной связки получаем её посылки, для остальных целей — [True].
    Эти наблюдения используются при разборе уже построенного вывода.

    Из равномерного вывода дизъюнкции извлекается одна из её ветвей без
    дополнительного предположения о равенстве типов связанных имён. *)
Lemma uniform_or_observation : forall n level d B (env : environment B)
    (g : goal B), uniform n level d B env g ->
    match g in goal C return environment C -> Prop with
    | GOr a b => fun e => uniform n level d _ e a \/ uniform n level d _ e b
    | _ => fun _ => True
    end env.
Proof. intros n level d B env g H; destruct H; simpl; auto. Qed.

(** Вывод гипотетической цели содержит вывод тела с добавленным замыканием. *)
Lemma uniform_implies_observation : forall n level d B (env : environment B)
    (g : goal B), uniform n level d B env g ->
    match g in goal C return environment C -> Prop with
    | GImplies c a => fun e => uniform n level
        ({| closure_binders := _; closure_clause := c; closure_env := e |} :: d)
        _ e a
    | _ => fun _ => True
    end env.
Proof. intros n level d B env g H; destruct H; simpl; auto. Qed.

(** Всеобщее правило раскрывает тело с eigen-переменной текущей границы. *)
Lemma uniform_forall_observation : forall n level d B (env : environment B)
    (g : goal B), uniform n level d B env g ->
    match g in goal C return environment C -> Prop with
    | GForall a => fun e => uniform (S n) (S level) d _
        (extend_environment (EVar (n, S level)) e) a
    | _ => fun _ => True
    end env.
Proof. intros n level d B env g H; destruct H; simpl; auto. Qed.

(** Из равномерного вывода конъюнкции извлекаются выводы обеих её частей. *)
Lemma uniform_and_observation : forall n level d B (env : environment B)
    (g : goal B), uniform n level d B env g ->
    match g in goal C return environment C -> Prop with
    | GAnd a b => fun e => uniform n level d _ e a /\ uniform n level d _ e b
    | _ => fun _ => True
    end env.
Proof. intros n level d B env g H; destruct H; simpl; auto. Qed.

(** Экзистенциальный вывод содержит допустимый свидетель и вывод тела в
    окружении, расширенном этим свидетелем. *)
Lemma uniform_exists_observation : forall n level d B (env : environment B)
    (g : goal B), uniform n level d B env g ->
    match g in goal C return environment C -> Prop with
    | GExists a => fun e => exists t, proof_term n level t /\
        uniform n level d _ (extend_environment t e) a
    | _ => fun _ => True
    end env.
Proof. intros n level d B env g H; destruct H; simpl; eauto. Qed.

(** Правило равенства извлекается зависимым разбором цели без аксиомы
    единственности доказательств равенства типов. *)
Lemma uniform_equality_observation : forall n level d B (env : environment B)
    (g : goal B), uniform n level d B env g ->
    match g in goal C return environment C -> Prop with
    | GEq a b => fun e => apply_bound_env e a = apply_bound_env e b
    | _ => fun _ => True
    end env.
Proof. intros n level d B env g H; destruct H; simpl; auto. Qed.

(** Ложь не имеет равномерного вывода ни в каком контексте. *)
Lemma uniform_not_false : forall n level d B (env : environment B)
    (g : goal B), uniform n level d B env g ->
    match g with GFalse => False | _ => True end.
Proof. intros n level d B env g H; destruct H; simpl; auto. Qed.
