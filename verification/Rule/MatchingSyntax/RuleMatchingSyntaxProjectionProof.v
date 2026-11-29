From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Rule.RuleFormulas Rule.MatchingSyntax.RuleMatchingSyntax Rule.MatchingSyntax.RuleMatchingSyntaxProjections.

Module RF := RuleFormulas.
Module S := RuleMatchingSyntax.

(** * Согласованность сборки и проекций

    Согласованность проекций из [RuleMatchingSyntaxProjections] доказывается
    совместной индукцией по исходной цели и программной формуле. Если сборка
    завершилась успешно, левая и правая проекции возвращают соответственно
    первый и второй аргументы. В случае [rule] равенство длин телескопов
    позволяет устранить приведения типов и применить гипотезы индукции. *)
Theorem build_projects_conj_independent :
  ((forall B (g : RF.goal B), forall h pg,
      S.build_gpair g h = Some pg ->
      left_goal pg = g /\ right_goal pg = h) /\
   (forall B (d : RF.clause B), forall e pg,
      S.build_cpair d e = Some pg ->
      left_clause pg = d /\ right_clause pg = e)).
Proof.
  apply RF.formula_mutual_ind.
  all: intros.
  (* Атом цели: разбираем структуру второй формулы, сравнение предикатов
     через [Nat.eq_dec] и инъективность [Some]. *)
  destruct h; cbn [S.build_gpair left_goal right_goal] in *.
  destruct (Nat.eq_dec n n0) as [E|NE]; cbn in H;
    try discriminate H; subst n0; injection H as <-; auto.
  all: try (exfalso; discriminate).
  (* Равенство термов: успех возможен только для того же конструктора. *)
  destruct h; cbn [S.build_gpair left_goal right_goal] in *.
  all: try discriminate.
  all: try (injection H as <-; auto).
  (* Истина: успех возможен только для [GTrue]. *)
  destruct h; cbn [S.build_gpair left_goal right_goal] in *.
  all: try discriminate.
  all: try (injection H as <-; auto).
  (* Ложь: успех возможен только для [GFalse]. *)
  destruct h; cbn [S.build_gpair left_goal right_goal] in *.
  all: try discriminate.
  all: try (injection H as <-; auto).
  (* Конъюнкция: разбираем оба успешных вложенных построения и
     применяем гипотезы индукции к каждой компоненте. *)
  destruct h; cbn [S.build_gpair left_goal right_goal] in *.
  all: try discriminate.
  all: try (injection H1 as <-; auto).
  destruct (S.build_gpair g h1) as [pa|] eqn:A; cbn in H1; [|discriminate].
  destruct (S.build_gpair g0 h2) as [pb|] eqn:Bb; cbn in H1; [|discriminate].
  injection H1 as <-.
  pose proof (H h1 pa A) as HA.
  pose proof (H0 h2 pb Bb) as HB.
  cbn [left_goal right_goal].
  rewrite (proj1 HA), (proj2 HA), (proj1 HB), (proj2 HB).
  auto.
  (* Дизъюнкция: тот же разбор двух вложенных пар. *)
  destruct h; cbn [S.build_gpair left_goal right_goal] in *.
  all: try discriminate.
  all: try (injection H1 as <-; auto).
  destruct (S.build_gpair g h1) as [pa|] eqn:A; cbn in H1; [|discriminate].
  destruct (S.build_gpair g0 h2) as [pb|] eqn:Bb; cbn in H1; [|discriminate].
  injection H1 as <-.
  pose proof (H h1 pa A) as HA.
  pose proof (H0 h2 pb Bb) as HB.
  cbn [left_goal right_goal].
  rewrite (proj1 HA), (proj2 HA), (proj1 HB), (proj2 HB).
  auto.
  (* Экзистенциальный квантор: под ним тип имён меняется на [option B]. *)
  destruct h; cbn [S.build_gpair left_goal right_goal] in *.
  all: try discriminate.
  all: try (injection H0 as <-; auto).
  destruct (S.build_gpair g h) as [p|] eqn:A; cbn in H0; [|discriminate].
  injection H0 as <-.
  pose proof (H h p A) as HA.
  cbn [left_goal right_goal].
  rewrite (proj1 HA), (proj2 HA).
  auto.
  (* Всеобщий квантор: тот же переход под [option B]. *)
  destruct h; cbn [S.build_gpair left_goal right_goal] in *.
  all: try discriminate.
  all: try (injection H0 as <-; auto).
  destruct (S.build_gpair g h) as [p|] eqn:A; cbn in H0; [|discriminate].
  injection H0 as <-.
  pose proof (H h p A) as HA.
  cbn [left_goal right_goal].
  rewrite (proj1 HA), (proj2 HA).
  auto.
  (* Импликация: объединяем гипотезы для формулы и программы. *)
  destruct h; cbn [S.build_gpair left_goal right_goal] in *.
  all: try discriminate.
  all: try (injection H1 as <-; auto).
  destruct (S.build_cpair c c0) as [pd|] eqn:A; cbn in H1; [|discriminate].
  destruct (S.build_gpair g h) as [pa|] eqn:Bb; cbn in H1; [|discriminate].
  injection H1 as <-.
  pose proof (H c0 pd A) as HA.
  pose proof (H0 h pa Bb) as HB.
  cbn [left_clause right_clause left_goal right_goal].
  rewrite (proj1 HA), (proj2 HA), (proj1 HB), (proj2 HB).
  auto.
  (* [GRule]: зависимый случай. После разбора [Nat.eq_dec]
     заменяем [n0] на [n], после чего [cast_goal]/[cast_clause]
     вычисляются тождественно и все четыре вложенных построения
     покрываются гипотезами индукции. *)
  destruct h; cbn [S.build_gpair left_goal right_goal] in *.
  all: try discriminate.
  all: try (injection H3 as <-; auto).
  destruct (Nat.eq_dec n n0) as [E|NE]; cbn in H3; [|discriminate].
  destruct (S.build_gpair query h1) as [pq|] eqn:A; cbn in H3; [|discriminate].
  destruct (S.build_gpair g (S.cast_goal E h2)) as [pa|] eqn:Bb;
    cbn in H3; [|discriminate].
  destruct (S.build_cpair c (S.cast_clause E c0)) as [pd|] eqn:C;
    cbn in H3; [|discriminate].
  destruct (S.build_gpair g0 h3) as [pk|] eqn:D; cbn in H3; [|discriminate].
  injection H3 as <-.
  subst n0.
  cbn [S.cast_goal S.cast_clause] in *.
  pose proof (H h1 pq A) as HA.
  pose proof (H0 h2 pa Bb) as HB.
  pose proof (H1 c0 pd C) as HC.
  pose proof (H2 h3 pk D) as HD.
  cbn [left_goal right_goal].
  rewrite (proj1 HA), (proj2 HA), (proj1 HB), (proj2 HB),
          (proj1 HC), (proj2 HC), (proj1 HD), (proj2 HD).
  auto.
  (* Атом программы: сравнение предикатов через [Nat.eq_dec]. *)
  destruct e; cbn [S.build_cpair left_clause right_clause] in *.
  destruct (Nat.eq_dec n n0) as [E|NE]; cbn in H;
    try discriminate H; subst n0; injection H as <-; auto.
  all: try discriminate.
  (* Программная импликация: зависимый разбор равенства предикатов и
     гипотеза индукции для тела. *)
  destruct e; cbn [S.build_cpair left_clause right_clause] in *.
  all: try discriminate.
  destruct (Nat.eq_dec n n0) as [E|NE]; cbn in H0; try discriminate.
  destruct (S.build_gpair g g0) as [pg1|] eqn:A; cbn in H0; [|discriminate].
  injection H0 as <-.
  pose proof (H g0 pg1 A) as HA.
  cbn [left_clause right_clause].
  rewrite (proj2 HA).
  subst n0.
  destruct (Nat.eq_dec n n); cbn; auto.
  all: try (exfalso; apply e; reflexivity).
  all: try (rewrite (proj1 HA); auto).
  (* Универсальная программная формула: переход под [option B]. *)
  destruct e; cbn [S.build_cpair left_clause right_clause] in *.
  all: try discriminate.
  destruct (S.build_cpair c e) as [p|] eqn:A; cbn in H0; [|discriminate].
  injection H0 as <-.
  pose proof (H e p A) as HA.
  cbn [left_clause right_clause].
  rewrite (proj1 HA), (proj2 HA).
  auto.
  (* Конъюнкция программ: разбор двух успешных компонент. *)
  destruct e; cbn [S.build_cpair left_clause right_clause] in *.
  all: try discriminate.
  destruct (S.build_cpair c e1) as [p1|] eqn:A; cbn in H1; [|discriminate].
  destruct (S.build_cpair c0 e2) as [p2|] eqn:Bb; cbn in H1; [|discriminate].
  injection H1 as <-.
  pose proof (H e1 p1 A) as HA.
  pose proof (H0 e2 p2 Bb) as HB.
  cbn [left_clause right_clause].
  rewrite (proj1 HA), (proj2 HA), (proj1 HB), (proj2 HB).
  auto.
Qed.
