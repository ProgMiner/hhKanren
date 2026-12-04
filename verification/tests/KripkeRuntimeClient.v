Require Import Terms Kripke.

(** Вычислитель и его общие свойства доступны без импорта семантики формул. *)
Section RuntimeClient.
  Context (M : kripke_model) (B : Type) (rho : valuation M B).

  (** Составной терм вычисляется операцией пары модели. *)
  Example runtime_pair (x y : variable) :
      eval_runtime M rho (Con (LVar x) (EVar y)) =
      pair M (logical_value M rho x) (eigen_value M rho y).
  Proof. reflexivity. Qed.

  (** Расширение оценки не влияет на вычисление runtime-терма. *)
  Example runtime_extend (a : individual M) (t : runtime_term) :
      eval_runtime M (extend M a rho) t = eval_runtime M rho t.
  Proof. apply eval_runtime_extend. Qed.

  (** Подстановка выражается через изменённую оценку. *)
  Example runtime_instance (sigma : variable -> runtime_term)
      (t : runtime_term) :
      eval_runtime M rho (subst_logical sigma t) =
      eval_runtime M (substituted_valuation M rho sigma) t.
  Proof. apply eval_runtime_instance. Qed.

  (** Инстанцирование согласованного окружения сохраняет значение терма без
      обращения к синтаксису и семантике формул. *)
  Example runtime_instantiation (env : environment B) (t : term B) :
      environment_agrees M rho env ->
      eval M rho t = eval_runtime M rho (apply_bound_env env t).
  Proof. apply instantiate_semantics. Qed.

  (** Добавление терма и его значения сохраняет согласованность окружения. *)
  Example runtime_environment_extend (env : environment B) (t : runtime_term) :
      environment_agrees M rho env ->
      environment_agrees M (extend M (eval_runtime M rho t) rho)
        (fun n => match n with None => t | Some k => env k end).
  Proof. apply environment_agrees_cons. Qed.
End RuntimeClient.

Print Assumptions eval_runtime_instance.
Print Assumptions eval_runtime_extend.
Print Assumptions eval_runtime_in_domain.
Print Assumptions instantiate_semantics.
Print Assumptions environment_agrees_cons.
