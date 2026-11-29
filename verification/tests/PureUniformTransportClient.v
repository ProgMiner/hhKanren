From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Pure.PureFormulas Pure.Uniform.PureUniformObservations
  Pure.Uniform.PureUniformTransport.

(** Клиент слоя равномерных выводов не импортирует поиск. *)
Example bounded_true_client :
    bounded_uniform 0 0 0 [] Empty_set closed_environment GTrue.
Proof. constructor. Qed.

(** Ограниченный вывод можно забыть, не меняя секвент. *)
Example bounded_forget_client : forall h n l d B (e : environment B) g,
    bounded_uniform h n l d B e g -> uniform n l d B e g.
Proof. exact (proj1 bounded_uniform_forget). Qed.

Print Assumptions bounded_uniform_forget.
Print Assumptions uniform_has_bounded_height.
Print Assumptions bounded_uniform_shift_mutual.
Print Assumptions bounded_uniform_bound_mutual.
