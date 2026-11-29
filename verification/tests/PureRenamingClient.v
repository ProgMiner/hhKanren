(** Переименование и перенос вывода доступны без модели Эрбрана. *)
Require Import Pure.Uniform.PureUniformRenaming.

Check rename_shift_variable.
Check rename_full_term.
Check uniform_shift_mutual.
Fail Check herbrand_model.
(** Импорт слоя равномерного вывода не загружает правила поиска. *)
Fail Check Pure.Search.PureSearchInvariants.step.
Print Assumptions uniform_shift_mutual.
Print Assumptions instantiate_wf.
