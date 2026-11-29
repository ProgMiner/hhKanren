From Stdlib Require Import List Lia.
Import ListNotations.
Require Import Terms Substitution.SubstitutionNormal.

(** * Синтаксическая проекция хранилища

    Чтобы предъявить ответ на конечном списке наблюдаемых переменных,
    берём их нормальные формы в одном хранилище. Наблюдение не включает
    все записи хранилища, но сохраняет общие остаточные имена между
    компонентами. Их совместная интерпретация понадобится при переходе
    к моделям Крипке. *)

(** Проекция — список той же длины и в том же порядке, что список
    наблюдаемых имён; на каждой позиции требуется нормальная форма
    соответствующей переменной. Остаточные имена не переименовываются. *)
Definition projected_answer (s : StoreImpl.t) (observed : list variable)
    (terms : list runtime_term) : Prop :=
  Forall2 (fun x t => normal s (LVar x) t) observed terms.

(** Вычислимая проекция использует один нормализатор для всех компонент. *)
Definition project (s : StoreImpl.t) (N : store_normalizes s)
    (observed : list variable) : list runtime_term :=
  map (fun x => NormalFormImplementation.normal_form s N (LVar x)) observed.

(** При нормализуемости хранилища реляционная проекция единственна и равна
    вычисленной. Индукция по списку использует единственность нормальной формы
    для каждого наблюдаемого имени и корректность нормализатора. *)
Lemma projected_answer_project : forall s N observed terms,
    projected_answer s observed terms <-> terms = project s N observed.
Proof.
  intros s N observed terms; split.
  - intro P; induction P; simpl; [reflexivity|].
    unfold project in *; simpl in *; f_equal; auto.
    eapply normal_deterministic; [eassumption|].
    apply NormalFormImplementation.normal_form_correct.
  - intro E; subst terms; unfold project.
    induction observed; simpl; constructor; auto.
    apply NormalFormImplementation.normal_form_correct.
Qed.

(** Нормализуемое хранилище допускает проекцию на любой конечный список. *)
Lemma projected_answer_exists : forall s,
    store_normalizes s -> forall observed, exists terms,
      projected_answer s observed terms.
Proof.
  intros s N observed; induction observed as [|x xs [ts IH]].
  - exists []; constructor.
  - exists (normal_substitution s N x :: ts); constructor; auto.
    apply normal_substitution_correct.
Qed.

(** При [scoped_store] каждая компонента проекции допустима на уровне своей
    переменной: применяем сохранение уровней нормализацией к каждой паре списка. *)
Lemma projected_answer_scoped : forall s observed terms,
    scoped_store s -> projected_answer s observed terms ->
    Forall2 (fun x t => scoped_term (snd x) t) observed terms.
Proof.
  intros s observed terms S P; induction P; constructor; auto.
  eapply normal_preserves_scope; [eassumption|exact S|simpl; lia].
Qed.

(** Список содержит ключи и логические переменные, встречающиеся в видимых
    значениях хранилища; переменные могут повторяться. *)
Definition store_logical_support (s : StoreImpl.t) : list variable :=
  StoreImpl.keys s ++
  flat_map (fun x => match StoreImpl.lookup x s with
                     | Some t => term_logical_support t
                     | None => []
                     end) (StoreImpl.keys s).
