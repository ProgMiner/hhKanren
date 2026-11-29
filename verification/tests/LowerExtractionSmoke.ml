open Extracted

let empty_state = { store = StoreImpl.empty; next_id = 5 }
let alias_store =
  StoreImpl.set (1, 0) (LVar (2, 0))
    (StoreImpl.set (2, 0) (Con (Cst 4, Con (Cst 5, Cst 6)))
      StoreImpl.empty)
let alias_state = { store = alias_store; next_id = 5 }
let run s t = LowerSearch.search_lower (0, 0) t s
let normal_size s t = term_size (NormalFormImplementation.normal_form s.store t)
let () =
  assert (normal_size empty_state (Cst 4) = 1);
  assert (run empty_state (Cst 4) = Some (Cst 4, empty_state));
  assert (normal_size empty_state (LVar (0, 0)) = 1);
  assert (run empty_state (LVar (0, 0)) = None);
  assert (normal_size alias_state (LVar (1, 0)) = 5);
  assert (run alias_state (LVar (1, 0)) =
    Some (Con (Cst 4, Con (Cst 5, Cst 6)), alias_state));
  let nested = Con (LVar (3, 1), Con (LVar (1, 0), Cst 7)) in
  assert (normal_size alias_state nested = 9);
  (match run alias_state nested with
   | Some (Con (LVar (5, 0), Con (Con (Cst 4, Con (Cst 5, Cst 6)),
       Cst 7)), s) ->
       assert (s.next_id = 6);
       assert (StoreImpl.lookup (3, 1) s.store = Some (LVar (5, 0)))
   | _ -> failwith "nested pair");
  print_endline "extraction smoke: ok"
