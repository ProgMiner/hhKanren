open Hhkernel

let run_hm fuel expr =
  let result = hm_program_run fuel expr in
  let status =
    match result.prefix_end with
    | Stopped -> "stopped"
    | FuelExhausted -> "budget"
  in
  let answers =
    List.filter_map
      (function ObservedAnswer t -> Some t | _ -> None)
      result.prefix_events
  in
  status, answers

let () = Hhkanren.serve (Some run_hm)
