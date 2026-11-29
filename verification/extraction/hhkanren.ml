module Kernel = Hhkernel

type sexp = Atom of string | List of sexp list

exception Input_error of string

let bad reason = raise (Input_error reason)

let parse line =
  let len = String.length line in
  let space = function ' ' | '\t' | '\r' -> true | _ -> false in
  let stop c = space c || c = '(' || c = ')' in
  let rec skip i =
    if i < len && space line.[i] then skip (i + 1) else i
  in
  let rec atom i =
    if i < len && not (stop line.[i]) then atom (i + 1) else i
  in
  let rec value depth i =
    if depth > 1024 then bad "nesting";
    let i = skip i in
    if i = len then bad "unexpected-end";
    match line.[i] with
    | '(' -> items (depth + 1) (i + 1) []
    | ')' -> bad "unexpected-close"
    | _ ->
        let j = atom i in
        Atom (String.sub line i (j - i)), j
  and items depth i acc =
    let i = skip i in
    if i = len then bad "unclosed-list";
    if line.[i] = ')' then List (List.rev acc), i + 1
    else
      let x, j = value depth i in
      items depth j (x :: acc)
  in
  let x, i = value 0 0 in
  if skip i <> len then bad "trailing-input";
  x

let natural ~limit text =
  if text = "" || not (String.for_all (fun c -> '0' <= c && c <= '9') text)
  then bad "not-a-natural";
  let n =
    match int_of_string_opt text with
    | Some n when 0 <= n && n <= limit -> n
    | _ -> bad "natural-out-of-range"
  in
  let rec loop n acc =
    if n = 0 then acc else loop (n - 1) (Kernel.S acc)
  in
  loop n Kernel.O

let number n =
  let rec loop acc = function
    | Kernel.O -> string_of_int acc
    | Kernel.S n ->
        if acc = max_int then bad "output-natural-out-of-range";
        loop (acc + 1) n
  in
  loop 0 n

let rec expression : sexp -> Kernel.hm_expr = function
  | Atom "int" -> Kernel.EInt
  | Atom "bool" -> Kernel.EBool
  | List [Atom "var"; Atom i] -> Kernel.EVar0 (natural ~limit:100_000 i)
  | List [Atom "lam"; e] -> Kernel.ELam (expression e)
  | List [Atom "app"; f; x] -> Kernel.EApp (expression f, expression x)
  | List [Atom "pair"; x; y] -> Kernel.EPair (expression x, expression y)
  | List [Atom "let"; x; y] -> Kernel.ELet (expression x, expression y)
  | _ -> bad "bad-expression"

let rec write buf = function
  | Atom s -> Buffer.add_string buf s
  | List items ->
      Buffer.add_char buf '(';
      List.iteri (fun i x ->
        if i <> 0 then Buffer.add_char buf ' ';
        write buf x) items;
      Buffer.add_char buf ')'

let atom s = Atom s
let tagged tag args = List (atom tag :: args)

let rec write_w_type = function
  | Kernel.TInt -> atom "int"
  | Kernel.TBool -> atom "bool"
  | Kernel.TVar n -> tagged "var" [atom (number n)]
  | Kernel.TArrow (x, y) -> tagged "arrow" [write_w_type x; write_w_type y]
  | Kernel.TPair (x, y) -> tagged "pair" [write_w_type x; write_w_type y]

let variable tag (i, level) = tagged tag [atom (number i); atom (number level)]

let rec raw_term (t : Kernel.runtime_term) =
  match t with
  | Kernel.LVar v -> variable "logic" v
  | Kernel.EVar v -> variable "eigen" v
  | Kernel.Cst c -> tagged "cst" [atom (number c)]
  | Kernel.Con (x, y) -> tagged "con" [raw_term x; raw_term y]
  | Kernel.BVar _ -> .

(* Read the program's FOHH type grammar, not the internal W decoder. *)
let type_tag = function
  | Kernel.Cst c | Kernel.Con (Kernel.Cst c, _) -> c
  | _ -> invalid_arg "unexpected extracted HM type constructor"

let int_tag = type_tag Kernel.tint
let bool_tag = type_tag Kernel.tbool
let arrow_tag = type_tag (Kernel.tarrow Kernel.tint Kernel.tint)
let pair_tag = type_tag (Kernel.tpair Kernel.tint Kernel.tint)

let rec read_hm_type (t : Kernel.runtime_term) =
  match t with
  | Kernel.LVar v -> Some (variable "logic" v)
  | Kernel.EVar v -> Some (variable "eigen" v)
  | Kernel.Cst c when c = int_tag -> Some (atom "int")
  | Kernel.Cst c when c = bool_tag -> Some (atom "bool")
  | Kernel.Con (Kernel.Cst c, Kernel.Con (x, y))
      when c = arrow_tag || c = pair_tag ->
      (match read_hm_type x, read_hm_type y with
       | Some x, Some y ->
           Some (tagged (if c = arrow_tag then "arrow" else "pair") [x; y])
       | _ -> None)
  | Kernel.Cst _ | Kernel.Con _ -> None
  | Kernel.BVar _ -> .

let print_hm_type t =
  match read_hm_type t with
  | Some x -> x
  | None -> tagged "not-type" [raw_term t]

(* The adapter receives only the closed-query entry point. It does not
   synthesize erased invariants for arbitrary OCaml terms and stores. *)
let dispatch run_hm = function
  | List [Atom "w"; e] ->
      (match Kernel.hm_w_infer [] (expression e) with
       | None -> atom "none"
       | Some t -> tagged "ok" [write_w_type t])
  | List [Atom "hm"; Atom fuel; e] ->
      (match run_hm with
       | None -> bad "rule-unavailable"
       | Some run ->
           let status, answers =
             run (natural ~limit:100_000 fuel) (expression e)
           in
           tagged status (List.map print_hm_type answers))
  | _ -> bad "bad-command"

let serve run_hm =
  let render line =
    let reply =
      try dispatch run_hm (parse line)
      with Input_error reason -> tagged "error" [atom reason]
    in
    let buf = Buffer.create 128 in
    write buf reply;
    print_endline (Buffer.contents buf)
  in
  let rec loop () =
    match input_line stdin with
    | line -> render line; loop ()
    | exception End_of_file -> ()
  in
  loop ()
