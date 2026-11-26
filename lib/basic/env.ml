open StdLabels
open Syntax

type t =
  { vars : term Var.Map.t (* a variable is bound to a term of the calculus *)
  ; covars : coterm Covar.Map.t (* a covariable is bound to a coterm of the calculus *)
  }

let empty = { vars = Var.Map.empty; covars = Covar.Map.empty }

(* Fresh names. A binder keeps its own name when the environment has no
   binding for it. Otherwise the name gets the first subscript, [x₁], [x₂], …,
   that is neither bound nor [avoid]ed: the caller avoids the names in the body
   it substitutes into, so the new name can't be captured there. A name that
   already ends in a subscript is renumbered rather than extended, so a
   renamed [x₁] becomes [x₂]. *)

let subscript n =
  String.to_seq (string_of_int n)
  |> Seq.map (fun c -> Printf.sprintf "\xE2\x82%c" (Char.chr (0x80 + Char.code c - 48)))
  |> List.of_seq
  |> String.concat ~sep:""
;;

(* [name] without the subscript digits (U+2080 to U+2089) it ends in. *)
let rec base name =
  let n = String.length name in
  if n >= 3
     && Char.equal name.[n - 3] '\xE2'
     && Char.equal name.[n - 2] '\x82'
     && name.[n - 1] >= '\x80'
     && name.[n - 1] <= '\x89'
  then base (String.sub name ~pos:0 ~len:(n - 3))
  else name
;;

let fresh ~bound ~avoid name =
  if not (bound name)
  then name
  else (
    let base = base name in
    let rec go i =
      let candidate = base ^ subscript i in
      if bound candidate || avoid candidate then go (i + 1) else candidate
    in
    go 1)
;;

let fresh_var t ~avoid v =
  Var.of_string
    (fresh
       ~bound:(fun s -> Var.Map.mem (Var.of_string s) t.vars)
       ~avoid:(fun s -> avoid (Var.of_string s))
       (Var.to_string v))
;;

let fresh_covar t ~avoid k =
  Covar.of_string
    (fresh
       ~bound:(fun s -> Covar.Map.mem (Covar.of_string s) t.covars)
       ~avoid:(fun s -> avoid (Covar.of_string s))
       (Covar.to_string k))
;;

let lookup_term t term =
  match term with
  | Var var -> Option.value (Var.Map.find_opt var t.vars) ~default:term
  | _ -> term
;;

let lookup_coterm t coterm =
  match coterm with
  | Covar covar -> Option.value (Covar.Map.find_opt covar t.covars) ~default:coterm
  | _ -> coterm
;;

let bind_var t var term =
  let term = lookup_term t term in
  let vars = Var.Map.add var term t.vars in
  { t with vars }
;;

let bind_covar t covar coterm =
  let coterm = lookup_coterm t coterm in
  let covars = Covar.Map.add covar coterm t.covars in
  { t with covars }
;;

(* Pretty printing. [{ xᵖ ↦ t; aᶜ ↦ k }] when it fits, otherwise one binding
   per line with a leading [{] or [;] and the closing [}] beneath them, as for
   [case]. Variables come before covariables, each in name order.

   Given [~since], a binding that [since] lacks, or holds a different value
   for, is annotated [`Added]. Given [~var_focus:(x, part)], the binding of [x]
   has its name and that part of its value annotated [`Focus], as for
   [Syntax.term_to_doc]; [~covar_focus] is the same for a covariable. *)

let to_doc ?since ?var_focus ?covar_focus t =
  let open Doc in
  (* Binding a name leaves every other entry of the map physically unchanged,
     so physical inequality finds the bindings a step made. *)
  let added find key value =
    match since with
    | None -> false
    | Some prev ->
      (match find key prev with
       | Some prev_value -> prev_value != value
       | None -> true)
  in
  let part_for equal key focus =
    match focus with
    | Some (k, part) when equal k key -> Some part
    | _ -> None
  in
  let binding is_added part name value =
    let name = if Option.is_some part then focus name else name in
    let doc = name ^^ text " ↦ " ^^ align value in
    if is_added then annotate `Added doc else doc
  in
  let bindings =
    List.map (Var.Map.bindings t.vars) ~f:(fun (v, tm) ->
      let part = part_for Var.equal v var_focus in
      binding
        (added (fun v prev -> Var.Map.find_opt v prev.vars) v tm)
        part
        (Var.to_doc v)
        (term_to_doc ?part tm))
    @ List.map (Covar.Map.bindings t.covars) ~f:(fun (k, ct) ->
      let part = part_for Covar.equal k covar_focus in
      binding
        (added (fun k prev -> Covar.Map.find_opt k prev.covars) k ct)
        part
        (Covar.to_doc k)
        (coterm_to_doc ?part ct))
  in
  match bindings with
  | [] -> text "{}"
  | b :: bs ->
    let rest = List.map bs ~f:(fun b -> softline ^^ text "; " ^^ align b) in
    group (align (text "{ " ^^ align b ^^ concat rest ^^ line ^^ text "}"))
;;

let to_string ?width t = render ?width (to_doc t)
let pp ppf t = Syntax.pp (fun t -> to_doc t) ppf t
