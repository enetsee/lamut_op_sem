module Doc = Handsome.Utf8

module Var : sig
  type t

  val equal : t -> t -> bool
  val compare : t -> t -> int
  val to_string : t -> string
  val of_string : string -> t
  val to_doc : t -> 'a Doc.t
  val pp : Format.formatter -> t -> unit

  module Map : Map.S with type key := t
end = struct
  type t = string

  let to_string t = t
  let of_string t = t
  let equal x y = String.equal x y
  let compare x y = String.compare x y
  let to_doc t = Doc.text (t ^ "ᵖ")
  let pp ppf t = Format.pp_print_string ppf (t ^ "ᵖ")

  module Map = Map.Make (String)
end

module Covar : sig
  type t

  val equal : t -> t -> bool
  val compare : t -> t -> int
  val to_string : t -> string
  val of_string : string -> t
  val to_doc : t -> 'a Doc.t
  val pp : Format.formatter -> t -> unit

  module Map : Map.S with type key := t
end = struct
  type t = string

  let to_string t = t
  let of_string t = t
  let equal x y = String.equal x y
  let compare x y = String.compare x y
  let to_doc t = Doc.text (t ^ "ᶜ")
  let pp ppf t = Format.pp_print_string ppf (t ^ "ᶜ")

  module Map = Map.Make (String)
end

type term =
  | Var of Var.t
  | Ctor of
      { ctor_name : string
      ; ctor_args : term list
      ; ctor_coargs : coterm list
      }
  | Cocase of cocase_clause list
  | Mu of
      { mu_covar : Covar.t
      ; mu_body : stmt
      }

and coterm =
  | Covar of Covar.t
  | Exit
  | Case of case_clause list
  | Dtor of
      { dtor_name : string
      ; dtor_args : term list
      ; dtor_coargs : coterm list
      }
  | Mu_tilde of
      { mt_var : Var.t
      ; mt_body : stmt
      }

and stmt =
  | Cut of
      { polarity : Polarity.t
      ; term : term
      ; coterm : coterm
      }

and cocase_clause =
  { cocase_name : string
  ; cocase_params : Var.t list
  ; cocase_coparams : Covar.t list
  ; cocase_body : stmt
  }

and case_clause =
  { case_name : string
  ; case_params : Var.t list
  ; case_coparams : Covar.t list
  ; case_body : stmt
  }

(* Pretty printing. Each construct's layout is relative to the column it starts
   at.

   - A cut is [⁺⟨t | k⟩] when it fits. When it doesn't, the term follows [⁺⟨ ],
     and [|] and [⟩] each go on their own line, under the [⟨]:

     {v
       ⁺⟨ t
        | k
        ⟩
     v}

   - [μ aᶜ. s] and [μ̃ xᵖ. s] put the body on the next line, under the [μ],
     when they don't fit.
   - [case] and [cocase] are [case { C₁ => s₁; C₂ => s₂ }] when they fit.
     Otherwise every clause goes on its own line, two columns in from the
     keyword, with a leading [{] or [;], and the closing [}] goes under them. A
     clause whose body doesn't fit puts the body on the next line, two columns
     in from the pattern.
   - Applications are [K(t₁, t₂; k₁, k₂)], and a nullary one is just [K]. When
     the arguments don't fit, each goes on its own line, two columns in, and
     the [)] goes on a line of its own. *)

open StdLabels

let default_width = 80

let separate sep docs =
  match docs with
  | [] -> Doc.empty
  | d :: ds -> List.fold_left ds ~init:d ~f:(fun acc d -> Doc.(acc ^^ sep ^^ d))
;;

let application name args coargs =
  let open Doc in
  let comma = text "," ^^ line in
  let inner =
    match args, coargs with
    | [], [] -> None
    | _, [] -> Some (separate comma args)
    | [], _ -> Some (text "; " ^^ separate comma coargs)
    | _, _ -> Some (separate comma args ^^ text ";" ^^ line ^^ separate comma coargs)
  in
  match inner with
  | None -> text name
  | Some inner ->
    group
      (align
         (text name ^^ text "(" ^^ nest 2 (softline ^^ inner) ^^ softline ^^ text ")"))
;;

let binder ?(head = Fun.id) sym bound body =
  Doc.(group (align (head (text sym ^^ bound ^^ text ".") ^^ line ^^ body)))
;;

let clauses kw docs =
  let open Doc in
  match docs with
  | [] -> text kw ^^ text " {}"
  | d :: ds ->
    let rest = List.map ds ~f:(fun d -> softline ^^ text "; " ^^ align d) in
    group
      (align
         (text kw
          ^^ nest 2 (line ^^ text "{ " ^^ align d ^^ concat rest ^^ line ^^ text "}")))
;;

let clause pattern body = Doc.(group (pattern ^^ text " =>" ^^ nest 2 (line ^^ body)))

(* Highlighting. A printer given [~part] annotates that part of what it prints
   with [`Focus]: all of it, only the [μ aᶜ.] or [μ̃ xᵖ.] of a binder, or only
   the clause of that name in a case or cocase. A part the term or coterm does
   not have, such as [Binder] of a constructor, highlights nothing. *)

type part =
  | Whole
  | Binder
  | Clause of string

let focus doc = Doc.annotate `Focus doc

let focus_if b doc = if b then focus doc else doc

let focus_whole part doc =
  match part with
  | Some Whole -> focus doc
  | _ -> doc
;;

let focus_binder part =
  match part with
  | Some Binder -> focus
  | _ -> Fun.id
;;

let focus_clause part name =
  match part with
  | Some (Clause n) -> String.equal n name
  | _ -> false
;;

let rec term_doc part (t : term) : _ Doc.t =
  focus_whole part
  @@
  match t with
  | Var v -> Var.to_doc v
  | Ctor { ctor_name; ctor_args; ctor_coargs } ->
    application
      ctor_name
      (List.map ctor_args ~f:(term_doc None))
      (List.map ctor_coargs ~f:(coterm_doc None))
  | Cocase cls ->
    clauses
      "cocase"
      (List.map cls ~f:(fun c ->
         focus_if (focus_clause part c.cocase_name) (cocase_clause_to_doc c)))
  | Mu { mu_covar; mu_body } ->
    binder
      ~head:(focus_binder part)
      "μ "
      (Covar.to_doc mu_covar)
      (stmt_to_doc mu_body)

and coterm_doc part (k : coterm) : _ Doc.t =
  focus_whole part
  @@
  match k with
  | Covar k -> Covar.to_doc k
  | Exit -> Doc.text "★"
  | Case cls ->
    clauses
      "case"
      (List.map cls ~f:(fun c ->
         focus_if (focus_clause part c.case_name) (case_clause_to_doc c)))
  | Dtor { dtor_name; dtor_args; dtor_coargs } ->
    application
      dtor_name
      (List.map dtor_args ~f:(term_doc None))
      (List.map dtor_coargs ~f:(coterm_doc None))
  | Mu_tilde { mt_var; mt_body } ->
    binder ~head:(focus_binder part) "μ̃ " (Var.to_doc mt_var) (stmt_to_doc mt_body)

(* [~focus_polarity] highlights the cut's polarity; [~term_part] and
   [~coterm_part] highlight a part of either side. *)
and stmt_to_doc ?(focus_polarity = false) ?term_part ?coterm_part (s : stmt) : _ Doc.t =
  match s with
  | Cut { polarity; term; coterm } ->
    let open Doc in
    (* [nest 1] puts the [|] and [⟩] lines under the [⟨]. The space after [⟨]
       appears only when the cut is broken, lining the term up with the coterm
       after [| ]. *)
    group
      (align
         (focus_if focus_polarity (Polarity.to_doc polarity)
          ^^ nest
               1
               (text "⟨"
                ^^ flat_alt empty (text " ")
                ^^ align (term_doc term_part term)
                ^^ line
                ^^ text "| "
                ^^ align (coterm_doc coterm_part coterm)
                ^^ softline
                ^^ text "⟩")))

and cocase_clause_to_doc { cocase_name; cocase_params; cocase_coparams; cocase_body } =
  clause
    (application
       cocase_name
       (List.map cocase_params ~f:Var.to_doc)
       (List.map cocase_coparams ~f:Covar.to_doc))
    (stmt_to_doc cocase_body)

and case_clause_to_doc { case_name; case_params; case_coparams; case_body } =
  clause
    (application
       case_name
       (List.map case_params ~f:Var.to_doc)
       (List.map case_coparams ~f:Covar.to_doc))
    (stmt_to_doc case_body)
;;

let term_to_doc ?part t = term_doc part t
let coterm_to_doc ?part k = coterm_doc part k

let render ?(width = default_width) doc = Doc.to_string (fst (Doc.render ~width doc))

(* As [render], with each annotated region wrapped in the ANSI escape [style]
   gives its annotation. Closing a region resets the terminal, then restores
   the styles of the regions still open. *)
let render_styled ?(width = default_width) ~style doc =
  let buf = Buffer.create 1024 in
  let restore open_anns =
    List.iter (List.rev open_anns) ~f:(fun a -> Buffer.add_string buf (style a))
  in
  let rec go open_anns (stream : _ Doc.stream) =
    match stream with
    | S_empty -> ()
    | S_text (_, s, rest) ->
      Buffer.add_string buf s;
      go open_anns rest
    | S_line (indent, rest) ->
      Buffer.add_char buf '\n';
      Buffer.add_string buf (String.make indent ' ');
      go open_anns rest
    | S_ann_push (a, rest) ->
      Buffer.add_string buf (style a);
      go (a :: open_anns) rest
    | S_ann_pop rest ->
      let open_anns = List.tl open_anns in
      Buffer.add_string buf "\027[0m";
      restore open_anns;
      go open_anns rest
  in
  go [] (fst (Doc.render ~width doc));
  Buffer.contents buf
;;

let term_to_string ?width t = render ?width (term_to_doc t)
let coterm_to_string ?width k = render ?width (coterm_to_doc k)
let stmt_to_string ?width s = render ?width (stmt_to_doc s)

(* Laid out to the formatter's margin. *)
let pp to_doc ppf x =
  Format.pp_print_string ppf (render ~width:(Format.pp_get_margin ppf ()) (to_doc x))
;;

let pp_term ppf t = pp term_to_doc ppf t
let pp_coterm ppf k = pp coterm_to_doc ppf k
let pp_stmt ppf s = pp (fun s -> stmt_to_doc s) ppf s
