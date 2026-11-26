open StdLabels
open Syntax

(* The coterm `dest` for the covariable `src` in term `term`. *)
let rec subst_coterm_term (term : term) ~(src : Covar.t) ~(dest : coterm) : term =
  match term with
  | Var _ -> term
  | Ctor { ctor_name; ctor_args; ctor_coargs } ->
    let ctor_args = List.map ctor_args ~f:(subst_coterm_term ~src ~dest)
    and ctor_coargs = List.map ctor_coargs ~f:(subst_coterm_coterm ~src ~dest) in
    Ctor { ctor_name; ctor_args; ctor_coargs }
  | Cocase cocase_clauses ->
    Cocase (List.map cocase_clauses ~f:(subst_coterm_cocase_clause ~src ~dest))
  | Mu { mu_covar; mu_body } ->
    let mu_body =
      if Covar.equal mu_covar src then mu_body else subst_coterm_stmt mu_body ~src ~dest
    in
    Mu { mu_covar; mu_body }

and subst_coterm_coterm (coterm : coterm) ~(src : Covar.t) ~(dest : coterm) : coterm =
  match coterm with
  | Covar covar -> if Covar.equal covar src then dest else coterm
  | Exit -> coterm
  | Case case_clauses ->
    Case (List.map case_clauses ~f:(subst_coterm_case_clause ~src ~dest))
  | Dtor { dtor_name; dtor_args; dtor_coargs } ->
    let dtor_args = List.map dtor_args ~f:(subst_coterm_term ~src ~dest)
    and dtor_coargs = List.map dtor_coargs ~f:(subst_coterm_coterm ~src ~dest) in
    Dtor { dtor_name; dtor_args; dtor_coargs }
  | Mu_tilde { mt_var; mt_body } ->
    let mt_body = subst_coterm_stmt mt_body ~src ~dest in
    Mu_tilde { mt_var; mt_body }

and subst_coterm_stmt (stmt : stmt) ~(src : Covar.t) ~(dest : coterm) : stmt =
  match stmt with
  | Cut { polarity; term; coterm } ->
    let term = subst_coterm_term term ~src ~dest
    and coterm = subst_coterm_coterm coterm ~src ~dest in
    Cut { polarity; term; coterm }

and subst_coterm_cocase_clause
      (cocase_clause : cocase_clause)
      ~(src : Covar.t)
      ~(dest : coterm)
  : cocase_clause
  =
  if List.mem src ~set:cocase_clause.cocase_coparams
  then cocase_clause
  else (
    let cocase_body = subst_coterm_stmt cocase_clause.cocase_body ~src ~dest in
    { cocase_clause with cocase_body })

and subst_coterm_case_clause (case_clause : case_clause) ~(src : Covar.t) ~(dest : coterm)
  : case_clause
  =
  if List.mem src ~set:case_clause.case_coparams
  then case_clause
  else (
    let case_body = subst_coterm_stmt case_clause.case_body ~src ~dest in
    { case_clause with case_body })
;;

(* The term `dest` for the variable `src` in term `term`. *)
let rec subst_term_term (term : term) ~(src : Var.t) ~(dest : term) : term =
  match term with
  | Var var -> if Var.equal var src then dest else term
  | Ctor { ctor_name; ctor_args; ctor_coargs } ->
    let ctor_args = List.map ctor_args ~f:(subst_term_term ~src ~dest)
    and ctor_coargs = List.map ctor_coargs ~f:(subst_term_coterm ~src ~dest) in
    Ctor { ctor_name; ctor_args; ctor_coargs }
  | Cocase cocase_clauses ->
    Cocase (List.map cocase_clauses ~f:(subst_term_cocase_clause ~src ~dest))
  | Mu { mu_covar; mu_body } ->
    Mu { mu_covar; mu_body = subst_term_stmt mu_body ~src ~dest }

and subst_term_coterm (coterm : coterm) ~(src : Var.t) ~(dest : term) : coterm =
  match coterm with
  | Covar _ | Exit -> coterm
  | Case case_clauses ->
    Case (List.map case_clauses ~f:(subst_term_case_clause ~src ~dest))
  | Dtor { dtor_name; dtor_args; dtor_coargs } ->
    let dtor_args = List.map dtor_args ~f:(subst_term_term ~src ~dest)
    and dtor_coargs = List.map dtor_coargs ~f:(subst_term_coterm ~src ~dest) in
    Dtor { dtor_name; dtor_args; dtor_coargs }
  | Mu_tilde { mt_var; mt_body } ->
    let mt_body =
      if Var.equal mt_var src then mt_body else subst_term_stmt mt_body ~src ~dest
    in
    Mu_tilde { mt_var; mt_body }

and subst_term_stmt (stmt : stmt) ~(src : Var.t) ~(dest : term) : stmt =
  match stmt with
  | Cut { polarity; term; coterm } ->
    let term = subst_term_term term ~src ~dest
    and coterm = subst_term_coterm coterm ~src ~dest in
    Cut { polarity; term; coterm }

and subst_term_cocase_clause (cocase_clause : cocase_clause) ~(src : Var.t) ~(dest : term)
  : cocase_clause
  =
  if List.mem src ~set:cocase_clause.cocase_params
  then cocase_clause
  else (
    let cocase_body = subst_term_stmt cocase_clause.cocase_body ~src ~dest in
    { cocase_clause with cocase_body })

and subst_term_case_clause (case_clause : case_clause) ~(src : Var.t) ~(dest : term)
  : case_clause
  =
  if List.mem src ~set:case_clause.case_params
  then case_clause
  else (
    let case_body = subst_term_stmt case_clause.case_body ~src ~dest in
    { case_clause with case_body })
;;

type eval_error =
  | Unbound_var of Var.t
  | Unbound_covar of Covar.t
  | No_clause_for_ctor of string
  | No_clause_for_dtor of string
  | Malformed_cut_ctor_dtor
  | Malformed_cut_cocase_case
  | Arity_mismatch_params of
      { n_param : int
      ; n_arg : int
      }
  | Arity_mismatch_coparams of
      { n_coparam : int
      ; n_coarg : int
      }

(* The rule a step applied. A [μ] against a [μ̃] is a critical pair: either
   rule applies, and the cut's polarity chooses, [μ] for [⁺] and [μ̃] for [⁻].
   [by_polarity] records that the step was such a choice. *)
type rule =
  | R_mu of { by_polarity : bool } (* ⟨μα.s | k⟩: α ↦ k in s *)
  | R_mu_tilde of { by_polarity : bool } (* ⟨t | μ̃x.s⟩: x ↦ t in s *)
  | R_case of string (* ⟨K(…) | case {…}⟩: the clause for K *)
  | R_cocase of string (* ⟨cocase {…} | D(…)⟩: the clause for D *)

type step =
  | Stuck of eval_error
  | Done of term
  | Next of rule * stmt * Env.t

(* A run from [start], in the empty environment. *)
type trace =
  { start : stmt
  ; steps : step list
  }

(* Pretty printing. *)

let eval_error_to_doc (e : eval_error) : _ Doc.t =
  let open Doc in
  match e with
  | Unbound_var v -> text "unbound variable " ^^ Var.to_doc v
  | Unbound_covar k -> text "unbound covariable " ^^ Covar.to_doc k
  | No_clause_for_ctor name -> text ("no clause for constructor " ^ name)
  | No_clause_for_dtor name -> text ("no clause for destructor " ^ name)
  | Malformed_cut_ctor_dtor -> text "a constructor cut against a destructor"
  | Malformed_cut_cocase_case -> text "a cocase cut against a case"
  | Arity_mismatch_params { n_param; n_arg } ->
    text (Printf.sprintf "%d parameters, but %d arguments" n_param n_arg)
  | Arity_mismatch_coparams { n_coparam; n_coarg } ->
    text (Printf.sprintf "%d coparameters, but %d coarguments" n_coparam n_coarg)
;;

let rule_to_doc (r : rule) : _ Doc.t =
  let open Doc in
  match r with
  | R_mu { by_polarity = false } -> text "μ"
  | R_mu { by_polarity = true } -> text "μ, before μ̃ in a ⁺ cut"
  | R_mu_tilde { by_polarity = false } -> text "μ̃"
  | R_mu_tilde { by_polarity = true } -> text "μ̃, before μ in a ⁻ cut"
  | R_case name -> text ("case " ^ name)
  | R_cocase name -> text ("cocase " ^ name)
;;

(* What the step out of a state uses, to highlight in it: the polarity, if it
   chose the rule, and a part of each side of the cut. *)
let focus_of_step (s : step) =
  match s with
  | Next (R_mu { by_polarity }, _, _) -> by_polarity, Some Binder, Some Whole
  | Next (R_mu_tilde { by_polarity }, _, _) -> by_polarity, Some Whole, Some Binder
  | Next (R_case name, _, _) -> false, Some Whole, Some (Clause name)
  | Next (R_cocase name, _, _) -> false, Some (Clause name), Some Whole
  | Done _ -> false, Some Whole, Some Whole
  | Stuck _ -> false, None, None
;;

(* A state [s ∥ env]: the environment goes on the next line, under the
   statement, when the whole doesn't fit. [since] marks the bindings added
   since that environment; see [Env.to_doc]. Given [~next], the parts of the
   state that step uses are highlighted. A side of the cut the step looks up
   in the environment is highlighted where it occurs, and the part is
   highlighted in its binding. *)
let state_to_doc ?since ?next stmt env =
  let open Doc in
  let (Cut { term; coterm; _ }) = stmt in
  let focus_polarity, term_part, coterm_part =
    match next with
    | None -> false, None, None
    | Some s -> focus_of_step s
  in
  let term_part, var_focus =
    match term, term_part with
    | Var v, Some part when Var.Map.mem v env.Env.vars -> Some Whole, Some (v, part)
    | _ -> term_part, None
  in
  let coterm_part, covar_focus =
    match coterm, coterm_part with
    | Covar k, Some part when Covar.Map.mem k env.Env.covars -> Some Whole, Some (k, part)
    | _ -> coterm_part, None
  in
  group
    (align
       (stmt_to_doc ~focus_polarity ?term_part ?coterm_part stmt
        ^^ line
        ^^ text "∥ "
        ^^ align (Env.to_doc ?since ?var_focus ?covar_focus env)))
;;

(* [⟶ rule] and the state reached on the line below, or [⟶ done: t], or
   [⟶ stuck: error]. *)
let step_to_doc ?since ?next (s : step) =
  let open Doc in
  match s with
  | Stuck e -> text "⟶ stuck: " ^^ eval_error_to_doc e
  | Done t -> text "⟶ done: " ^^ align (term_to_doc t)
  | Next (rule, stmt, env) ->
    text "⟶ "
    ^^ rule_to_doc rule
    ^^ hardline
    ^^ text "  "
    ^^ align (state_to_doc ?since ?next stmt env)
;;

let pp_eval_error ppf e = pp eval_error_to_doc ppf e
let pp_rule ppf r = pp rule_to_doc ppf r
let pp_step ppf s = pp (fun s -> step_to_doc s) ppf s
let step_to_string ?width s = render ?width (step_to_doc s)

(* The starting state, then each step. A state highlights the parts the step
   out of it uses, and the bindings the step into it added. *)
let trace_to_doc { start; steps } =
  let open Doc in
  let rec go since steps =
    match steps with
    | [] -> []
    | s :: rest ->
      let next = List.nth_opt rest 0 in
      let since' =
        match s with
        | Next (_, _, env) -> Some env
        | Stuck _ | Done _ -> since
      in
      step_to_doc ?since ?next s :: go since' rest
  in
  let start_doc =
    text "  " ^^ align (state_to_doc ?next:(List.nth_opt steps 0) start Env.empty)
  in
  separate hardline (start_doc :: go (Some Env.empty) steps)
;;

let pp_trace ppf t = pp trace_to_doc ppf t
let print_trace t = pp_trace Format.std_formatter t

(* With [~color:true], the parts of each state the next step uses are in bold
   yellow, and the bindings the step into it added are in green. *)
let ann_style = function
  | `Focus -> "\027[1;33m"
  | `Added -> "\027[32m"
;;

let trace_to_string ?width ?(color = false) t =
  let doc = trace_to_doc t in
  if color then render_styled ?width ~style:ann_style doc else render ?width doc
;;

(* Every variable and every covariable in [stmt], bound or free. *)
let names_in_stmt s =
  let vars = ref []
  and covars = ref [] in
  let add_vars vs = vars := vs @ !vars
  and add_covars ks = covars := ks @ !covars in
  let rec term = function
    | Var v -> add_vars [ v ]
    | Ctor { ctor_args; ctor_coargs; _ } ->
      List.iter ctor_args ~f:term;
      List.iter ctor_coargs ~f:coterm
    | Cocase cls ->
      List.iter cls ~f:(fun c ->
        add_vars c.cocase_params;
        add_covars c.cocase_coparams;
        stmt c.cocase_body)
    | Mu { mu_covar; mu_body } ->
      add_covars [ mu_covar ];
      stmt mu_body
  and coterm = function
    | Covar k -> add_covars [ k ]
    | Exit -> ()
    | Case cls ->
      List.iter cls ~f:(fun c ->
        add_vars c.case_params;
        add_covars c.case_coparams;
        stmt c.case_body)
    | Dtor { dtor_args; dtor_coargs; _ } ->
      List.iter dtor_args ~f:term;
      List.iter dtor_coargs ~f:coterm
    | Mu_tilde { mt_var; mt_body } ->
      add_vars [ mt_var ];
      stmt mt_body
  and stmt (Cut { term = t; coterm = k; _ }) =
    term t;
    coterm k
  in
  stmt s;
  !vars, !covars
;;

let bind_var_in env var term stmt =
  let var' =
    let vars, _ = names_in_stmt stmt in
    Env.fresh_var env var ~avoid:(fun v -> List.exists vars ~f:(Var.equal v))
  in
  let env = Env.bind_var env var' term in
  let stmt = subst_term_stmt stmt ~src:var ~dest:(Var var') in
  env, stmt
;;

let bind_vars_in env vars terms stmt =
  List.fold_left2 vars terms ~init:(env, stmt) ~f:(fun (env, stmt) var term ->
    bind_var_in env var term stmt)
;;

let bind_covar_in env covar coterm stmt =
  let covar' =
    let _, covars = names_in_stmt stmt in
    Env.fresh_covar env covar ~avoid:(fun k -> List.exists covars ~f:(Covar.equal k))
  in
  let env = Env.bind_covar env covar' coterm in
  let stmt = subst_coterm_stmt stmt ~src:covar ~dest:(Covar covar') in
  env, stmt
;;

let bind_covars_in env covars coterms stmt =
  List.fold_left2 covars coterms ~init:(env, stmt) ~f:(fun (env, stmt) covar coterm ->
    bind_covar_in env covar coterm stmt)
;;

let step_ctor_case env ctor_name ctor_args ctor_coargs case_clauses =
  let clause_opt =
    List.find_opt case_clauses ~f:(fun { case_name; _ } ->
      String.equal case_name ctor_name)
  in
  match clause_opt with
  | None -> Stuck (No_clause_for_ctor ctor_name)
  | Some { case_body; case_params; case_coparams } ->
    let n_param = List.length case_params
    and n_arg = List.length ctor_args in
    if n_param <> n_arg
    then Stuck (Arity_mismatch_params { n_param; n_arg })
    else (
      let n_coparam = List.length case_coparams
      and n_coarg = List.length ctor_coargs in
      if n_coparam <> n_coarg
      then Stuck (Arity_mismatch_coparams { n_coparam; n_coarg })
      else (
        let env, stmt = bind_vars_in env case_params ctor_args case_body in
        let env, stmt = bind_covars_in env case_coparams ctor_coargs stmt in
        Next (R_case ctor_name, stmt, env)))
;;

let step_cocase_dtor env cocase_clauses dtor_name dtor_args dtor_coargs =
  let clause_opt =
    List.find_opt cocase_clauses ~f:(fun { cocase_name; _ } ->
      String.equal cocase_name dtor_name)
  in
  match clause_opt with
  | None -> Stuck (No_clause_for_dtor dtor_name)
  | Some { cocase_body; cocase_params; cocase_coparams } ->
    let n_param = List.length cocase_params
    and n_arg = List.length dtor_args in
    if n_param <> n_arg
    then Stuck (Arity_mismatch_params { n_param; n_arg })
    else (
      let n_coparam = List.length cocase_coparams
      and n_coarg = List.length dtor_coargs in
      if n_coparam <> n_coarg
      then Stuck (Arity_mismatch_coparams { n_coparam; n_coarg })
      else (
        let env, stmt = bind_vars_in env cocase_params dtor_args cocase_body in
        let env, stmt = bind_covars_in env cocase_coparams dtor_coargs stmt in
        Next (R_cocase dtor_name, stmt, env)))
;;

let step (Cut { polarity; term; coterm }) env =
  match polarity, Env.lookup_term env term, Env.lookup_coterm env coterm with
  | Polarity.Pos, Mu { mu_covar; mu_body }, (Mu_tilde _ as coterm) ->
    (* Positive cut - bind the coterm in mu_body *)
    let env, stmt = bind_covar_in env mu_covar coterm mu_body in
    Next (R_mu { by_polarity = true }, stmt, env)
  | Polarity.Neg, (Mu _ as term), Mu_tilde { mt_var; mt_body } ->
    (* Negative cut - bind the term in the mt_body *)
    let env, stmt = bind_var_in env mt_var term mt_body in
    Next (R_mu_tilde { by_polarity = true }, stmt, env)
  | _, Mu { mu_covar; mu_body }, _ ->
    let env, stmt = bind_covar_in env mu_covar coterm mu_body in
    Next (R_mu { by_polarity = false }, stmt, env)
  | _, _, Mu_tilde { mt_var; mt_body } ->
    let env, stmt = bind_var_in env mt_var term mt_body in
    Next (R_mu_tilde { by_polarity = false }, stmt, env)
  | _, Var var, _ -> Stuck (Unbound_var var)
  | _, _, Covar covar -> Stuck (Unbound_covar covar)
  (* A constructor against a case: the clause of that constructor. *)
  | _, Ctor { ctor_name; ctor_args; ctor_coargs }, Case case_clauses ->
    step_ctor_case env ctor_name ctor_args ctor_coargs case_clauses
  (* An object against a destructor: the clause of that destructor. *)
  | _, Cocase cocase_clauses, Dtor { dtor_name; dtor_args; dtor_coargs } ->
    step_cocase_dtor env cocase_clauses dtor_name dtor_args dtor_coargs
  (* A value given to the exit ends the run. *)
  | _, value, Exit -> Done value
  | _, Ctor _, Dtor _ -> Stuck Malformed_cut_ctor_dtor
  | _, Cocase _, Case _ -> Stuck Malformed_cut_cocase_case
;;

let rec trace_help stmt env acc =
  let s = step stmt env in
  let acc = s :: acc in
  match s with
  | Stuck _ | Done _ -> acc
  | Next (_, stmt, env) -> trace_help stmt env acc
;;

let trace prog = { start = prog; steps = List.rev (trace_help prog Env.empty []) }
