open Syntax
open Semantics

let cut_pos term coterm = Cut { polarity = Polarity.Pos; term; coterm }
let cut_neg term coterm = Cut { polarity = Polarity.Neg; term; coterm }
let mu mu_covar mu_body = Mu { mu_covar; mu_body }
let mu_tilde mt_var mt_body = Mu_tilde { mt_var; mt_body }

let ctor ?(coargs = []) ctor_name ctor_args =
  Ctor { ctor_name; ctor_args; ctor_coargs = coargs }
;;

let dtor ?(coargs = []) dtor_name dtor_args =
  Dtor { dtor_name; dtor_args; dtor_coargs = coargs }
;;

let tt = ctor "True" []
let ff = ctor "False" []

let case_of ?(params = []) ?(coparams = []) name body =
  { case_name = name; case_params = params; case_coparams = coparams; case_body = body }
;;

let cocase_of ?(params = []) ?(coparams = []) name body =
  { cocase_name = name
  ; cocase_params = params
  ; cocase_coparams = coparams
  ; cocase_body = body
  }
;;

(* not c: negate a Boolean and pass it on to c. *)
let not_ coterm =
  Case [ case_of "True" (cut_pos ff coterm); case_of "False" (cut_pos tt coterm) ]
;;

(* A thunk is an object with one destructor: force(; g) runs it and sends its answer to g. *)
let thunk covar body = Cocase [ cocase_of ".force" ~coparams:[ covar ] body ]
let force coterm = dtor ".force" [] ~coargs:[ coterm ]
let covar x = Covar.of_string x
let var x = Var.of_string x
(* *)

let term_first =
  cut_pos (mu (covar "a") (cut_pos tt Exit)) (mu_tilde (var "x") (cut_pos ff Exit))
;;

let coterm_first =
  cut_neg (mu (covar "a") (cut_pos tt Exit)) (mu_tilde (var "x") (cut_pos ff Exit))
;;

let negate = cut_pos tt (not_ Exit)

let force_thunk =
  let g = covar "g" in
  cut_neg (thunk g (cut_pos tt (Covar g))) (force Exit)
;;

let escape =
  let a = covar "a" in
  let b = covar "b" in
  let x = var "x" in
  cut_pos
    (mu a (cut_pos (mu b (cut_pos tt (Covar a))) (mu_tilde x (cut_pos ff (Covar a)))))
    Exit
;;

let no_way_back =
  let a = covar "a" in
  let b = covar "b" in
  let r = var "r" in
  cut_pos
    (mu
       a
       (cut_pos (mu b (cut_pos tt (Covar a))) (mu_tilde r (cut_pos (Var r) (Covar a)))))
    (not_ Exit)
;;

let answer_passing =
  let a = covar "a" in
  let rho = covar "rho" in
  let x = var "x" in
  let r = var "r" in
  let waiting =
    Case
      [ case_of
          "Resume"
          ~params:[ x ]
          ~coparams:[ rho ]
          (cut_pos (Var x) (not_ (Covar rho)))
      ]
  in
  let resume term coterm =
    cut_pos (ctor "Resume" [ term ] ~coargs:[ coterm ]) (Covar a)
  in
  cut_pos (mu a (resume tt (mu_tilde r (resume (Var r) Exit)))) waiting
;;

let tr_answer_passing = Semantics.trace answer_passing
