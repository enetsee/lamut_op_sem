open Basic
open Syntax

let answer_passing : stmt =
  let v = Var.of_string
  and k = Covar.of_string in
  let ctor ?(args = []) ?(coargs = []) ctor_name =
    Ctor { ctor_name; ctor_args = args; ctor_coargs = coargs }
  in
  Cut
    { polarity = Polarity.Pos
    ; term =
        Mu
          { mu_covar = k "a"
          ; mu_body =
              Cut
                { polarity = Polarity.Pos
                ; term =
                    ctor
                      "Resume"
                      ~args:[ ctor "True" ]
                      ~coargs:
                        [ Mu_tilde
                            { mt_var = v "r"
                            ; mt_body =
                                Cut
                                  { polarity = Polarity.Pos
                                  ; term =
                                      ctor "Resume" ~args:[ Var (v "r") ] ~coargs:[ Exit ]
                                  ; coterm = Covar (k "a")
                                  }
                            }
                        ]
                ; coterm = Covar (k "a")
                }
          }
    ; coterm =
        Case
          [ { case_name = "Resume"
            ; case_params = [ v "x" ]
            ; case_coparams = [ k "rho" ]
            ; case_body =
                Cut
                  { polarity = Polarity.Pos
                  ; term = Var (v "x")
                  ; coterm =
                      Case
                        [ { case_name = "True"
                          ; case_params = []
                          ; case_coparams = []
                          ; case_body =
                              Cut
                                { polarity = Polarity.Pos
                                ; term = ctor "False"
                                ; coterm = Covar (k "rho")
                                }
                          }
                        ; { case_name = "False"
                          ; case_params = []
                          ; case_coparams = []
                          ; case_body =
                              Cut
                                { polarity = Polarity.Pos
                                ; term = ctor "True"
                                ; coterm = Covar (k "rho")
                                }
                          }
                        ]
                  }
            }
          ]
    }
;;

let env : Env.t =
  let open Env in
  let rho =
    Case
      [ { case_name = "True"
        ; case_params = []
        ; case_coparams = []
        ; case_body =
            Cut
              { polarity = Polarity.Pos
              ; term = Ctor { ctor_name = "False"; ctor_args = []; ctor_coargs = [] }
              ; coterm = Exit
              }
        }
      ]
  in
  let t = bind_var empty (Var.of_string "x") (Ctor { ctor_name = "True"; ctor_args = []; ctor_coargs = [] }) in
  let t = bind_covar t (Covar.of_string "a") Exit in
  bind_covar t (Covar.of_string "rho") rho
;;

let () =
  List.iter
    (fun width -> Printf.printf "--- env, width %d\n%s\n" width (Env.to_string ~width env))
    [ 30; 80 ];
  Printf.printf "--- empty env\n%s\n" (Env.to_string Env.empty)
;;

let () =
  List.iter
    (fun width ->
      Printf.printf "--- width %d\n%s\n" width (stmt_to_string ~width answer_passing))
    [ 50; 80; 200 ]
;;

let () =
  List.iter
    (fun width ->
      Printf.printf
        "--- trace, width %d\n%s\n"
        width
        (Semantics.trace_to_string ~width (Semantics.trace answer_passing)))
    [ 50; 100 ]
;;

let () =
  Printf.printf
    "--- coloured trace, width 100\n%s\n"
    (Semantics.trace_to_string ~width:100 ~color:true (Semantics.trace answer_passing))
;;

(* ⟨μ a. ⟨True | a⟩ | μ̃ x. ⟨x | ★⟩⟩ at either polarity: a critical pair the
   polarity settles. *)
let critical_pair polarity : stmt =
  let true_ = Ctor { ctor_name = "True"; ctor_args = []; ctor_coargs = [] } in
  Cut
    { polarity
    ; term =
        Mu
          { mu_covar = Covar.of_string "a"
          ; mu_body =
              Cut { polarity; term = true_; coterm = Covar (Covar.of_string "a") }
          }
    ; coterm =
        Mu_tilde
          { mt_var = Var.of_string "x"
          ; mt_body = Cut { polarity; term = Var (Var.of_string "x"); coterm = Exit }
          }
    }
;;

let no_clause : stmt =
  Cut
    { polarity = Polarity.Pos
    ; term = Ctor { ctor_name = "True"; ctor_args = []; ctor_coargs = [] }
    ; coterm =
        Case
          [ { case_name = "False"
            ; case_params = []
            ; case_coparams = []
            ; case_body =
                Cut
                  { polarity = Polarity.Pos
                  ; term = Ctor { ctor_name = "False"; ctor_args = []; ctor_coargs = [] }
                  ; coterm = Exit
                  }
            }
          ]
    }
;;

(* ⁺⟨False | μ̃ x. ⁺⟨K(True) | case { K(x) => ⁺⟨False | μ̃ x₁. ⁺⟨x | ★⟩⟩ }⟩⟩.
   The clause's [x] is renamed, as [x] is bound by then. [x₁] would be captured
   by the [μ̃ x₁] in its body, so it becomes [x₂], and the run ends with [True],
   the argument of [K]. *)
let avoids_capture : stmt =
  let pos term coterm = Cut { polarity = Polarity.Pos; term; coterm } in
  let ctor name args = Ctor { ctor_name = name; ctor_args = args; ctor_coargs = [] } in
  let x = Var.of_string "x"
  and x1 = Var.of_string "x₁" in
  pos
    (ctor "False" [])
    (Mu_tilde
       { mt_var = x
       ; mt_body =
           pos
             (ctor "K" [ ctor "True" [] ])
             (Case
                [ { case_name = "K"
                  ; case_params = [ x ]
                  ; case_coparams = []
                  ; case_body =
                      pos
                        (ctor "False" [])
                        (Mu_tilde { mt_var = x1; mt_body = pos (Var x) Exit })
                  }
                ])
       })
;;

let () =
  List.iter
    (fun (name, prog) ->
      Printf.printf
        "--- %s\n%s\n--- %s, coloured\n%s\n"
        name
        (Semantics.trace_to_string ~width:80 (Semantics.trace prog))
        name
        (Semantics.trace_to_string ~width:80 ~color:true (Semantics.trace prog)))
    [ "critical pair, ⁺", critical_pair Polarity.Pos
    ; "critical pair, ⁻", critical_pair Polarity.Neg
    ; "no clause", no_clause
    ; "avoids capture", avoids_capture
    ]
;;
