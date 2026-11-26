type t =
  | Pos
  | Neg

let to_string = function
  | Pos -> "⁺"
  | Neg -> "⁻"
;;

let to_doc t = Handsome.Utf8.text (to_string t)
let pp ppf t = Format.pp_print_string ppf (to_string t)
