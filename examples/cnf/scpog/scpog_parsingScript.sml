(*
   Parsing interface for SCPOG files
*)
Theory scpog_parsing
Ancestors
  misc input_lex syntax_helper mlint scpog scpog_check
Libs
  preamble

(* The parsing of SCPOG files is trusted by the checker,
  so the parser is kept simple and easy to inspect.
  The input CNF and its projection are parsed by dimacs. *)

(* parse positive numbers until a zero that ends the line *)
Definition parse_nat_until_zero_def:
  parse_nat_until_zero ls =
  case parse_until_zero_nn ls of
    SOME (i0,[]) => SOME i0
  | _ => NONE
End

Definition parse_root_def:
  (parse_root [INR i] = SOME (Root i)) ∧
  (parse_root _ = NONE)
End

(* Parses {clause} 0 {hints} 0 *)
Definition parse_rup_add_def:
  parse_rup_add b n ls =
  case parse_until_zero ls of NONE => NONE
  | SOME (C,rest) =>
  case parse_nat_until_zero rest of NONE => NONE
  | SOME i0 => SOME (RupAdd b n C i0)
End

Definition parse_arb_del_def:
  parse_arb_del ls =
  case parse_nat_until_zero ls of NONE => NONE
  | SOME ls => SOME (ArbDel ls)
End

Definition parse_pro_aux_def:
  parse_pro_aux ls =
  case ls of
  | INR i::ls =>
    if i > 0:int then
      case parse_until_zero ls of
      | SOME (lits,[]) => SOME (Num (ABS i),lits)
      | _ => NONE
    else NONE
  | _ => NONE
End

Definition parse_pro_def:
  parse_pro id ls =
  case parse_pro_aux ls of
    SOME (v,lits) => SOME (DeclPro id v lits)
  | _ => NONE
End

Definition parse_sko_def:
  parse_sko id ls =
  case parse_pro_aux ls of
    SOME (v,lits) => SOME (DeclSko id v lits)
  | _ => NONE
End

Definition parse_sum_def:
  parse_sum id ls =
  case ls of
    (INR i::INR l1::INR l2::ls) =>
    if i > 0
    then
      case parse_nat_until_zero ls of NONE => NONE
      | SOME nat_until_zero => SOME (DeclSum id (Num (ABS i)) l1 l2 nat_until_zero)
    else NONE
  | _ => NONE
End

(* case on the headings *)
Definition parse_scpstep_def:
  parse_scpstep ls =
  case ls of
  | INL s::ls =>
    if s = «c» then SOME Skip
    else if s = «D» then parse_arb_del ls
    else if s = «r» then parse_root ls
    else NONE
  | INR i::INL s::ls =>
    if i > 0 then
      let C = Num (ABS i) in
      if s = «a» then parse_rup_add F C ls
      else if s = «as» then parse_rup_add T C ls
      else if s = «p» then parse_pro C ls
      else if s = «s» then parse_sum C ls
      else if s = «t» then parse_sko C ls
      else NONE
    else NONE
  | _ => NONE
End

Definition parse_scpsteps_def:
  (parse_scpsteps [] = SOME []) ∧
  (parse_scpsteps (l::ls) =
    case parse_scpstep (toks l) of
      NONE => NONE
    | SOME s =>
      (case parse_scpsteps ls of
        NONE => NONE
      | SOME ss => SOME (s :: ss))
    )
End
