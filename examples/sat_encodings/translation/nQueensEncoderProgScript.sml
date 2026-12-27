(*
  Encoding program for the n-queens problem
*)
Theory nQueensEncoderProg
Ancestors
  misc set_sep list satCnf boolExpToCnf quantifierExp
  orderEncodingBool nqueens
  (* for parsing: *) parsing source_values
  toCnfHelper sat_encodersProg
Libs
  preamble basis


val _ = translation_extends "sat_encodersProg";

val _ = HOLFlags.set_bflag (Parse.show_assums, true);

val res = cml_trans every_at_most_one_def;
val res = cml_trans get_rows_def;
val res = cml_trans get_cols_def;
val res = cml_trans (REWRITE_RULE [MEMBER_INTRO] nub_def);
val res = cml_trans oEL_def;
val res = cml_trans get_element_def;
val res = cml_trans_pre "get_lr_diagonals_pre" get_lr_diagonals_def;
val res = cml_trans_pre "get_rl_diagonals_pre" get_rl_diagonals_def;
val res = cml_trans_pre "get_diagonals_pre" get_diagonals_def;
val res = cml_trans every_at_least_one_def;
val res = cml_trans_pre "nqueens_to_pseudobool_pre" nqueens_to_pseudoBool_def;
val res = cml_trans_pre "nqueens_to_cnf_pre" nqueens_to_cnf_def

Definition from_v_to_num_def:
  from_v_to_num (Num n) = n ∧
  from_v_to_num (Pair _ _) = 0
End

Definition encode_to_output_def:
  encode_to_output v_exp =
  let n = from_v_to_num v_exp in
    let cnf_exp = nqueens_to_cnf n in
      let (max_var, clauses) = get_max_var_and_clauses cnf_exp in
        Append
        (List [«p cnf »; num_to_str max_var; « »; num_to_str clauses; «\n»])
        (cnf_to_output cnf_exp)
End

Definition sat_to_assignment_inner_def:
  sat_to_assignment_inner w [] = w ∧
  sat_to_assignment_inner w (l::ls) =
  case l of
  | (Pair _ _) => sat_to_assignment_inner w ls
  | (Num n) => sat_to_assignment_inner w⦇n ↦ T⦈ ls
End

Definition sat_to_assignment_def:
  sat_to_assignment ls = sat_to_assignment_inner (λ_. F) ls
End

Definition bool_to_output_def:
  bool_to_output T = «X» ∧
  bool_to_output F = «O»
End

Definition row_to_output_def:
  row_to_output [] = List [] ∧
  row_to_output (c::cells) =
  Append (List [bool_to_output c; « »]) (row_to_output cells)
End

Definition problem_to_output_def:
  problem_to_output [] = List [] ∧
  problem_to_output (row::rows) =
  Append (row_to_output row) (Append (List [«\n»]) (problem_to_output rows))
End

Definition get_solved_rows_def:
  get_solved_rows (w:num assignment) (n:num) =
  MAP (λ row. MAP w row) (get_rows n)
End

Definition solve_to_output_def:
  solve_to_output v_exp sat =
  let n = from_v_to_num v_exp in
    let w = sat_to_assignment (v2list sat) in
      let solved_rows = get_solved_rows w n in
        problem_to_output solved_rows
End

Definition main_function_def:
  main_function (s:mlstring) =
  let v_exp = from_str (explode s) in
    case v_exp of
    | (Pair _ (Pair (Pair (Num 7561588) _) _)) =>
        solve_to_output (head v_exp) (tail (head (tail v_exp)))
    | _ => encode_to_output v_exp
End

val res = cml_trans from_v_to_num_def;
val res = cml_trans literal_to_output_def;
val res = cml_trans clause_to_output_def;
val res = cml_trans cnf_to_output_def;
val res = cml_trans get_max_var_def;
val res = cml_trans get_max_var_and_clauses_def;
val res = cml_trans_pre "encode_to_output_pre" encode_to_output_def;
val res = cml_trans sat_to_assignment_inner_def;
val res = cml_trans sat_to_assignment_def;
val res = cml_trans bool_to_output_def;
val res = cml_trans row_to_output_def;
val res = cml_trans problem_to_output_def;
val res = cml_trans get_solved_rows_def;
val res = cml_trans solve_to_output_def;
val res = cml_trans_pre "main_function_pre" main_function_def;

val _ = type_of “main_function” = “:mlstring -> mlstring app_list”
        orelse failwith "The main_function has the wrong type.";

Quote main = cakeml:
  print_app_list (main_function (TextIO.inputAll (TextIO.openStdIn ())));
End

val prog =
  get_ml_prog_state ()
  |> ml_progLib.clean_state
  |> ml_progLib.remove_snocs
  |> ml_progLib.get_thm
  |> REWRITE_RULE [ml_progTheory.ML_code_def]
  |> concl |> rator |> rator |> rand
  |> (fn tm => “^tm ++ ^main”)
  |> EVAL |> concl |> rand

Definition nQueens_encoder_prog_def:
  nQueens_encoder_prog = ^prog
End
