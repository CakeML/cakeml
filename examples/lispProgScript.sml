(*
  Parsing and pretty printing of s-expressions
*)
Theory lispProg
Libs
  preamble basis
Ancestors
  misc set_sep list mlstring
  (* lisp: *) parsing source_values printing

val _ = translation_extends "basisProg";

val _ = HOLFlags.set_bflag (Parse.show_assums, true);

(* --- functions from source_valuesTheory --- *)

val res = cml_trans name_def;
val res = cml_trans head_def;
val res = cml_trans tail_def;
val res = cml_trans isNum_def;
val res = cml_trans v2list_def;
val res = cml_trans list_def;

(* --- functions from parsingTheory --- *)

val res = cml_trans quote_def;
val res = cml_trans parse_def;
val res = cml_trans end_line_def;
val res = cml_trans_pre "read_num_pre" read_num_def;
val res = cml_trans_pre "lex_pre" (REWRITE_RULE [MEMBER_INTRO] lex_def);

Theorem read_num_pre_thm[local]:
  ∀cs l h f x acc. x ≤ ORD l ⇒ read_num_pre l h f x acc cs
Proof
  Induct
  \\ once_rewrite_tac [fetch "-" "read_num_pre_def"]
  \\ rw []
QED

Theorem lex_pre[local]:
  ∀q cs acc. lex_pre q cs acc
Proof
  ho_match_mp_tac (latest_ind ())
  \\ rpt strip_tac
  \\ once_rewrite_tac [fetch "-" "lex_pre_def"]
  \\ rpt strip_tac
  \\ fs [FORALL_PROD, read_num_pre_thm]
  \\ gvs[MEMBER_def]
QED

val _ = update_precondition lex_pre;

val res = cml_trans lexer_def;

Definition from_str_def:
  from_str s = head (parse (lexer s) (Num 0) [])
End

val res = cml_trans from_str_def;

(* --- functions from printingTheory --- *)

val res = cml_trans_pre "num2str_pre" num2str_def;

Theorem num2str_pre[local]:
  ∀n. num2str_pre n
Proof
  ho_match_mp_tac num2str_ind \\ rpt strip_tac
  \\ once_rewrite_tac [fetch "-" "num2str_pre_def"] \\ rw []
  \\ ‘n MOD 10 < 10’ by fs [MOD_LESS, SF SFY_ss] \\ simp []
QED

val _ = update_precondition num2str_pre;

val res = cml_trans num2ascii_def;
val res = cml_trans_pre "ascii_name_pre" ascii_name_def;

Theorem ascii_name_pre[local]:
  ∀n. ascii_name_pre n
Proof
  rw [fetch "-" "ascii_name_pre_def"]
  \\ fs [Once num2ascii_def,AllCaseEqs()]
QED

val _ = update_precondition ascii_name_pre;

val res = cml_trans name2str_def;
val res = cml_trans dest_quote_def;
val res = cml_trans dest_list_def;
val res = cml_trans newlines_def;
val res = cml_trans v2pretty_def;
val res = cml_trans get_size_def;
val res = cml_trans get_next_size_def;
val res = cml_trans annotate_def;
val res = cml_trans remove_all_def;
val res = cml_trans smart_remove_def;
val res = cml_trans flatten_def;
val res = cml_trans dropWhile_def;
val res = cml_trans is_comment_def;
val res = cml_trans v2str_def;
val res = cml_trans vs2str_def;
