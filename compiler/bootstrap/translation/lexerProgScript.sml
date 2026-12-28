(*
  Translate the compiler's lexer.
*)
Theory lexerProg[no_sig_docs]
Ancestors
  lexer_fun lexer_impl from_cakeProg ml_translator
Libs
  preamble ml_translatorLib

val _ = temp_delsimps ["NORMEQ_CONV"]

val _ = translation_extends "from_cakeProg";

val _ = ml_translatorLib.ml_prog_update (ml_progLib.open_module "lexerProg");

val _ = register_type ``:tokens$token``;

val RW = REWRITE_RULE
val RW1 = ONCE_REWRITE_RULE
fun list_dest f tm =
  let val (x,y) = f tm in list_dest f x @ list_dest f y end
  handle HOL_ERR _ => [tm];
val dest_fun_type = dom_rng
val mk_fun_type = curry op -->;
fun list_mk_fun_type [ty] = ty
  | list_mk_fun_type (ty1::tys) =
      mk_fun_type ty1 (list_mk_fun_type tys)
  | list_mk_fun_type _ = fail()

val _ = add_preferred_thy "-";
val _ = add_preferred_thy "termination";

Theorem NOT_NIL_AND_LEMMA:
   (b <> [] /\ x) = if b = [] then F else x
Proof
  Cases_on `b` THEN FULL_SIMP_TAC std_ss []
QED

val extra_preprocessing = ref [MEMBER_INTRO,MAP];

fun def_of_const tm = let
  val res = dest_thy_const tm handle HOL_ERR _ =>
              failwith ("Unable to translate: " ^ term_to_string tm)
  val name = (#Name res)
  fun def_from_thy thy name =
    DB.fetch thy (name ^ "_pmatch") handle HOL_ERR _ =>
    DB.fetch thy (name ^ "_def") handle HOL_ERR _ =>
    DB.fetch thy (name ^ "_DEF") handle HOL_ERR _ =>
    DB.fetch thy name
  val def = def_from_thy "termination" name handle HOL_ERR _ =>
            def_from_thy (#Thy res) name handle HOL_ERR _ =>
            failwith ("Unable to find definition of " ^ name)
  val def = def |> RW (!extra_preprocessing)
                |> CONV_RULE (DEPTH_CONV BETA_CONV)
                |> SIMP_RULE bool_ss [IN_INSERT,NOT_IN_EMPTY]
                |> REWRITE_RULE [NOT_NIL_AND_LEMMA]
  in def end

val _ = (find_def_for_const := def_of_const);

val _ = cml_trans get_token_impl_def;

val _ = cml_trans peek_def;
val _ = cml_trans scan_while_def;
val _ = cml_trans scan_frac_part_def;
val _ = cml_trans read_num_def;
val _ = cml_auto_trans_pre "read_3digits_pre" read_3digits_def;

Theorem read_3digits_pre[local]:
  ∀s i. read_3digits_pre s i
Proof
  rw [fetch "-" "read_3digits_pre_def"] >> gvs [isDigit_def]
QED

val _ = update_precondition read_3digits_pre;
val _ = cml_trans escape_char_def;
val _ = cml_trans mk_char_token_def;
val _ = cml_auto_trans skip_comment_impl_def;
val _ = cml_auto_trans ident_token_def;

val _ = cml_auto_trans_pre "join_chunks_pre" join_chunks_def;

Theorem join_chunks_pre:
  k ≤ i ∧ i ≤ strlen s ⇒ join_chunks_pre s k i acc
Proof
  rw [fetch "-" "join_chunks_pre_def"]
QED

val _ = cml_auto_trans_pre "read_string_impl_pre" read_string_impl_def;

Theorem read_string_impl_pre[local]:
  ∀s k i acc loc.
    k ≤ i ∧ i ≤ strlen s ⇒ read_string_impl_pre s k i acc loc
Proof
  ho_match_mp_tac read_string_impl_ind >> rw [] >>
  simp [Once (fetch "-" "read_string_impl_pre_def")] >>
  rw [] >> gvs [join_chunks_pre] >>
  first_x_assum irule >>
  gvs [peek_def, escape_char_def, read_3digits_def, AllCaseEqs()]
QED

val _ = cml_auto_trans_pre "read_fficall_impl_pre" read_FFIcall_impl_def;

Theorem read_fficall_impl_pre[local]:
  ∀s k i acc loc.
    k ≤ i ∧ i ≤ strlen s ⇒ read_fficall_impl_pre s k i acc loc
Proof
  ho_match_mp_tac read_FFIcall_impl_ind >> rw [] >>
  simp [Once (fetch "-" "read_fficall_impl_pre_def")] >>
  rw [] >> gvs [join_chunks_pre]
QED

val _ = cml_auto_trans_pre "read_ident_impl_pre" read_Ident_impl_def;

Theorem read_ident_impl_pre[local]:
  ∀s i loc acc. read_ident_impl_pre s i loc acc
Proof
  ho_match_mp_tac read_Ident_impl_ind >> rw [] >>
  simp [Once (fetch "-" "read_ident_impl_pre_def")] >>
  rw [] >> gvs [] >>
  qspecl_then [‘isSymbol’,‘s’,‘i+1’] mp_tac scan_while_strlen >>
  qspecl_then [‘isSymbol’,‘s’,‘i+1’] mp_tac scan_while_LESS_EQ >>
  qspecl_then [‘isAlphaNumPrime’,‘s’,‘i+1’] mp_tac scan_while_strlen >>
  qspecl_then [‘isAlphaNumPrime’,‘s’,‘i+1’] mp_tac scan_while_LESS_EQ >>
  simp []
QED

val _ = update_precondition read_ident_impl_pre;

val _ = cml_auto_trans_pre "next_token_impl_pre" next_token_impl_def;

Theorem read_num_strlen[local]:
  ∀b P s i n m j.
    read_num b P s i n = (m,j) ∧ i ≤ strlen s ⇒ j ≤ strlen s
Proof
  ho_match_mp_tac read_num_ind >> rpt gen_tac >> strip_tac >>
  simp [Once read_num_def] >> rw [] >> gvs []
QED

Theorem scan_frac_part_strlen[local]:
  i ≤ strlen s ∧ j ≤ strlen s ⇒ i + (scan_frac_part s j - i) ≤ strlen s
Proof
  strip_tac >>
  ‘scan_frac_part s j ≤ strlen s’ by (
    rw [scan_frac_part_def] >> irule scan_while_strlen >>
    gvs [peek_def, AllCaseEqs()]) >>
  simp []
QED

Theorem scan_frac_part_bounds[local]:
  i + 1 ≤ j ⇒ i ≤ scan_frac_part s j ∧ 1 ≤ scan_frac_part s j - i
Proof
  qspecl_then [‘s’,‘j’] assume_tac scan_frac_part_LESS_EQ >> simp []
QED

Theorem next_token_impl_pre[local]:
  ∀s i loc. next_token_impl_pre s i loc
Proof
  ho_match_mp_tac next_token_impl_ind >> rw [] >>
  simp [Once (fetch "-" "next_token_impl_pre_def")] >>
  rw [] >> gvs [peek_def, AllCaseEqs()] >>
  imp_res_tac read_num_LESS_EQ >>
  imp_res_tac read_num_strlen >>
  qspecl_then [‘isAlphaNumPrime’,‘s’,‘i+1’] mp_tac scan_while_strlen >>
  qspecl_then [‘isAlphaNumPrime’,‘s’,‘i+1’] mp_tac scan_while_LESS_EQ >>
  simp [read_string_impl_pre, read_fficall_impl_pre, scan_frac_part_strlen,
        scan_frac_part_bounds]
QED

val _ = update_precondition next_token_impl_pre;

val _ = cml_trans lexer_impl_aux_def;
val res = cml_auto_trans lexer_impl_def;

val _ = null (hyp res) orelse failwith "Unproved lexer precondition";

val _ = ml_translatorLib.ml_prog_update (ml_progLib.close_module NONE);

val _ = (ml_translatorLib.clean_on_exit := true);
