(*
  Translate the compiler's parser.
*)
Theory parserProg[no_sig_docs]
Ancestors
  cmlParse cmlPEG lexerProg ml_translator semanticPrimitives
Libs
  preamble ml_translatorLib

val _ = temp_delsimps ["NORMEQ_CONV", "lift_disj_eq", "lift_imp_disj"]

val _ = translation_extends "lexerProg";

val _ = ml_translatorLib.ml_prog_update (ml_progLib.open_module "parserProg");

(* translator setup *)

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

(* parsing: peg_exec and cmlPEG *)

val res = register_type``:(tokens$token,MMLnonT,location$locs) parsetree``;
val res = register_type``:MMLnonT``;

(* checking GRAMMAR_PARSETREE_TYPE etc is known to be an EqualityType *)
val EqType_PT_rule = EqualityType_rule [] ``:(tokens$token,MMLnonT,location$locs) parsetree``;

val _ = cml_trans_pre "validaddsym_pre" (def_of_const ``validAddSym``);

Theorem validaddsym_pre_lemma[local]:
  ∀x. validaddsym_pre x = T
Proof
  simp[fetch "-" "validaddsym_pre_def"]
QED
val _ = update_precondition validaddsym_pre_lemma;

Theorem not_mlstring_emp[simp]:
  x ≠  «» ⇒
  0 < strlen x
Proof
  Cases_on`x`>>rw[]>>
  Cases_on`s`>>gvs[]
QED

(* parsing: cmlvalid *)

Theorem monad_unitbind_assert:
  !b x. OPTION_IGNORE_BIND (OPTION_GUARD b) x = if b then x else NONE
Proof
  Cases THEN EVAL_TAC THEN SIMP_TAC std_ss []
QED

(* parsing: ptree converstion *)

Theorem OPTION_BIND_THM:
   !x y. OPTION_BIND x y = case x of NONE => NONE | SOME i => y i
Proof
  Cases THEN SRW_TAC [] []
QED

val _ = (extra_preprocessing :=
  [MEMBER_INTRO,MAP,OPTION_BIND_THM,monad_unitbind_assert]);

Theorem maybe_handleRef_eq:
  !p. maybe_handleRef p =
      case p of
      | (Pcon (SOME (Short n)) [pat]) => if n = «Ref» then Pref pat else p
      | _ => p
Proof
  recInduct cmlPtreeConversionTheory.maybe_handleRef_ind
  \\ rw [cmlPtreeConversionTheory.maybe_handleRef_def]
  \\ every_case_tac \\ fs []
QED

val _ = cml_trans maybe_handleRef_eq

(* Both lexical and declaration opens reach module-path conversion. Translate
   it with its unconditional certificate before either recursive consumer. *)
val _ = cml_auto_trans (def_of_const ``ptree_ModPath``);

(* conversion of literals such as 4.0 to 64-bit floats *)

val _ = cml_trans ml_doubleTheory.find_scale_def;
val _ = cml_trans_pre "frac_to_bits_pre" ml_doubleTheory.frac_to_bits_def;

Theorem find_scale_pos[local]:
  ∀q s d s1 d1. find_scale q s d = (s1,d1) ∧ 0 < d ⇒ 0 < d1
Proof
  ho_match_mp_tac ml_doubleTheory.find_scale_ind >> rpt gen_tac >> strip_tac >>
  simp [Once ml_doubleTheory.find_scale_def] >> rw [] >> gvs []
QED

Theorem frac_to_bits_pre[local]:
  0 < d ⇒ frac_to_bits_pre n d
Proof
  rw [fetch "-" "frac_to_bits_pre_def"] >>
  metis_tac [find_scale_pos, NOT_ZERO_LT_ZERO]
QED

val _ = use_sub_check true;
val _ = cml_trans ml_doubleTheory.read_fraction_def;
val _ = cml_trans ml_doubleTheory.read_decimal_def;
val _ = use_sub_check false;
val _ = cml_trans_pre "string_to_fp64_pre" ml_doubleTheory.string_to_fp64_def;

Theorem read_fraction_pos[local]:
  ∀cs n d n1 d1. ml_double$read_fraction cs n d = (n1,d1) ∧ 0 < d ⇒ 0 < d1
Proof
  Induct >> rw [ml_doubleTheory.read_fraction_def] >> res_tac >> gvs []
QED

Theorem read_decimal_pos[local]:
  ∀cs n n1 d1. ml_double$read_decimal cs n = (n1,d1) ⇒ 0 < d1
Proof
  Induct >> rw [ml_doubleTheory.read_decimal_def] >>
  imp_res_tac read_fraction_pos >> gvs [] >> res_tac
QED

Theorem string_to_fp64_pre[local]:
  ∀s. string_to_fp64_pre s
Proof
  rw [fetch "-" "string_to_fp64_pre_def"] >>
  metis_tac [frac_to_bits_pre, read_decimal_pos]
QED

val _ = update_precondition string_to_fp64_pre;

val _ = cml_auto_trans (def_of_const ``ptree_Expr``);

val _ = cml_trans (def_of_const ``ptree_linfix``);

val _ = cml_auto_trans (def_of_const ``ptree_TypeDec``);

val _ = def_of_const “ptree_DtypeDecl” |> cml_trans;

val def = cmlPtreeConversionTheory.ptree_SpeclineList_def
  |> SIMP_RULE (srw_ss()) [OPTION_CHOICE_def |> DefnBase.one_line_ify NONE,
                           OPTION_BIND_def |> DefnBase.one_line_ify NONE,
                           OPTION_IGNORE_BIND_def |> DefnBase.one_line_ify NONE,
                           OPTION_GUARD_def |> DefnBase.one_line_ify NONE]

val res = cml_auto_trans def;

val _ = def_of_const “ptree_SignatureValue” |> cml_trans

Theorem ptree_Decls[local]:
  ptree_Decls x =
     case x of
     | Lf t => ptree_Decls (Lf t)
     | Nd (a1,a2) b => ptree_Decls (Nd (a1,a2) b)
Proof
  Cases_on ‘x’ \\ fs []
  \\ rename [‘Nd p’] \\ PairCases_on ‘p’ \\ fs []
QED

Theorem ptree_Structure[local]:
  ptree_Structure x =
     case x of
     | Lf t => ptree_Structure (Lf t)
     | Nd (a1,a2) b => ptree_Structure (Nd (a1,a2) b)
Proof
  Cases_on ‘x’ \\ fs []
  \\ rename [‘Nd p’] \\ PairCases_on ‘p’ \\ fs []
QED

val def =
  LIST_CONJ
    [cmlPtreeConversionTheory.ptree_Decl_def |> CONJUNCT1 |> SPEC_ALL,
     ptree_Decls
     |> ONCE_REWRITE_RULE  [cmlPtreeConversionTheory.ptree_Decl_def],
     ptree_Structure
     |> ONCE_REWRITE_RULE  [cmlPtreeConversionTheory.ptree_Decl_def]]
  |> SIMP_RULE (srw_ss()) [OPTION_CHOICE_def |> DefnBase.one_line_ify NONE,
                           OPTION_BIND_def |> DefnBase.one_line_ify NONE,
                           OPTION_IGNORE_BIND_def |> DefnBase.one_line_ify NONE,
                           OPTION_GUARD_def |> DefnBase.one_line_ify NONE]

val ptree_decl_pre_def =
  cml_auto_trans_pre "ptree_decl_pre ptree_decls_pre ptree_structure_pre" def;

Theorem ptree_decl_pre[local]:
  (∀pt. ptree_decl_pre pt) ∧ (∀pt. ptree_decls_pre pt) ∧
  (∀pt. ptree_structure_pre pt)
Proof
  ho_match_mp_tac
    (cmlPtreeConversionTheory.ptree_Decl_ind
     |> SIMP_RULE (srw_ss()) [AllCaseEqs(),PULL_EXISTS])
  \\ rpt conj_tac
  \\ rpt strip_tac
  \\ once_rewrite_tac [ptree_decl_pre_def]
  \\ fs []
  \\ rpt strip_tac
  \\ gvs [AllCaseEqs()]
QED

val _ = ptree_decl_pre |> update_precondition;

val _ = cml_trans (def_of_const ``ptree_TopLevelDecs``);

(* parsing: top-level parser *)

Theorem INTRO_FLOOKUP:
   (if n ∈ FDOM G.rules then
      pegexec$EV (G.rules ' n) i r eo errs (appf1 tf3 k) fk
    else Looped) =
   (case FLOOKUP G.rules n of
      NONE => Looped
    | SOME x => pegexec$EV x i r eo errs (appf1 tf3 k) fk)
Proof
  SRW_TAC [] [finite_mapTheory.FLOOKUP_DEF]
QED

Theorem option_CASE_FLOOKUP_SIMP:
  option_CASE (FLOOKUP FEMPTY n) f h = f ∧
  option_CASE (FLOOKUP (m |+ (a,b)) n) f h =
  if n = a then h b else option_CASE (FLOOKUP m n) f h
Proof
  rw [] \\ gvs [FLOOKUP_SIMP]
QED

(* add_Dlet only accepts top-level vals whose code does not call functions
   (no_ptr_eq), so the PEG constants are translated with their combinators
   unfolded into pegsym constructors and lambdas *)

Theorem tokeq_eta[local]:
  tokeq t = tok (λx. t = x) mktokLf
Proof
  simp [tokeq_def, FUN_EQ_THM]
QED

val _ = map (cml_auto_trans o REWRITE_RULE [o_DEF, tokeq_eta, tokSymP_def, pnt_def,
                                      pegf_def, seql_def, choicel_def,
                                      peg_linfix_def, FOLDR, OPTION_BIND_THM,
                                      monad_unitbind_assert, IN_INSERT,
                                      NOT_IN_EMPTY])
  [peg_UQConstructorName_def, peg_TypeDec_def, peg_V_def, peg_longV_def,
   peg_EbaseParen_def, peg_StructName_def];

Definition peg_cml_rules_def:
  peg_cml_rules n fk k tf3 errs eo r i =
  case FLOOKUP cmlPEG.rules n of
  | NONE => Looped
  | SOME x => pegexec$EV x i r eo errs (appf1 tf3 k) fk
End

val def = peg_cml_rules_def
  |> RW [cmlPEG_def, oneline OPTION_BIND_def]
  |> SRULE [FUPDATE_LIST, option_CASE_FLOOKUP_SIMP, FOLDL];

val _ = cml_auto_trans def;

val def = cml_parse_nTopLevelDecs_def
  |> SRULE [monad_unitbind_assert, pegresult_bind_def, FUN_EQ_THM,
            pegexecTheory.peg_exec_def, pegexecTheory.coreloop_def, INTRO_FLOOKUP,
            GSYM peg_cml_rules_def]
  |> SRULE [cmlPEG_def];

val _ = cml_auto_trans_pre "cml_parse_ntopleveldecs_pre" def;

Theorem cml_parse_ntopleveldecs_pre_lemma[local]:
  !x. cml_parse_ntopleveldecs_pre x = T
Proof
  rewrite_tac [fetch "-" "cml_parse_ntopleveldecs_pre_def"]
  \\ rpt strip_tac
  \\ qspec_then ‘x’ strip_assume_tac owhile_TopLevelDecs_total
  \\ fs [INTRO_FLOOKUP, GSYM peg_cml_rules_def]
  \\ gvs [cmlPEG_def]
  \\ pop_assum mp_tac
  \\ CONV_TAC (DEPTH_CONV ETA_CONV) \\ fs []
QED

val _ = update_precondition cml_parse_ntopleveldecs_pre_lemma;

val r = cml_auto_trans parse_prog_def;
val _ = null (hyp r) orelse failwith "unproved preconditions";

val _ = ml_translatorLib.ml_prog_update (ml_progLib.close_module NONE);

val _ = (ml_translatorLib.clean_on_exit := true);
