(*
  Translation of all to-CNF encoding functions
*)
Theory sat_encodersProg
Ancestors
  misc set_sep list lispProg boolExpToCnf quantifierExp
  orderEncodingBool numBoolExp numBoolExtended numBoolRange
  unorderedSets toCnfHelper satCnf
  (* for parsing: *) parsing source_values
Libs
  preamble basis

val _ = translation_extends "lispProg";

val _ = HOLFlags.set_bflag (Parse.show_assums, true);

val res = cml_trans ClauseEmpty_def;
val res = cml_trans ClauseLit_def;
val res = cml_trans ClauseOr_def;
val res = cml_trans CnfEmpty_def;
val res = cml_trans CnfClause_def;
val res = cml_trans CnfAnd_def;
val res = cml_trans cnfTheory.var_lit_def;

(* boolExp *)
val res = cml_trans bind_def;
val res = cml_trans get_fresh_name_constFree_def;
val res = cml_trans boolExp_to_constFree_def;
val res = cml_trans constFree_to_cnf_inner_def;
val res = cml_trans negate_literal_def;
val res = cml_trans replace_not_def;
val res = cml_trans replace_or_def;
val res = cml_trans replace_and_def;
val res = cml_trans replace_impl_def;
val res = cml_trans replace_iff_def;
val res = cml_trans rhs_to_cnf_def;
val res = cml_trans append_aux_def;
val res = cml_trans append_def;
val res = cml_trans map_to_cnf_def;
val res = cml_trans constFree_to_cnf_def;
val res = cml_trans boolExp_to_cnf_def;

(* quantifierExp *)
val res = cml_trans bool_to_quant_def;
val res = cml_trans quant_size';
val res = cml_trans pseudoBool_size';
val res = cml_trans replace_name_quant_def;
val res = cml_trans quant_to_boolExp_def;
val res = cml_trans none_of_list_to_quant_def;
val res = cml_trans most_one_to_quant_def;
val res = cml_trans pseudoBool_to_quant_def;

(* orderEncodingBool *)
val res = cml_trans orderBool_size';
val res = cml_trans encode_orderAxiom_def;
val res = cml_trans orderBool_to_pseudoBool_def;

(* numBoolExp *)
val res = cml_trans (REWRITE_RULE [MEMBER_INTRO] add_numVar_to_list_def);
val res = cml_trans (REWRITE_RULE [MEMBER_INTRO] nub_def);
val res = cml_trans create_numVarList_inner_def;
val res = cml_trans create_numVarList_def;
val res = cml_trans get_fresh_boolVar_def;
val res = cml_trans create_numVarMap_inner_def;
val res = cml_trans create_numVarMap_def;

val res = cml_trans vMap_to_orderBool_def;
val res = cml_trans encode_combinations_def;
val res = cml_trans encode_add_def;
val res = cml_trans encode_leq_def;
val res = cml_trans_pre "el_pre" EL;

val el_pre_def = fetch "-" "el_pre_def";

Theorem el_pre:
  ∀ n l.
    n < LENGTH l ⇒
    el_pre n l
Proof
  gs[Once el_pre_def]
  >> Induct
  >- (
    rw[]>>
    pure_rewrite_tac[GSYM LENGTH_NIL]>>
    intLib.ARITH_TAC)
  >> rw[]
  >> rw[Once el_pre_def]
QED

val res = cml_trans_pre "encode_eqconst_pre" encode_eqConst_def; (* side *)

val encode_eqconst_pre_def = fetch "-" "encode_eqconst_pre_def";

Theorem encode_eqconst_pre:
  ∀ n bvs.
    encode_eqconst_pre n bvs
Proof
  gs[Once encode_eqconst_pre_def]
  >> rw[]
  >- gs[]
  >- (irule el_pre
      >> gs[])
  >> irule el_pre
  >> gs[]
QED

val _ = update_precondition encode_eqconst_pre;

val res = cml_trans_pre "encode_leqconst_pre" encode_leqConst_def; (* side *)

val encode_leqconst_pre_def = fetch "-" "encode_leqconst_pre_def";

Theorem encode_leqconst_pre:
  ∀ n bvs.
    encode_leqconst_pre n bvs
Proof
  rw[Once encode_leqconst_pre_def]
  >> irule el_pre >> gs[]
QED

val _ = update_precondition encode_leqconst_pre;

val res = cml_trans numBoolExp_to_orderBool_def;
val res = cml_trans encode_axioms_def;
val res = cml_trans numBool_to_orderBool_def;
val res = cml_trans invert_numVarMap_def;
val res = cml_trans encode_assignment_def;
val res = cml_trans minimal_encode_assignment_def;
val res = cml_trans find_value_def;
val res = cml_trans assignment_to_numVarAssignment_def;
val res = cml_trans minimal_assignment_to_numVarAssignment_def;

(* numBoolExtended *)
val res = cml_trans create_numVarList_numBoolExtended_inner_def;
val res = cml_trans create_numVarList_numBoolExtended_def;
val res = cml_trans numBoolExtended_to_numBoolExp_def;
val res = cml_trans encode_assignment_numBoolExtended_def;
val res = cml_trans assignment_to_numVarAssignment_numBoolExtended_def;

(* numBoolRange *)
val res = cml_trans equation_to_numBoolExtended_def;
val res = cml_trans ranges_to_numBoolExtended_def;
val res = cml_trans numBoolRange_to_numBoolExtended_def;
val res = cml_trans get_highest_max_def;
val res = cml_trans rangeList_to_numVarList_def;
val res = cml_trans encode_assignment_numBoolRange_def;
val res = cml_trans assignment_to_numVarAssignment_numBoolRange_def;

(* unorderedSet *)
val res = cml_trans get_varList_inner_def;
val res = cml_trans get_varList_def;
val res = cml_trans indexedListsTheory.findi_def;
val res = cml_trans encode_constant_def;
val res = cml_trans equation_to_numBoolRange_def;
val res = cml_trans get_setName_def;
val res = cml_trans elementVarAssignment_to_numVarAssignment_inner_def;
val res = cml_trans elementVarAssignment_to_numVarAssignment_def;
val res = cml_trans_pre "get_max_pre" get_max_def;
val res = cml_trans_pre "equation_to_rangelist_inner_pre" equation_to_rangeList_inner_def;
val res = cml_trans_pre "equation_to_rangelist_pre" equation_to_rangeList_def;
val res = cml_trans cnfTheory.satisfies_lit_def;
val res = cml_trans eval_rhs_def;
val res = cml_trans make_assignments_def;
val res = cml_trans constFree_to_assignment_def;
val res = cml_trans boolExp_to_assignment_def;
val res = cml_trans pseudoBool_to_assignment_def;
val res = cml_trans orderBool_to_assignment_def;
val res = cml_trans numBoolExp_to_assignment_def;
val res = cml_trans numBoolExtended_to_assignment_def;
val res = cml_trans numBoolRange_to_assignment_def;
val res = cml_trans_pre "encode_assignment_unorderedset_pre" encode_assignment_unorderedSet_def;
val res = cml_trans oEL_def;
val res = cml_trans numVarAssignment_to_elementVarAssignment_inner_def;
val res = cml_trans numVarAssignment_to_elementVarAssignment_def;
val res = cml_trans_pre "assignment_to_elementvarassignment_pre"
            assignment_to_elementVarAssignment_def;

val res = cml_trans constFree_to_cnf_inner_def;
val res = cml_trans constFree_to_cnf_def;
val res = cml_trans boolExp_to_cnf_def;
val res = cml_trans pseudoBool_to_cnf_def;
val res = cml_trans orderBool_to_cnf_def;
val res = cml_trans numBool_to_cnf_def;
val res = cml_trans numBoolExtended_to_cnf_def;
val res = cml_trans numBoolRange_to_cnf_def;
val res = cml_trans_pre "equation_to_cnf_pre" equation_to_cnf_def;
val res = cml_trans rangeList_ok_def;
val res = cml_trans (exp_rangeList_ok_def |> PURE_REWRITE_RULE [MEMBER_INTRO]);
val res = cml_trans (numVarAssignment_range_ok_def |> PURE_REWRITE_RULE [MEMBER_INTRO]);
val res = cml_trans get_first_non_boolVar_num_def
val res = cml_trans_pre "get_boolvar_list_pre" get_boolVar_list_def
