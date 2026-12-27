(*
  CakeML frontend to the CP encoder: parse a CP s-expression input file
  and run full_encode to produce a PB formula.
*)
Theory cpProg
Ancestors
  basis_ffi pbc pbc_encode pbc_normalise npbc_parseProg
  int_bitwise int_bitwiseExtra ilp ilp_to_pb cp cp_parse cp_enc cp_to_ilp
  cp_to_ilp_prim cp_to_ilp_counting cp_to_ilp_linear cp_to_ilp_array
  cp_to_ilp_extensional cp_to_ilp_logical cp_to_ilp_lexicographical
  cp_to_ilp_channeling cp_to_ilp_misc cp_to_ilp_scheduling cp_to_ilp_sorting
  cp_to_ilp_all
Libs
  preamble basis

val _ = translation_extends"npbc_parseProg";

fun check_pre th = th |> hyp |> null orelse
        failwith ("Unproved precondition in translation thm: " ^
                  (thm_to_string th));

(* HOL *)

val res = cml_trans result_monadTheory.bind_def;
val res = cml_trans integerTheory.INT_MAX;

val res = cml_trans int_not_def;
val res = cml_trans bits_of_num_def;
val res = cml_trans_pre "bits_of_int_pre" bits_of_int_def;

Theorem bits_of_int_pre:
  bits_of_int_pre i ⇔ T
Proof
  EVAL_TAC >>
  intLib.ARITH_TAC
QED

val _ = update_precondition bits_of_int_pre;

val res = cml_trans COUNT_LIST_AUX_def;
val res = cml_trans COUNT_LIST_compute;

val res = cml_trans (nub_def |> REWRITE_RULE [MEMBER_INTRO]);

val res = cml_trans ISL;
val res = cml_trans ISR;
val res = cml_trans_pre "outl_pre" OUTL;
val res = cml_trans_pre "outr_pre" OUTR;

val res = cml_trans MIN_DEF;
val res = cml_trans TAKE_def;
val res = cml_trans indexedListsTheory.MAPi_ACC_def;
val res = cml_trans indexedListsTheory.MAPi_compute;

(* pbc *)

val res = cml_trans b2i_def;
val res = cml_trans negate_def;
val res = cml_trans iSUM_def;

(* pbc_encode*)

(* TODO: DEDUPLICATE, also defined in pbc_normalise *)
val res = cml_trans pbc_encodeTheory.flip_coeffs_def;
val res = cml_trans min_lin_term_def;
val res = cml_trans max_lin_term_def;

(* cp *)
val res = cml_trans bnd_lookup_def;

val _ = register_type``:'a constraint``;

(* cp_parse *)

(* shared list-parsing combinators *)
val res = cml_trans result_monadTheory.result_mmap_def;
val res = cml_trans sexp_list_of_def;

(* generic helpers *)
val res = cml_trans sexp_bnd_def;
val res = cml_trans sexp_bnds_def;

val res = cml_trans sexp_varc_def;
val res = cml_trans sexp_varc_list_def;

val res = cml_trans sexp_int_def;
val res = cml_trans sexp_int_list_def;

val res = cml_trans sexp_lexop_kw_def;
val res = cml_trans sexp_cmpop_kw_def;
val res = cml_trans sexp_lexop_sym_def;
val res = cml_trans sexp_cmpop_sym_def;
val res = cml_trans sexp_reify_cmp_def;
val res = cml_trans sexp_reify_cmp_list_def;

val res = cml_trans_pre "strip_reif_suffix_pre" strip_reif_suffix_def;

Theorem strip_reif_suffix_pre:
  strip_reif_suffix_pre ms ⇔ T
Proof
  EVAL_TAC>>rw[]
QED

val _ = update_precondition strip_reif_suffix_pre;

val res = cml_trans peel_reif_def;

(* primitive *)
val res = cml_trans sexp_prim_unop_def;
val res = cml_trans sexp_prim_binop_def;
val res = cml_trans sexp_unop_body_def;
val res = cml_trans sexp_binop_body_def;
val res = cml_trans sexp_nlop_body_def;
val res = cml_trans sexp_cmpop_body_def;
val res = cml_trans sexp_prim_dispatch_def;

val _ = check_pre res;

(* linear *)
val res = cml_trans sexp_iclin_pairs_def;
val res = cml_trans sexp_iclin_term_def;
val res = cml_trans sexp_linear_dispatch_def;

val _ = check_pre res;

(* lexicographical *)

val res = cml_trans sexp_value_precede_body_def;
val res = cml_trans sexp_seq_precede_chain_body_def;

val res = cml_trans_pre "strip_prefix_pre" strip_prefix_def;

Theorem strip_prefix_pre:
  strip_prefix_pre pre s ⇔ T
Proof
  EVAL_TAC>>rw[]
QED

val _ = update_precondition strip_prefix_pre;

val res = cml_trans sexp_lex_dispatch_def;
val res = cml_trans sexp_lexicographical_dispatch_def;

val _ = check_pre res;

(* extensional (table, negative_table, smart_table, regular) *)
val res = cml_trans sexp_table_entry_def;
val res = cml_trans sexp_table_row_def;
val res = cml_trans sexp_table_rows_def;
val res = cml_trans sexp_table_body_def;
val res = cml_trans sexp_negative_table_body_def;
val res = cml_trans sexp_smart_entry_def;
val res = cml_trans sexp_smart_row_def;
val res = cml_trans sexp_smart_rows_def;
val res = cml_trans sexp_smart_table_body_def;
(* row-builders desugared by the lex/at-most-one smart-table front-ends *)
val res = cml_trans cpTheory.lex_rows_aux_def;
val res = cml_trans cpTheory.lex_smart_rows_def;
val res = cml_trans cpTheory.amo_rows_aux_def;
val res = cml_trans cpTheory.amo_smart_rows_def;
val res = cml_trans sexp_lex_smart_table_body_def;
val res = cml_trans sexp_amo_smart_table_body_def;

val res = cml_trans_pre "sexp_num_pre" sexp_num_def;

Theorem sexp_num_pre:
  sexp_num_pre i ⇔ T
Proof
  EVAL_TAC>>rw[]>>
  intLib.ARITH_TAC
QED

val _ = update_precondition sexp_num_pre;

val res = cml_trans sexp_num_list_def;
val res = cml_trans sexp_reg_edge_def;
val res = cml_trans sexp_reg_edges_def;
val res = cml_trans sexp_reg_trans_def;
val res = cml_trans sexp_regular_body_def;
val res = cml_trans sexp_extensional_dispatch_def;

val _ = check_pre res;

(* array *)
val res = cml_trans sexp_array_ind_def;
val res = cml_trans sexp_varc_rows_def;
val res = cml_trans sexp_array_aggr_def;
val res = cml_trans sexp_element_body_def;
val res = cml_trans sexp_element_2d_body_def;
val res = cml_trans sexp_array_aggr_body_def;
val res = cml_trans sexp_array_dispatch_def;

val _ = check_pre res;

(* counting *)
val res = cml_trans sexp_all_different_body_def;
val res = cml_trans sexp_nvalue_body_def;
val res = cml_trans sexp_count_body_def;
val res = cml_trans sexp_among_body_def;
val res = cml_trans sexp_in_body_def;
val res = cml_trans sexp_at_most_one_body_def;
val res = cml_trans sexp_all_equal_body_def;
val res = cml_trans sexp_all_different_except_body_def;
val res = cml_trans sexp_symmetric_all_different_body_def;
val res = cml_trans sexp_global_cardinality_body_def;
val res = cml_trans sexp_counting_dispatch_def;

val _ = check_pre res;

(* logical *)
val res = cml_trans sexp_logical_cons_def;
val res = cml_trans sexp_logical_body_def;
val res = cml_trans sexp_logical_dispatch_def;

val _ = check_pre res;

(* channeling *)
val res = cml_trans sexp_off_list_def;
val res = cml_trans sexp_inverse_body_def;
val res = cml_trans sexp_channeling_dispatch_def;

val _ = check_pre res;

(* misc *)
val res = cml_trans sexp_circuit_body_def;
val res = cml_trans sexp_int_rows_def;
val res = cml_trans sexp_knapsack_body_def;
val res = cml_trans sexp_misc_dispatch_def;

val _ = check_pre res;

(* scheduling *)
val res = cml_trans sexp_disjunctive_body_def;
val res = cml_trans sexp_disjunctive2d_body_def;
val res = cml_trans sexp_cumulative_body_def;
val res = cml_trans sexp_scheduling_dispatch_def;

val _ = check_pre res;

(* sorting *)
val res = cml_trans sexp_sorted_body_def;
val res = cml_trans sexp_sort_body_def;
val res = cml_trans sexp_argsort_body_def;
val res = cml_trans sexp_sorting_dispatch_def;

val _ = check_pre res;

val res = cml_trans sexp_constraint_dispatch_def;
val res = cml_trans sexp_constraint_def;
val res = cml_trans sexp_constraints_def;
val res = cml_trans sexp_prob_type_def;
val res = cml_trans sorted_fast_lt_aux_def;
val res = cml_trans sorted_fast_lt_def;
val res = cml_trans check_distinct_names_def;
val res = cml_trans sexp_cp_inst_def;
val res = cml_trans parse_cp_inst_def;

val _ = check_pre res;

(* int_bitwiseExtra *)

val res = cml_trans bit_width_def;

(* ilp *)

(* TODO: remove? *)
Theorem int_2_pow_eq:
  (2:int) ** n = &((2:num) ** n)
Proof
  rw[]
QED

val res = cml_trans (min_iterm_def |> PURE_REWRITE_RULE[int_2_pow_eq]);
val res = cml_trans min_ilin_term_def;
val res = cml_trans bits_imply_def;
val res = cml_trans (max_iterm_def |> PURE_REWRITE_RULE[int_2_pow_eq]);
val res = cml_trans max_ilin_term_def;
val res = cml_trans imply_bit_aux_def;
val res = cml_trans imply_bit_def;
val res = cml_trans imply_bits_def;
val res = cml_trans bimply_bits_def;

(* ilp_to_pb *)

val res = cml_trans encode_ivar_def;
val res = cml_trans mul_lin_term_def;
val res = cml_trans encode_iconstraint_one_def;

(* cp_to_ilp *)

val res = cml_trans escape_chars_def;

val res = cml_trans_pre "needs_escaping_pre" needs_escaping_def;

val needs_escaping_pre_def = theorem "needs_escaping_pre_def";

Theorem needs_escaping_pre:
  ∀depth s n l. l ≤ strlen s ⇒ needs_escaping_pre depth s n l
Proof
  ho_match_mp_tac needs_escaping_ind >> rw[]>>
  simp[Once needs_escaping_pre_def]
QED

val res = needs_escaping_pre |> update_precondition;

val res = cml_trans_pre "escape_bad_brackets_pre" escape_bad_brackets_def;

Theorem escape_bad_brackets_pre:
  escape_bad_brackets_pre s
Proof
  EVAL_TAC>>
  irule needs_escaping_pre>>
  gvs[]
QED

val res = escape_bad_brackets_pre |> update_precondition;

val res = cml_trans format_varc_def;
val res = cml_trans format_reif_def;
val res = cml_trans format_annot_def;
val res = cml_trans format_num_list_def;
val res = cml_trans format_int_list_def;
val res = cml_trans format_flag_def;
val res = cml_trans format_var_def;

val res = cml_trans encode_ge_aux_def;
val res = cml_trans encode_eq_aux_def;

(* iconstraint-list eq/ge builders (used by the ArgSort equality flags) *)
val res = cml_trans ilpTheory.bimply_bit_def;
val res = cml_trans encode_ge_def;
val res = cml_trans encode_eq_def;
val res = cml_trans encode_full_eq_def;

val res = cml_trans mk_constraint_ge_def;
val res = cml_trans mk_ge_def;
val res = cml_trans mk_le_def;
val res = cml_trans mk_gt_def;
val res = cml_trans mk_lt_def;

val res = cml_trans split_iclin_term_def;
val res = cml_trans cbimply_var_def;
val res = cml_trans cbimply_var_n_def;
val res = cml_trans cvar_imply_def;

val res = cml_trans mk_name_def;
val res = cml_trans at_least_one_def;
val res = cml_trans cat_least_one_def;
val res = cml_trans at_most_one_def;
val res = cml_trans cat_most_one_def;

val res = cml_trans_pre "intnum_pre" intnum_def;

Theorem intnum_pre:
  intnum_pre i ⇔ T
Proof
  EVAL_TAC>>rw[]>>
  intLib.ARITH_TAC
QED

val _ = update_precondition intnum_pre;

val res = cml_trans numint_def;
val res = cml_trans numset_to_intlist_def;
val res = cml_trans_pre "domlist_pre" domlist_def;

Theorem domlist_pre:
  domlist_pre x y ⇔ T
Proof
  EVAL_TAC>>rw[]>>
  intLib.ARITH_TAC
QED

val _ = update_precondition domlist_pre;

val res = cml_trans union_dom_def;

val res = cml_trans lookup_int_def;
val res = cml_trans insert_int_def;

val res = cml_trans fast_compare_def;
val res = cml_trans varc_compare_def;

val res = cml_trans lookup_ht_def;
val res = cml_trans insert_ht_def;

val res = cml_trans has_ge_def;
val res = cml_trans has_eq_def;

val res = cml_trans fold_cenc_def;

val res = cml_trans add_ge_def;
val res = cml_trans add_eq_def;

val res = cml_trans mk_annotate_def;
val res = cml_trans cencode_ge_def;
val res = cml_trans cencode_eq_def;

val res = cml_trans cencode_full_eq_def;
val res = cml_trans cencode_eq_grid_def;
val res = cml_trans cencode_reif_gen_def;

val res = cml_trans reif_gen_def;
val res = cml_trans gtv_def;
val res = cml_trans ltv_def;
val res = cml_trans nev_def;

val res = cml_trans false_constr_def;
val res = cml_trans cfalse_constr_def;

val res = cml_trans flat_app_def;

val res = cml_trans encode_bitsum_def;
val res = cml_trans cencode_bitsum_def;

val res = cml_trans mk_lin_constraint_ge_aux_def;
val res = cml_trans mk_lin_constraint_ge_def;

val res = cml_trans mk_constraint_one_ge_def;

val res = cml_trans (init_ec_def |> SRULE [mlmapTheory.empty_def, balanced_mapTheory.empty_def]);

val res = cml_trans encode_bvar_eq_def;
val res = cml_trans encode_bvar_lit_def;

val res = cml_trans neiv_def;

val res = cml_trans mk_bounds_def;

val res = cml_trans cp_to_ilpTheory.mk_constraint_ge_bin_def;
val res = cml_trans cp_to_ilpTheory.mk_lbnd_bin_def;
val res = cml_trans cp_to_ilpTheory.mk_ubnd_bin_def;
val res = cml_trans cp_to_ilpTheory.mk_bounds_bin_def;
val res = cml_trans cp_to_ilpTheory.ub_num_def;

val res = cml_trans cp_to_ilpTheory.pos_num_def;
val res = cml_trans cp_to_ilpTheory.varc_bnd_def;
val res = cml_trans cp_to_ilpTheory.arri_def;

val res = cml_trans cp_to_ilpTheory.encode_lex_def;

(* cp_to_ilp_primScript *)

val res = cml_trans cp_to_ilp_primTheory.mk_nge_def;
val res = cml_trans cp_to_ilp_primTheory.mk_nle_def;

val res = cml_trans cp_to_ilp_primTheory.encode_negative_def;
val res = cml_trans cp_to_ilp_primTheory.encode_abs_body_def;

val res = cml_trans cp_to_ilp_primTheory.encode_plus_def;
val res = cml_trans cp_to_ilp_primTheory.cencode_plus_def;

val res = cml_trans cp_to_ilp_primTheory.encode_minus_def;
val res = cml_trans cp_to_ilp_primTheory.cencode_minus_def;

val res = cml_trans cp_to_ilp_primTheory.cencode_negative_def;
val res = cml_trans cp_to_ilp_primTheory.cencode_abs_def;

val res = cml_trans cp_to_ilp_primTheory.cencode_min_def;
val res = cml_trans cp_to_ilp_primTheory.cencode_max_def;

val res = cml_trans cp_to_ilp_primTheory.cmk_eq_def;
val res = cml_trans cp_to_ilp_primTheory.cencode_equal_1_def;
val res = cml_trans cp_to_ilp_primTheory.cencode_equal_2_def;
val res = cml_trans cp_to_ilp_primTheory.cencode_equal_def;

val res = cml_trans cp_to_ilp_primTheory.cencode_not_equal_1_def;
val res = cml_trans cp_to_ilp_primTheory.cencode_not_equal_2_def;
val res = cml_trans cp_to_ilp_primTheory.cencode_not_equal_3_def;
val res = cml_trans cp_to_ilp_primTheory.cencode_not_equal_def;

val res = cml_trans cp_to_ilp_primTheory.cencode_order_cmpops_def;

(* multiply: shared pos_num/varc_bnd kernels + non-linear product encoder *)
val res = cml_trans cp_to_ilp_primTheory.mult_width_def;
val res = cml_trans cp_to_ilp_primTheory.mult_binbit_def;
val res = cml_trans cp_to_ilp_primTheory.mult_prodbit_def;
val res = cml_trans cp_to_ilp_primTheory.mult_bin_term_def;
val res = cml_trans cp_to_ilp_primTheory.mult_prod_term_def;
val res = cml_trans cp_to_ilp_primTheory.mult_varc_row_def;
val res = cml_trans cp_to_ilp_primTheory.mult_mag_rows_def;
val res = cml_trans cp_to_ilp_primTheory.cencode_mult_body_def;
val res = cml_trans cp_to_ilp_primTheory.cencode_mult_def;

(* divide / modulus: reuse the multiply product machinery *)
val res = cml_trans cp_to_ilp_primTheory.cencode_div_body_def;
val res = cml_trans cp_to_ilp_primTheory.cencode_div_def;
val res = cml_trans cp_to_ilp_primTheory.cencode_mod_body_def;
val res = cml_trans cp_to_ilp_primTheory.cencode_mod_def;

val res = cml_trans cp_to_ilp_primTheory.cencode_prim_constr_def;

val _ = check_pre res;

(* cp_to_ilp_counting *)

val res = cml_trans cp_to_ilp_countingTheory.equal_chain_def;
val res = cml_trans cp_to_ilp_countingTheory.cencode_all_equal_def;

val res = cml_trans cp_to_ilp_countingTheory.check_neqs_def;
val res = cml_trans cp_to_ilp_countingTheory.cencode_all_different_except_aux_def;
val res = cml_trans cp_to_ilp_countingTheory.cencode_all_different_except_def;
val res = cml_trans cp_to_ilp_countingTheory.cencode_all_different_def;

val res = cml_trans cp_to_ilp_countingTheory.cmk_bounds_def;
val res = cml_trans cp_to_ilp_countingTheory.cmk_bounds_all_def;
val res = cml_trans cp_to_ilp_countingTheory.cencode_symmetric_all_different_aux_def;
val res = cml_trans cp_to_ilp_countingTheory.cencode_symmetric_all_different_def;

val res = cml_trans cp_to_ilp_countingTheory.elm_def;
val res = cml_trans cp_to_ilp_countingTheory.cencode_some_eq_def;

val res = cml_trans cp_to_ilp_countingTheory.cencode_n_value_def;

val res = cml_trans cp_to_ilp_countingTheory.eqi_def;
val res = cml_trans cp_to_ilp_countingTheory.cencode_count_aux_def;
val res = cml_trans cp_to_ilp_countingTheory.cencode_count_def;

val res = cml_trans cp_to_ilp_countingTheory.cencode_among_aux_def;
val res = cml_trans cp_to_ilp_countingTheory.cencode_among_def;

val res = cml_trans cp_to_ilp_countingTheory.cencode_gcc_counts_def;
val res = cml_trans cp_to_ilp_countingTheory.cencode_global_cardinality_aux_def;
val res = cml_trans cp_to_ilp_countingTheory.cencode_global_cardinality_def;

Definition mk_outr_def:
  (mk_outr [] = []) ∧
  (mk_outr (x::xs) =
    (case x of INR y => y::mk_outr xs | _ => mk_outr xs))
End

Theorem EVERY_ISR_mk_outr:
  ∀ls. EVERY ISR ls ⇒
  MAP OUTR ls = mk_outr ls
Proof
  Induct>>rw[mk_outr_def]>>
  TOP_CASE_TAC>>gvs[]
QED

Theorem split_varc_in_list_eq:
  split_varc_in_list Xs =
   let (Xsc,Xsv) = PARTITION ISR Xs in (REVERSE Xsv,mk_outr Xsc)
Proof
  rw[split_varc_in_list_def]>>pairarg_tac>>rw[]>>
  irule EVERY_ISR_mk_outr>>
  drule PARTITION_FILTER >>
  rw[EVERY_FILTER]
QED

val res = cml_trans PART_DEF;
val res = cml_trans PARTITION_DEF;
val res = cml_trans mk_outr_def;
val res = cml_trans split_varc_in_list_eq;

val res = cml_trans cp_to_ilp_countingTheory.cencode_in_def;
val res = cml_trans cp_to_ilp_countingTheory.cencode_at_most_one_def;

val res = cml_trans cp_to_ilp_countingTheory.cencode_counting_constr_def;

val _ = check_pre res;

(* cp_to_ilp_linear *)

val res = cml_trans cp_to_ilp_linearTheory.mk_lin_ge_def;
val res = cml_trans cp_to_ilp_linearTheory.mk_lin_le_def;
val res = cml_trans cp_to_ilp_linearTheory.mk_lin_gt_def;
val res = cml_trans cp_to_ilp_linearTheory.mk_lin_lt_def;

val res = cml_trans cp_to_ilp_linearTheory.cmk_lin_eq_def;

val res = cml_trans cp_to_ilp_linearTheory.cencode_lin_equal_1_def;
val res = cml_trans cp_to_ilp_linearTheory.cencode_lin_equal_2_def;

val res = cml_trans cp_to_ilp_linearTheory.cencode_lin_not_equal_1_def;
val res = cml_trans cp_to_ilp_linearTheory.cencode_lin_not_equal_2_def;
val res = cml_trans cp_to_ilp_linearTheory.cencode_lin_not_equal_3_def;

val res = cml_trans cp_to_ilp_linearTheory.encode_lin_lex_def;

val res = cml_trans cp_to_ilp_linearTheory.cencode_lin_equal_def;
val res = cml_trans cp_to_ilp_linearTheory.cencode_lin_not_equal_def;
val res = cml_trans cp_to_ilp_linearTheory.cencode_lin_order_cmpops_def;

val res = cml_trans cp_to_ilp_linearTheory.cencode_linear_constr_def;

val _ = check_pre res;

(* cp_to_ilp_array *)

val res = cml_trans cp_to_ilp_arrayTheory.encode_proper_index_def;
val res = cml_trans cp_to_ilp_arrayTheory.cencode_proper_index_def;

val res = cml_trans cp_to_ilp_arrayTheory.encode_element_aux_def;
val res = cml_trans cp_to_ilp_arrayTheory.cencode_element_aux_def;
val res = cml_trans cp_to_ilp_arrayTheory.cencode_element_def;

val res = cml_trans cp_to_ilp_arrayTheory.encode_element2d_aux_def;
val res = cml_trans cp_to_ilp_arrayTheory.cencode_element2d_aux_def;

val res = cml_trans_pre "cencode_element2d_pre" cp_to_ilp_arrayTheory.cencode_element2d_def;

Theorem cencode_element2d_pre:
  cencode_element2d_pre a b c d e f g ⇔ T
Proof
  EVAL_TAC>>rw[]>>
  Cases_on`b`>>fs[]
QED

val _ = update_precondition cencode_element2d_pre;

val res = cml_trans cp_to_ilp_arrayTheory.cencode_array_max_def;
val res = cml_trans cp_to_ilp_arrayTheory.cencode_array_min_def;

val res = cml_trans cp_to_ilp_arrayTheory.cencode_array_constr_def;

val _ = check_pre res;

(* cp_to_ilp_extensional *)

val res = cml_trans cp_to_ilp_extensionalTheory.filter_match_def;
val res = cml_trans cp_to_ilp_extensionalTheory.cencode_tuple_eq_def;
val res = cml_trans cp_to_ilp_extensionalTheory.ctable_al1_def;
val res = cml_trans cp_to_ilp_extensionalTheory.cencode_full_eqs_def;
val res = cml_trans cp_to_ilp_extensionalTheory.creify_tuple_eq_def;
val res = cml_trans cp_to_ilp_extensionalTheory.creify_tuple_eqs_def;
val res = cml_trans cp_to_ilp_extensionalTheory.cencode_table_def;

(* negative_table *)
val res = cml_trans cp_to_ilp_extensionalTheory.cencode_neg_tuple_def;
val res = cml_trans cp_to_ilp_extensionalTheory.cencode_negative_table_def;

(* smart_table *)
val res = cml_trans cp_to_ilp_extensionalTheory.smart_entry_lit_def;
val res = cml_trans cp_to_ilp_extensionalTheory.cencode_smart_entry_def;
val res = cml_trans cp_to_ilp_extensionalTheory.cencode_smart_row_def;
val res = cml_trans cp_to_ilp_extensionalTheory.cencode_smart_table_def;

(* regular *)

(* the translated EL precondition holds for any in-bounds index *)
Theorem el_pre_imp[local]:
  ∀xs n. n < LENGTH xs ⇒ el_pre n xs
Proof
  Induct>>rw[Once npbc_arrayProgTheory.el_pre_def]
QED

val res = cml_trans_pre "nfa_edges_pre" cpTheory.nfa_edges_def;

Theorem nfa_edges_pre:
  nfa_edges_pre trans q ⇔ T
Proof
  rw[fetch "-" "nfa_edges_pre_def"]>>metis_tac[el_pre_imp]
QED

val _ = update_precondition nfa_edges_pre;

val res = cml_trans cp_to_ilp_extensionalTheory.reg_state_def;
val res = cml_trans cp_to_ilp_extensionalTheory.state_idx_row;
val res = cml_trans cp_to_ilp_extensionalTheory.state_idx_def;
val res = cml_trans cp_to_ilp_extensionalTheory.start_state_def;
val res = cml_trans cp_to_ilp_extensionalTheory.accept_state_def;
val res = cml_trans cp_to_ilp_extensionalTheory.reg_targets_def;
val res = cml_trans cp_to_ilp_extensionalTheory.reg_frame_def;
val res = cml_trans cp_to_ilp_extensionalTheory.reg_trans_def;
val res = cml_trans cp_to_ilp_extensionalTheory.reg_eq_pairs_def;
val res = cml_trans cp_to_ilp_extensionalTheory.cencode_regular_def;
val res = cml_trans cp_to_ilp_extensionalTheory.cencode_extensional_constr_def;

val _ = check_pre res;

(* cp_to_ilp_logical *)

val res = cml_trans cp_to_ilp_logicalTheory.encode_and_aux_def;
val res = cml_trans cp_to_ilp_logicalTheory.cencode_and_aux_def;
val res = cml_trans cp_to_ilp_logicalTheory.cencode_and_def;

val res = cml_trans cp_to_ilp_logicalTheory.encode_or_aux_def;
val res = cml_trans cp_to_ilp_logicalTheory.cencode_or_aux_def;
val res = cml_trans cp_to_ilp_logicalTheory.cencode_or_def;

val res = cml_trans cp_to_ilp_logicalTheory.encode_xor_def;
val res = cml_trans cp_to_ilp_logicalTheory.cencode_parity_aux_def;
val res = cml_trans cp_to_ilp_logicalTheory.cencode_parity_def;

val res = cml_trans cp_to_ilp_logicalTheory.cencode_logical_constr_def;

val _ = check_pre res;

(* cp_to_ilp_lexicographical *)

val res = cml_trans cp_to_ilp_lexicographicalTheory.pref_eq_def;
val res = cml_trans cp_to_ilp_lexicographicalTheory.dec_at_def;
val res = cml_trans cp_to_ilp_lexicographicalTheory.inc_at_def;

val _ = ml_translatorLib.use_sub_check true;

val res = cml_trans cp_to_ilp_lexicographicalTheory.pref_imp_pref_def;
val res = cml_trans cp_to_ilp_lexicographicalTheory.pref_imp_eq_def;
val res = cml_trans cp_to_ilp_lexicographicalTheory.dec_imp_pref_def;
val res = cml_trans cp_to_ilp_lexicographicalTheory.inc_imp_pref_def;
val res = cml_trans cp_to_ilp_lexicographicalTheory.dec_imp_gt_def;
val res = cml_trans cp_to_ilp_lexicographicalTheory.inc_imp_lt_def;
val res = cml_trans cp_to_ilp_lexicographicalTheory.mk_lex_gte_al1_def;
val res = cml_trans cp_to_ilp_lexicographicalTheory.lex_gte_def;
val res = cml_trans cp_to_ilp_lexicographicalTheory.mk_lex_lte_al1_def;
val res = cml_trans cp_to_ilp_lexicographicalTheory.lex_lte_def;
val res = cml_trans cp_to_ilp_lexicographicalTheory.cencode_lex_gte_def;
val res = cml_trans cp_to_ilp_lexicographicalTheory.cencode_lex_lte_def;
val res = cml_trans cp_to_ilp_lexicographicalTheory.cencode_lex_def;

(* shared proof-only-natural kernel + value/seq precede
   (pos_num, varc_bnd translated earlier, for multiply) *)
val res = cml_trans cp_to_ilp_lexicographicalTheory.vp_posbit_def;
val res = cml_trans cp_to_ilp_lexicographicalTheory.vp_ge_flag_def;
val res = cml_trans cp_to_ilp_lexicographicalTheory.vp_width_def;
val res = cml_trans cp_to_ilp_lexicographicalTheory.vp_pos_num_def;
val res = cml_trans cp_to_ilp_lexicographicalTheory.vp_geq_term_def;
val res = cml_trans cp_to_ilp_lexicographicalTheory.vp_diff_term_def;
val res = cml_trans cp_to_ilp_lexicographicalTheory.vp_ge_defs_def;
val res = cml_trans cp_to_ilp_lexicographicalTheory.vp_ub_pins_def;
val res = cml_trans cp_to_ilp_lexicographicalTheory.vp_ex_pins_def;
val res = cml_trans cp_to_ilp_lexicographicalTheory.vp_value_block_def;
val res = cml_trans cp_to_ilp_lexicographicalTheory.vp_precede_blocks_def;
val res = cml_trans cp_to_ilp_lexicographicalTheory.vp_blocks_def;
val res = cml_trans cp_to_ilp_lexicographicalTheory.cencode_value_precede_def;
val res = cml_trans_pre "vp_seq_m_pre" cp_to_ilp_lexicographicalTheory.vp_seq_m_def;

Theorem vp_seq_m_pre[local]:
  vp_seq_m_pre bnd Xs ⇔ T
Proof
  rw[fetch "-" "vp_seq_m_pre_def"]>>intLib.ARITH_TAC
QED
val _ = update_precondition vp_seq_m_pre;

val res = cml_trans cp_to_ilp_lexicographicalTheory.vp_clamp_def;
val res = cml_trans cp_to_ilp_lexicographicalTheory.cencode_seq_precede_chain_def;

val res = cml_trans cp_to_ilp_lexicographicalTheory.cencode_lexicographical_constr_def;

val _ = ml_translatorLib.use_sub_check false;

val _ = check_pre res;

(* cp_to_ilp_channeling *)

val res = cml_trans cp_to_ilp_channelingTheory.encode_inverse_aux_def;
val res = cml_trans cp_to_ilp_channelingTheory.cencode_inverse_def;

val res = cml_trans cp_to_ilp_channelingTheory.cencode_channeling_constr_def;

val _ = check_pre res;

(* cp_to_ilp_misc *)

val res = cml_trans_pre "cencode_circuit_pos_pre" cp_to_ilp_miscTheory.cencode_circuit_pos_def;

Theorem cencode_circuit_pos_pre[local]:
  cencode_circuit_pos_pre bnd Xs nm ⇔ 1 ≤ LENGTH Xs
Proof
  rw[fetch "-" "cencode_circuit_pos_pre_def"]>>gvs[]
QED

val _ = update_precondition cencode_circuit_pos_pre;

val res = cml_trans_pre "cencode_circuit_aux_pre" cp_to_ilp_miscTheory.cencode_circuit_aux_def;

Theorem cencode_circuit_aux_pre[local]:
  cencode_circuit_aux_pre bnd Xs nm ⇔ 1 ≤ LENGTH Xs
Proof
  rw[fetch "-" "cencode_circuit_aux_pre_def"]>>gvs[]
QED

val _ = update_precondition cencode_circuit_aux_pre;

val res = cml_trans_pre "cencode_circuit_pre" cp_to_ilp_miscTheory.cencode_circuit_def;

Theorem cencode_circuit_pre:
  cencode_circuit_pre bnd Xs nm ec ⇔ T
Proof
  rw[fetch "-" "cencode_circuit_pre_def"]>>gvs[]>>Cases_on ‘Xs’>>gvs[]
QED

val _ = update_precondition cencode_circuit_pre;

val res = cml_trans cp_to_ilp_miscTheory.cencode_knapsack1_def;
val res = cml_trans cp_to_ilp_miscTheory.cencode_knapsack_def;

val res = cml_trans cp_to_ilp_miscTheory.cencode_misc_constr_def;

val _ = check_pre res;

(* cp_to_ilp_scheduling *)
val res = cml_trans cp_to_ilp_schedulingTheory.disj_before_def;
val res = cml_trans cp_to_ilp_schedulingTheory.disj_zero_def;
val res = cml_trans cp_to_ilp_schedulingTheory.zsize_inactive_def;
val res = cml_trans cp_to_ilp_schedulingTheory.zsize_lit_def;
val res = cml_trans cp_to_ilp_schedulingTheory.mk_before_links_def;
val res = cml_trans cp_to_ilp_schedulingTheory.mk_zero_links_def;
val res = cml_trans cp_to_ilp_schedulingTheory.mk_sep_clauses_def;
val res = cml_trans cp_to_ilp_schedulingTheory.cencode_disjunctive_def;
val res = cml_trans cp_to_ilp_schedulingTheory.cencode_disjunctive2d_def;

(* cumulative *)
val res = cml_trans cp_to_ilp_schedulingTheory.cumul_before_def;
val res = cml_trans cp_to_ilp_schedulingTheory.cumul_after_def;
val res = cml_trans cp_to_ilp_schedulingTheory.cumul_active_def;
val res = cml_trans cp_to_ilp_schedulingTheory.cumul_cbit_def;
val res = cml_trans_pre "cumul_ub_num_pre" cp_to_ilp_schedulingTheory.cumul_ub_num_def;

Theorem cumul_ub_num_pre[local]:
  cumul_ub_num_pre a b c d ⇔ T
Proof
  rw[fetch "-" "cumul_ub_num_pre_def"]>>rw[]>>intLib.ARITH_TAC
QED
val _ = update_precondition cumul_ub_num_pre;

val res = cml_trans cp_to_ilp_schedulingTheory.cumul_contrib_ge_def;
val res = cml_trans cp_to_ilp_schedulingTheory.cumul_contrib_le_def;
val res = cml_trans cp_to_ilp_schedulingTheory.cumul_contrib_le0_def;
val res = cml_trans cp_to_ilp_schedulingTheory.mk_cumul_active_def;
val res = cml_trans cp_to_ilp_schedulingTheory.task_lo_def;
val res = cml_trans cp_to_ilp_schedulingTheory.task_hi_def;
val res = cml_trans cp_to_ilp_schedulingTheory.cumul_covers_def;
val res = cml_trans_pre "cumul_ts_task_pre" cp_to_ilp_schedulingTheory.cumul_ts_task_def;

Theorem cumul_ts_task_pre[local]:
  cumul_ts_task_pre a b c ⇔ T
Proof
  rw[fetch "-" "cumul_ts_task_pre_def"]>>intLib.ARITH_TAC
QED
val _ = update_precondition cumul_ts_task_pre;

val res = cml_trans cp_to_ilp_schedulingTheory.cumul_times_def;
val res = cml_trans cp_to_ilp_schedulingTheory.mk_cumul_contrib_def;
val res = cml_trans cp_to_ilp_schedulingTheory.cumul_nonneg_def;
val res = cml_trans cp_to_ilp_schedulingTheory.cumul_cap_line_def;
val res = cml_trans cp_to_ilp_schedulingTheory.cencode_cumulative_def;

val res = cml_trans cp_to_ilp_schedulingTheory.cencode_scheduling_constr_def;

val _ = check_pre res;

(* cp_to_ilp_sorting *)
val res = cml_trans cp_to_ilp_sortingTheory.sort_chain_def;
val res = cml_trans cp_to_ilp_sortingTheory.cencode_sorted_def;

(* Sort core.  sort_width/sort_guard are translated via their value-preserving,
   subtraction-free alt forms (sort_width_alt/sort_guard_alt) so the truncated
   subtractions (n-1, w-LENGTH...) don't carry preconditions through the encoder. *)
val res = cml_trans cp_to_ilp_sortingTheory.sort_bf_def;
val res = cml_trans cp_to_ilp_sortingTheory.sort_posbit_def;
val res = cml_trans cp_to_ilp_sortingTheory.sort_width_alt;
val res = cml_trans cp_to_ilp_sortingTheory.sort_pos_num_def;
val res = cml_trans cp_to_ilp_sortingTheory.sort_before_sum_def;
val res = cml_trans cp_to_ilp_sortingTheory.sort_chain_le_def;
val res = cml_trans cp_to_ilp_sortingTheory.sort_bf_lines_def;
val res = cml_trans cp_to_ilp_sortingTheory.sort_rank_lines_def;
val res = cml_trans cp_to_ilp_sortingTheory.nth_bit_def;
val res = cml_trans cp_to_ilp_sortingTheory.sort_guard_alt;
val res = cml_trans cp_to_ilp_sortingTheory.sort_chan_lines_def;
val res = cml_trans cp_to_ilp_sortingTheory.cencode_sort_def;

(* ArgSort *)
val res = cml_trans cp_to_ilp_sortingTheory.argsort_ybit_def;
val res = cml_trans cp_to_ilp_sortingTheory.argsort_ysgn_def;
val res = cml_trans cp_to_ilp_sortingTheory.argsort_yge_def;
val res = cml_trans cp_to_ilp_sortingTheory.argsort_y_num_def;
val res = cml_trans cp_to_ilp_sortingTheory.argsort_width_def;
val res = cml_trans cp_to_ilp_sortingTheory.lin_ge_varc_def;
val res = cml_trans cp_to_ilp_sortingTheory.lin_le_varc_def;
val res = cml_trans cp_to_ilp_sortingTheory.lin_ge_lin_def;
val res = cml_trans cp_to_ilp_sortingTheory.lin_ge_const_def;
val res = cml_trans cp_to_ilp_sortingTheory.lin_le_const_def;
val res = cml_trans cp_to_ilp_sortingTheory.cwrap_def;
val res = cml_trans cp_to_ilp_sortingTheory.argsort_chain_le_alt;
val res = cml_trans cp_to_ilp_sortingTheory.argsort_pos_chan_def;
val res = cml_trans cp_to_ilp_sortingTheory.argsort_p_range_def;
val res = cml_trans cp_to_ilp_sortingTheory.argsort_eq_flags_def;
val res = cml_trans cp_to_ilp_sortingTheory.argsort_perm_def;
val res = cml_trans cp_to_ilp_sortingTheory.argsort_valchan_def;
val res = cml_trans cp_to_ilp_sortingTheory.argsort_rankchan_def;
val res = cml_trans cp_to_ilp_sortingTheory.adj_pairs_def;
val res = cml_trans cp_to_ilp_sortingTheory.argsort_tiebreak_alt;
val res = cml_trans cp_to_ilp_sortingTheory.cencode_argsort_def;

val res = cml_trans cp_to_ilp_sortingTheory.cencode_sorting_constr_def;

val _ = check_pre res;

(* cp_to_ilp_all *)

val res = cml_trans cencode_constraint_def;

val _ = check_pre res;

val res = cml_trans cencode_constraints_def;

(* cp_encScript *)

val res = cml_trans cencode_bound_var_def;
val res = cml_trans cencode_bound_all_def;

val res = cml_trans mk_bnd_map_def;
val res = cml_trans map_bnd_lookup_def;

val res = cml_trans cp_encTheory.encode_def;
val res = cml_trans encode_nivar_def;
val res = cml_trans proj_ivar_def;
val res = cml_trans encode_prob_type_def;
val res = cml_trans format_string_def;
val res = cml_trans annot_list_def;
val res = cml_trans full_encode_def;
val res = cml_trans conv_concl_def;

(* CF CakeML setup *)
Overload "cp_inst_TYPE" = ``
  PAIR_TYPE (LIST_TYPE (PAIR_TYPE vomap_TYPE (PAIR_TYPE INT INT)))
     (PAIR_TYPE
        (LIST_TYPE (PAIR_TYPE vomap_TYPE (CP_CONSTRAINT_TYPE vomap_TYPE)))
        (CP_PROB_TYPE_TYPE vomap_TYPE)) ``

Definition get_cp_inst_def:
  get_cp_inst fs f =
  case file_content fs f of
    SOME s =>
    (case parse_cp_inst (implode s) of
      INL _ => NONE
    | INR inst => SOME inst)
  | NONE => NONE
End

(* Read an input file and parse into a cp_inst. *)
Quote add_cakeml:
  fun parse_cp_file f =
    case
      TextIO.inputAllFrom (Some f)
    of
      None => Inl (notfound_string f)
    | Some l => parse_cp_inst l
End

Theorem parse_cp_file_spec:
  STRING_TYPE f fv ∧
  validArg f ∧
  hasFreeFD fs
  ⇒
  app (p:'ffi ffi_proj) ^(fetch_v"parse_cp_file"(get_ml_prog_state()))
    [fv]
    (STDIO fs)
    (POSTv v.
    STDIO fs *
    & ∃res.
       SUM_TYPE STRING_TYPE cp_inst_TYPE res v ∧
       case res of
        INL err =>
          get_cp_inst fs f = NONE
      | INR inst =>
          get_cp_inst fs f = SOME inst)
Proof
  rw[]>>
  xcf"parse_cp_file"(get_ml_prog_state())>>
  reverse (Cases_on `STD_streams fs`)
  >- (fs [TextIOProofTheory.STDIO_def] \\ xpull) >>
  reverse (Cases_on`consistentFS fs`)
  >- (fs [STDIO_def,IOFS_def,wfFS_def,consistentFS_def] \\ xpull \\ metis_tac[]) >>
  xlet_autop>>
  xlet `POSTv sv.
             &OPTION_TYPE vomap_TYPE
               (OPTION_BIND (file_content fs f) (SOME ∘ implode)) sv *
             STDIO fs`
  >- (
    xapp_spec inputAllFrom_SOME_spec>>
    fs[OPTION_TYPE_def,FILENAME_def,validArg_def])>>
  Cases_on`file_content fs f`>>
  gvs[OPTION_TYPE_def]>>
  xmatch
  >- (
    xlet_autop>>
    xcon>>xsimpl>>
    qexists_tac`INL (notfound_string f)`>>
    simp[SUM_TYPE_def,get_cp_inst_def]>>
    gvs[file_content_def,inFS_fname_def,AllCaseEqs()]>>
    gvs[consistentFS_def]>>
    metis_tac[ALOOKUP_NONE])>>
  xapp>>
  xsimpl>>
  first_x_assum $ irule_at Any>>
  rw[]>>
  first_x_assum $ irule_at Any>>
  simp[get_cp_inst_def]>>
  TOP_CASE_TAC>>simp[]
QED

Quote add_cakeml:
  fun parse_and_enc f =
  case parse_cp_file f of
    Inl err => Inl err
  | Inr inst => Inr (snd (snd inst), full_encode inst)
End

Theorem parse_and_enc_spec:
  STRING_TYPE f fv ∧
  validArg f ∧
  hasFreeFD fs
  ⇒
  app (p:'ffi ffi_proj) ^(fetch_v"parse_and_enc"(get_ml_prog_state()))
    [fv]
    (STDIO fs)
    (POSTv v.
    STDIO fs *
    & ∃res.
       SUM_TYPE STRING_TYPE
         (PAIR_TYPE (CP_PROB_TYPE_TYPE STRING_TYPE)
         annot_prob_TYPE) res v ∧
       case res of
        INL err =>
          get_cp_inst fs f = NONE
      | INR (cpobj,prob) =>
          ∃inst.
          get_cp_inst fs f = SOME inst ∧
          SND (SND inst) = cpobj ∧
          full_encode inst = prob)
Proof
  rw[]>>
  xcf"parse_and_enc"(get_ml_prog_state())>>
  xlet_autop>>
  Cases_on`res`>>gvs[SUM_TYPE_def]>>
  xmatch
  >- (
    xcon>>xsimpl>>
    simp[AllCasePreds(),PULL_EXISTS,SUM_TYPE_def]>>
    metis_tac[])>>
  rpt xlet_autop>>
  xcon>>xsimpl>>
  simp[AllCasePreds(),PULL_EXISTS,SUM_TYPE_def,PAIR_TYPE_def]
QED

Definition cp_no_concl_str_def:
  cp_no_concl_str = «s NO CONCLUSION\n»
End

Definition cp_sat_str_def:
  cp_sat_str = «s VERIFIED SATISFIABLE\n»
End

Definition cp_unsat_str_def:
  cp_unsat_str = «s VERIFIED UNSATISFIABLE\n»
End

Definition cp_bound_str_def:
  cp_bound_str lbi ubi =
  concat [
    «s VERIFIED BOUNDS »;
    (case lbi of NONE => «-INF» | SOME l => mlint$toString (l:int));
    « <= OBJ <= »;
    (case ubi of NONE => «+INF» | SOME u => mlint$toString (u:int));
    «\n»]
End

Definition cp_enum_str_def:
  cp_enum_str (n:num) b =
    if b
    then
      «s VERIFIED COMPLETE ENUMERATION OF » ^ toString n ^ « SOLUTIONS\n»
    else
      «s VERIFIED PARTIAL ENUMERATION OF » ^ toString n ^ « SOLUTIONS\n»
End

Definition print_cp_concl_str_def:
  (print_cp_concl_str NoConcl = cp_no_concl_str) ∧
  (print_cp_concl_str DSat = cp_sat_str) ∧
  (print_cp_concl_str DUnsat = cp_unsat_str) ∧
  (print_cp_concl_str (OBounds lbi ubi) = cp_bound_str lbi ubi) ∧
  (print_cp_concl_str (EEnum n complete) = cp_enum_str n complete)
End

val res = cml_trans cp_sat_str_def;
val res = cml_trans cp_unsat_str_def;
val res = cml_trans cp_bound_str_def;
val res = cml_trans cp_no_concl_str_def;
val res = cml_trans cp_enum_str_def;
val res = cml_trans print_cp_concl_str_def;

Definition map_concl_to_string_def:
  (map_concl_to_string cpobj (INL s) = (INL s)) ∧
  (map_concl_to_string cpobj (INR (out,bnd,c)) =
    case conv_concl cpobj c of
      NONE => INL («invalid conclusion type for CP problem\n»)
    | SOME concl => INR (print_cp_concl_str concl))
End

val res = cml_trans map_concl_to_string_def;

Definition check_unsat_2_sem_def:
  check_unsat_2_sem fs f out ⇔
  (out ≠ «» ⇒
  ∃inst c.
    get_cp_inst fs f = SOME inst ∧
    out = print_cp_concl_str c ∧
    cp_inst_sem_concl inst c)
End

Quote add_cakeml:
  fun check_unsat_2 f1 f2 =
  case parse_and_enc f1 of
    Inl err => TextIO.output TextIO.stdErr err
  | Inr (inst,prob) =>
    let
      val prob = strip_annot_prob prob
      val probt = default_prob in
      (case
        map_concl_to_string inst
          (check_unsat_top_norm False prob probt f2) of
        Inl err => TextIO.output TextIO.stdErr err
      | Inr s => TextIO.print s)
    end
End

Theorem check_unsat_2_spec:
  STRING_TYPE f1 f1v ∧ validArg f1 ∧
  STRING_TYPE f2 f2v ∧ validArg f2 ∧
  hasFreeFD fs
  ⇒
  app (p:'ffi ffi_proj) ^(fetch_v"check_unsat_2"(get_ml_prog_state()))
    [f1v; f2v]
    (STDIO fs)
    (POSTv uv. &UNIT_TYPE () uv *
    SEP_EXISTS out err.
      STDIO (add_stdout (add_stderr fs err) out) *
      &(check_unsat_2_sem fs f1 out))
Proof
  rw[check_unsat_2_sem_def]>>
  xcf "check_unsat_2" (get_ml_prog_state ())>>
  reverse (Cases_on `STD_streams fs`) >- (fs [TextIOProofTheory.STDIO_def] \\ xpull) >>
  xlet_autop>>
  Cases_on`res`>>fs[SUM_TYPE_def]
  >- (
    xmatch>>
    xapp_spec output_stderr_spec \\ xsimpl>>
    asm_exists_tac>>xsimpl>>
    qexists_tac`emp`>>xsimpl>>
    qexists_tac`fs`>>xsimpl>>
    rw[]>>
    qexists_tac`x`>>xsimpl>>rw[]>>
    fs[STD_streams_add_stderr, STD_streams_stdout,add_stdo_nil]>>
    xsimpl)>>
  Cases_on`y`>>fs[PAIR_TYPE_def]>>
  xmatch>>
  xlet_autop>>
  assume_tac npbc_parseProgTheory.default_prob_v_thm>>
  xlet`POSTv v.
    STDIO fs *
    &prob_TYPE default_prob v`
  >-
    (xvar>>xsimpl)>>
  xlet`POSTv v. STDIO fs * &BOOL F v`
  >-
    (xcon>>xsimpl)>>
  drule npbc_parseProgTheory.check_unsat_top_norm_spec>>
  qpat_x_assum`prob_TYPE (strip_annot_prob _) _`assume_tac>>
  disch_then drule>>
  qpat_x_assum`prob_TYPE default_prob _`assume_tac>>
  disch_then drule>>
  strip_tac>>
  xlet_auto
  >- (
    xsimpl>>
    fs[validArg_def]>>
    metis_tac[])>>
  xlet_autop>>
  every_case_tac>>gvs[SUM_TYPE_def]
  >- (
    fs[map_concl_to_string_def,SUM_TYPE_def]>>
    xmatch>>
    xapp_spec output_stderr_spec \\ xsimpl>>
    asm_exists_tac>>xsimpl>>
    qexists_tac`emp`>>xsimpl>>
    qexists_tac`fs`>>xsimpl>>
    rw[]>>
    qexists_tac`«»`>>
    rename1`add_stderr _ err`>>
    qexists_tac`err`>>xsimpl>>rw[]>>
    fs[STD_streams_add_stderr, STD_streams_stdout,add_stdo_nil]>>
    xsimpl)>>
  fs[map_concl_to_string_def]>>
  every_case_tac>>fs[SUM_TYPE_def]>>xmatch
  >- (
    xapp_spec output_stderr_spec \\ xsimpl>>
    asm_exists_tac>>xsimpl>>
    qexists_tac`emp`>>xsimpl>>
    qexists_tac`fs`>>xsimpl>>
    rw[]>>
    qexists_tac`«»`>>
    rename1`add_stderr _ err`>>
    qexists_tac`err`>>xsimpl>>rw[]>>
    fs[STD_streams_add_stderr, STD_streams_stdout,add_stdo_nil]>>
    xsimpl)
  >- (
    xapp>>xsimpl>>
    asm_exists_tac>>simp[]>>
    qexists_tac`emp`>>qexists_tac`fs`>>xsimpl>>
    rw[]>>
    qexists_tac`print_cp_concl_str x`>>simp[]>>
    qexists_tac`«»`>>
    reverse CONJ_TAC >- (
      rw[]>>simp[STD_streams_stderr,add_stdo_nil]>>
      xsimpl)>>
    rw[]>>
    qexists_tac`x`>>simp[]>>
    `∃bnd cs pty. inst = (bnd,cs,pty)` by metis_tac[PAIR]>>
    gvs[]>>
    irule full_encode_sem_concl>>
    gvs[get_cp_inst_def,AllCaseEqs()]>>
    CONJ_TAC >- (
      metis_tac[parse_cp_inst_distinct])>>
    first_x_assum $ irule_at Any>>
    `∃pres obj pbf.
     full_encode (bnd,cs,pty) = (pres,obj,pbf)` by
      metis_tac[PAIR]>>
    gvs[pb_parseTheory.strip_annot_prob_def])
QED

(* Emit just the PB encoding on stdout. *)
Definition check_unsat_1_sem_def:
  check_unsat_1_sem fs f1 out ⇔
  case get_cp_inst fs f1 of
    NONE => out = «»
  | SOME inst =>
    out = concat (print_annot_prob (full_encode inst))
End

Quote add_cakeml:
  fun check_unsat_1 f1 =
  case parse_and_enc f1 of
    Inl err => TextIO.output TextIO.stdErr err
  | Inr (cpobj,prob) =>
    TextIO.print_list (print_annot_prob prob)
End

Theorem check_unsat_1_spec:
  STRING_TYPE f1 f1v ∧ validArg f1 ∧
  hasFreeFD fs
  ⇒
  app (p:'ffi ffi_proj) ^(fetch_v"check_unsat_1"(get_ml_prog_state()))
    [f1v]
    (STDIO fs)
    (POSTv uv. &UNIT_TYPE () uv *
    SEP_EXISTS out err.
      STDIO (add_stdout (add_stderr fs err) out) *
      &(check_unsat_1_sem fs f1 out))
Proof
  rw[check_unsat_1_sem_def]>>
  xcf "check_unsat_1" (get_ml_prog_state ())>>
  reverse (Cases_on `STD_streams fs`) >- (fs [TextIOProofTheory.STDIO_def] \\ xpull) >>
  xlet_autop>>
  Cases_on`res`>>fs[SUM_TYPE_def]
  >- (
    xmatch>>
    xapp_spec output_stderr_spec \\ xsimpl>>
    asm_exists_tac>>xsimpl>>
    qexists_tac`emp`>>qexists_tac`fs`>>xsimpl>>
    fs[STD_streams_add_stderr, STD_streams_stdout,add_stdo_nil]>>
    rw[]>>
    qexists_tac`x`>>xsimpl)>>
  Cases_on`y`>>gvs[PAIR_TYPE_def]>>
  xmatch>>
  xlet_autop>>
  xapp_spec print_list_spec>>xsimpl>>
  asm_exists_tac>>xsimpl>>
  qexists_tac`emp`>>qexists_tac`fs`>>xsimpl>>
  rw[]>>
  qexists_tac`«»`>>
  simp[STD_streams_stderr,add_stdo_nil]>>
  xsimpl
QED

Definition usage_string_def:
  usage_string = «Usage: cake_pb_cp <CP file> <optional: PB proof file>\n»
End

val r = cml_trans usage_string_def;

Quote add_cakeml:
  fun main u =
  case CommandLine.arguments () of
    [f1] => check_unsat_1 f1
  | [f1,f2] => check_unsat_2 f1 f2
  | _ => TextIO.output TextIO.stdErr (mk_usage_string usage_string)
End

Definition main_sem_def:
  main_sem fs cl out =
  if LENGTH cl = 2 then
    check_unsat_1_sem fs (EL 1 cl) out
  else if LENGTH cl = 3 then
    check_unsat_2_sem fs (EL 1 cl) out
  else out = «»
End

Theorem STDIO_refl:
  STDIO A ==>>
  STDIO A * GC
Proof
  xsimpl
QED

Theorem main_spec:
  hasFreeFD fs
  ⇒
  app (p:'ffi ffi_proj) ^(fetch_v"main"(get_ml_prog_state()))
    [Conv NONE []]
    (COMMANDLINE cl * STDIO fs)
    (POSTv uv. &UNIT_TYPE () uv *
    COMMANDLINE cl *
    SEP_EXISTS out err.
      STDIO (add_stdout (add_stderr fs err) out) *
      &(main_sem fs cl out))
Proof
  rw[main_sem_def]>>
  xcf"main"(get_ml_prog_state())>>
  reverse (Cases_on `STD_streams fs`) >- (fs [TextIOProofTheory.STDIO_def] \\ xpull) >>
  reverse(Cases_on`wfcl cl`) >- (fs[COMMANDLINE_def] \\ xpull)>>
  rpt xlet_autop >>
  Cases_on `cl` >- fs[wfcl_def] >>
  Cases_on`t`>>fs[LIST_TYPE_def]
  >- (
    xmatch>>
    assume_tac (theorem "usage_string_v_thm")>>
    xlet_autop>>
    xapp_spec output_stderr_spec \\ xsimpl>>
    rename1`COMMANDLINE cl`>>
    qexists_tac`COMMANDLINE cl`>>xsimpl>>
    qexists_tac `mk_usage_string usage_string` >>
    simp [] >>
    qexists_tac`fs`>>xsimpl>>
    rw[]>>
    fs[STD_streams_add_stderr, STD_streams_stdout,add_stdo_nil]>>
    metis_tac[STDIO_refl])>>
  Cases_on`t'`>>fs[LIST_TYPE_def]
  >- (
    xmatch>>
    xapp>>rw[]>>
    rpt(first_x_assum (irule_at Any)>>xsimpl)>>
    fs[wfcl_def]>>
    rw[]>>metis_tac[STDIO_refl])>>
  Cases_on`t`>>fs[LIST_TYPE_def]
  >- (
    xmatch>>
    xapp>>rw[]>>
    rpt(first_x_assum (irule_at Any)>>xsimpl)>>
    fs[wfcl_def]>>
    rw[]>>metis_tac[STDIO_refl])>>
  (*
  Cases_on`t'`>>fs[LIST_TYPE_def]
  >- (
    xmatch>>
    xapp>>rw[]>>
    rpt(first_x_assum (irule_at Any)>>xsimpl)>>
    fs[wfcl_def]>>
    rw[]>>metis_tac[STDIO_refl])>> *)
  xmatch>>
  assume_tac (theorem "usage_string_v_thm")>>
  xlet_autop>>
  xapp_spec output_stderr_spec \\ xsimpl>>
  rename1`COMMANDLINE cl`>>
  qexists_tac`COMMANDLINE cl`>>xsimpl>>
  qexists_tac `mk_usage_string usage_string` >>
  simp [] >>
  qexists_tac`fs`>>xsimpl>>
  rw[]>>
  fs[STD_streams_add_stderr, STD_streams_stdout,add_stdo_nil]>>
  metis_tac[STDIO_refl]
QED

Theorem main_whole_prog_spec2:
   hasFreeFD fs ⇒
   whole_prog_spec2 main_v cl fs NONE
     (λfs'. ∃out err.
        fs' = add_stdout (add_stderr fs err) out ∧
        main_sem fs cl out)
Proof
  rw[basis_ffiTheory.whole_prog_spec2_def]
  \\ match_mp_tac (MP_CANON (DISCH_ALL (MATCH_MP app_wgframe (UNDISCH main_spec))))
  \\ xsimpl
  \\ rw[PULL_EXISTS]
  \\ qexists_tac`add_stdout (add_stderr fs x') x`
  \\ xsimpl
  \\ qexists_tac`x`
  \\ qexists_tac`x'`
  \\ xsimpl
  \\ simp[GSYM add_stdo_with_numchars,with_same_numchars]
QED

Theorem main_semantics =
  prove_sem_thm "main"
                "main_prog"
                main_whole_prog_spec2;
