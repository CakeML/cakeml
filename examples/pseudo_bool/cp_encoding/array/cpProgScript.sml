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
  cp_to_ilp_graph cp_to_ilp_all
Libs
  preamble basis MapProgLib

val _ = translation_extends"npbc_parseProg";

fun check_side th = th |> hyp |> null orelse
        failwith ("Unproved side condition in translation thm: " ^
                  (thm_to_string th));

(* HOL *)

val res = translate result_monadTheory.bind_def;
val res = translate integerTheory.INT_MAX;

val res = translate int_not_def;
val res = translate bits_of_num_def;
val res = translate bits_of_int_def;

Theorem bits_of_int_side:
  bits_of_int_side i ⇔ T
Proof
  EVAL_TAC >>
  intLib.ARITH_TAC
QED

val _ = update_precondition bits_of_int_side;

val res = translate COUNT_LIST_AUX_def;
val res = translate COUNT_LIST_compute;

val res = translate (nub_def |> REWRITE_RULE [MEMBER_INTRO]);

val res = translate ISL;
val res = translate ISR;
val res = translate OUTR;

val res = translate MIN_DEF;
val res = translate TAKE_def;
val res = translate DROP_def;
val res = translate REPLICATE;
val res = translate indexedListsTheory.MAPi_ACC_def;
val res = translate indexedListsTheory.MAPi_compute;

(* finite maps keyed by int and by mlstring *)
val _ = add_fmap_for_cmp mlintTheory.TotOrd_int_cmp;
val _ = add_fmap_for_cmp mlstringTheory.TotOrd_fast_compare;

(* pbc *)

val res = translate b2i_def;
val res = translate negate_def;
val res = translate iSUM_def;

(* pbc_encode*)

(* TODO: DEDUPLICATE, also defined in pbc_normalise *)
val res = translate pbc_encodeTheory.flip_coeffs_def;
val res = translate min_lin_term_def;
val res = translate max_lin_term_def;

(* cp *)
val _ = register_type``:'a constraint``;

(* cp_parse *)

(* shared list-parsing combinators *)
val res = translate result_monadTheory.result_mmap_def;
val res = translate sexp_list_of_def;

(* generic helpers *)
val res = translate sexp_bnd_def;
val res = translate sexp_bnds_def;

val res = translate sexp_varc_def;
val res = translate sexp_varc_list_def;

val res = translate sexp_int_def;
val res = translate sexp_int_list_def;

val res = translate sexp_lexop_base_kw_def;
val res = translate strip_not_suffix_def;

Theorem strip_not_suffix_side:
  strip_not_suffix_side ms ⇔ T
Proof
  EVAL_TAC>>rw[]
QED

val _ = update_precondition strip_not_suffix_side;

val res = translate cpTheory.negate_lexop_def;
val res = translate sexp_lexop_kw_def;
val res = translate sexp_cmpop_kw_def;
val res = translate sexp_lexop_sym_def;
val res = translate sexp_cmpop_sym_def;
val res = translate sexp_reify_cmp_def;
val res = translate sexp_reify_cmp_list_def;

val res = translate strip_reif_suffix_def;

Theorem strip_reif_suffix_side:
  strip_reif_suffix_side ms ⇔ T
Proof
  EVAL_TAC>>rw[]
QED

val _ = update_precondition strip_reif_suffix_side;

val res = translate peel_reif_def;

(* primitive *)
val res = translate sexp_prim_unop_def;
val res = translate sexp_prim_binop_def;
val res = translate sexp_unop_body_def;
val res = translate sexp_binop_body_def;
val res = translate sexp_nlop_body_def;
val res = translate sexp_cmpop_body_def;
val res = translate sexp_prim_dispatch_def;

val _ = check_side res;

(* linear *)
val res = translate sexp_iclin_pairs_def;
val res = translate sexp_iclin_term_def;
val res = translate sexp_linear_dispatch_def;

val _ = check_side res;

(* lexicographical *)

val res = translate sexp_value_precede_body_def;
val res = translate sexp_seq_precede_chain_body_def;

val res = translate strip_prefix_def;

Theorem strip_prefix_side:
  strip_prefix_side pre s ⇔ T
Proof
  EVAL_TAC>>rw[]
QED

val _ = update_precondition strip_prefix_side;

val res = translate sexp_lex_dispatch_def;
val res = translate sexp_lexicographical_dispatch_def;

val _ = check_side res;

(* extensional (table, negative_table, smart_table, regular) *)
val res = translate sexp_table_entry_def;
val res = translate sexp_table_row_def;
val res = translate sexp_table_rows_def;
val res = translate sexp_table_body_def;
val res = translate sexp_negative_table_body_def;
val res = translate sexp_smart_entry_def;
val res = translate sexp_smart_row_def;
val res = translate sexp_smart_rows_def;
val res = translate sexp_smart_table_body_def;
(* row-builders desugared by the lex/at-most-one smart-table front-ends *)
val res = translate cpTheory.lex_rows_aux_def;
val res = translate cpTheory.lex_smart_rows_def;
val res = translate cpTheory.amo_rows_aux_def;
val res = translate cpTheory.amo_smart_rows_def;
val res = translate sexp_lex_smart_table_body_def;
val res = translate sexp_amo_smart_table_body_def;

val res = translate sexp_num_def;

Theorem sexp_num_side:
  sexp_num_side i ⇔ T
Proof
  EVAL_TAC>>rw[]>>
  intLib.ARITH_TAC
QED

val _ = update_precondition sexp_num_side;

val res = translate sexp_num_list_def;
val res = translate sexp_reg_edge_def;
val res = translate sexp_reg_edges_def;
val res = translate sexp_reg_trans_def;
val res = translate sexp_regular_body_def;
val res = translate sexp_mdd_layer_def;
val res = translate sexp_mdd_layers_def;
val res = translate sexp_mdd_body_def;
val res = translate sexp_extensional_dispatch_def;

val _ = check_side res;

(* array *)
val res = translate sexp_array_ind_def;
val res = translate sexp_varc_rows_def;
val res = translate sexp_array_aggr_def;
val res = translate sexp_element_body_def;
val res = translate sexp_element_2d_body_def;
val res = translate sexp_array_aggr_body_def;
val res = translate sexp_array_dispatch_def;

val _ = check_side res;

(* counting *)
val res = translate sexp_all_different_body_def;
val res = translate sexp_nvalue_body_def;
val res = translate sexp_count_body_def;
val res = translate sexp_among_body_def;
val res = translate sexp_in_body_def;
val res = translate sexp_at_most_one_body_def;
val res = translate sexp_all_equal_body_def;
val res = translate sexp_all_different_except_body_def;
val res = translate sexp_symmetric_all_different_body_def;
val res = translate sexp_global_cardinality_body_def;
val res = translate sexp_binpacking_body_def;
val res = translate sexp_counting_dispatch_def;

val _ = check_side res;

(* logical *)
val res = translate sexp_logical_cons_def;
val res = translate sexp_logical_body_def;
val res = translate sexp_parity_system_body_def;
val res = translate sexp_logical_dispatch_def;

val _ = check_side res;

(* channeling *)
val res = translate sexp_off_list_def;
val res = translate sexp_inverse_body_def;
val res = translate sexp_channeling_dispatch_def;

val _ = check_side res;

(* misc *)
val res = translate sexp_circuit_body_def;
val res = translate sexp_int_rows_def;
val res = translate sexp_num_rows_def;
val res = translate sexp_knapsack_body_def;
val res = translate sexp_min_distance_body_def;
val res = translate sexp_difference_entry_def;
val res = translate sexp_difference_body_def;
val res = translate sexp_misc_dispatch_def;

val _ = check_side res;

(* graph *)
val res = translate sexp_subgraph_body_def;
val res = translate sexp_graph_dispatch_def;

val _ = check_side res;

(* scheduling *)
val res = translate sexp_disjunctive_body_def;
val res = translate sexp_disjunctive_optional_body_def;
val res = translate sexp_disjunctive2d_body_def;
val res = translate sexp_disjunctive2d_optional_body_def;
val res = translate sexp_cumulative_body_def;
val res = translate sexp_cumulative_optional_body_def;
val res = translate sexp_scheduling_dispatch_def;

val _ = check_side res;

(* sorting *)
val res = translate sexp_sorted_body_def;
val res = translate sexp_sort_body_def;
val res = translate sexp_argsort_body_def;
val res = translate sexp_sorting_dispatch_def;

val _ = check_side res;

val res = translate sexp_constraint_dispatch_def;
val res = translate sexp_constraint_def;
val res = translate sexp_constraints_def;
val res = translate sexp_prob_type_def;
val res = translate sorted_fast_lt_aux_def;
val res = translate sorted_fast_lt_def;
val res = translate check_distinct_names_def;
val res = translate sexp_cp_inst_def;
val res = translate parse_cp_inst_def;

val _ = check_side res;

(* int_bitwiseExtra *)

val res = translate bit_width_def;
val res = translate pow2_aux_def;
val res = translate pow2_list_def;
val res = translate pad_bits_def;

(* ilp *)

(* TODO: remove? *)
Theorem int_2_pow_eq:
  (2:int) ** n = &((2:num) ** n)
Proof
  rw[]
QED

val res = translate (min_iterm_def |> PURE_REWRITE_RULE[int_2_pow_eq]);
val res = translate min_ilin_term_def;
val res = translate bits_imply_def;
val res = translate (max_iterm_def |> PURE_REWRITE_RULE[int_2_pow_eq]);
val res = translate max_ilin_term_def;
val res = translate imply_bit_aux_def;
val res = translate imply_bit_def;
val res = translate imply_bits_def;
val res = translate bimply_bits_def;

(* ilp_to_pb *)

val res = translate encode_ivar_def;
val res = translate mul_lin_term_def;
val res = translate encode_iconstraint_one_def;

(* cp_to_ilp *)

val res = translate escape_chars_def;

val res = translate needs_escaping_def;

val needs_escaping_side_def = theorem "needs_escaping_side_def";

Theorem needs_escaping_side:
  ∀depth s n l. l ≤ strlen s ⇒ needs_escaping_side depth s n l
Proof
  ho_match_mp_tac needs_escaping_ind >> rw[]>>
  simp[Once needs_escaping_side_def]
QED

val res = needs_escaping_side |> update_precondition;

val res = translate escape_bad_brackets_def;

Theorem escape_bad_brackets_side:
  escape_bad_brackets_side s
Proof
  EVAL_TAC>>
  irule needs_escaping_side>>
  gvs[]
QED

val res = escape_bad_brackets_side |> update_precondition;

val res = translate format_varc_def;
val res = translate format_reif_def;
val res = translate format_annot_def;
val res = translate format_num_list_def;
val res = translate format_int_list_def;
val res = translate format_flag_def;
val res = translate format_var_def;

val res = translate encode_ge_aux_def;
val res = translate encode_eq_aux_def;

val res = translate mk_constraint_ge_def;
val res = translate mk_ge_def;
val res = translate mk_le_def;
val res = translate mk_gt_def;
val res = translate mk_lt_def;

val res = translate split_iclin_term_def;
val res = translate cbimply_var_def;
val res = translate cbimply_var_n_def;
val res = translate cvar_imply_def;

val res = translate mk_name_def;
val res = translate at_least_one_def;
val res = translate cat_least_one_def;
val res = translate at_most_one_def;
val res = translate cat_most_one_def;

val res = translate intnum_def;

Theorem intnum_side:
  intnum_side i ⇔ T
Proof
  EVAL_TAC>>rw[]>>
  intLib.ARITH_TAC
QED

val _ = update_precondition intnum_side;

val res = translate numint_def;
val res = translate numset_to_intlist_def;
val res = translate domlist_def;

Theorem domlist_side:
  domlist_side x y ⇔ T
Proof
  EVAL_TAC>>rw[]>>
  intLib.ARITH_TAC
QED

val _ = update_precondition domlist_side;

val res = translate union_dom_def;

val res = translate fast_compare_def;
val res = translate varc_compare_def;
val res = translate (int_varc_cmp_def
                     |> SRULE [comparisonTheory.pair_cmp_def, FUN_EQ_THM]);
val _ = add_fmap_for_cmp TotOrd_int_varc_cmp;

val res = translate lookup_ht_def;
val res = translate (insert_ht_def
                     |> REWRITE_RULE [GSYM miscTheory.fmap_update_def]);

val res = translate has_ge_def;
val res = translate has_eq_def;

val res = translate fold_cenc_def;

val res = translate add_ge_def;
val res = translate add_eq_def;

val res = translate mk_annotate_def;
val res = translate cencode_ge_def;
val res = translate cencode_eq_def;

val res = translate cencode_full_eq_def;
val res = translate cencode_full_eqs_def;
val res = translate cencode_eq_grid_def;
val res = translate cencode_reif_gen_def;

val res = translate reif_gen_def;
val res = translate gtv_def;
val res = translate ltv_def;
val res = translate nev_def;

val res = translate false_constr_def;
val res = translate cfalse_constr_def;

val res = translate flat_app_def;

val res = translate (nub_int_aux_def |> REWRITE_RULE [GSYM miscTheory.fmap_update_def]);
val res = translate nub_int_def;

val res = translate encode_wbitsum_def;
val res = translate cencode_wbitsum_def;
val res = translate cencode_bitsum_def;

val res = translate mk_lin_constraint_ge_aux_def;
val res = translate mk_lin_constraint_ge_def;

val res = translate mk_constraint_one_ge_def;

val res = translate init_ec_def;

val res = translate encode_bvar_eq_def;
val res = translate encode_bvar_lit_def;

val res = translate neiv_def;

val res = translate cp_to_ilpTheory.mk_constraint_ge_bin_def;
val res = translate cp_to_ilpTheory.mk_lbnd_bin_def;
val res = translate cp_to_ilpTheory.mk_ubnd_bin_def;
val res = translate cp_to_ilpTheory.mk_bounds_bin_def;
val res = translate cp_to_ilpTheory.ub_num_def;

val res = translate cp_to_ilpTheory.pos_num_def;
val res = translate cp_to_ilpTheory.varc_bnd_def;
val res = translate cp_to_ilpTheory.in_bnd_def;
val res = translate cp_to_ilpTheory.may_take_def;
val res = translate cp_to_ilpTheory.cencode_in_grid_def;
val res = translate cp_to_ilpTheory.cencode_some_eq_def;
val res = translate cp_to_ilpTheory.cmk_lb_def;
val res = translate cp_to_ilpTheory.cmk_ub_def;
val res = translate cp_to_ilpTheory.cmk_bounds_all_def;
val res = translate cencode_proper_index_def;
val res = translate cp_to_ilpTheory.arri_def;

val res = translate cp_to_ilpTheory.encode_lex_def;

val res = translate cp_to_ilpTheory.check_neqs_def;
val res = translate cp_to_ilpTheory.cencode_all_different_except_aux_def;

val res = translate cp_to_ilpTheory.mk_lin_ge_def;
val res = translate cp_to_ilpTheory.mk_lin_le_def;
val res = translate cp_to_ilpTheory.mk_lin_gt_def;
val res = translate cp_to_ilpTheory.mk_lin_lt_def;
val res = translate cp_to_ilpTheory.cmk_lin_eq_def;
val res = translate cp_to_ilpTheory.encode_lin_lex_def;
val res = translate cp_to_ilpTheory.cencode_lin_order_cmpops_def;

(* cp_to_ilp_primScript *)

val res = translate cp_to_ilp_primTheory.mk_nge_def;
val res = translate cp_to_ilp_primTheory.mk_nle_def;

val res = translate cp_to_ilp_primTheory.encode_negative_def;
val res = translate cp_to_ilp_primTheory.encode_abs_body_def;

val res = translate cp_to_ilp_primTheory.encode_plus_def;
val res = translate cp_to_ilp_primTheory.cencode_plus_def;

val res = translate cp_to_ilp_primTheory.encode_minus_def;
val res = translate cp_to_ilp_primTheory.cencode_minus_def;

val res = translate cp_to_ilp_primTheory.cencode_negative_def;
val res = translate cp_to_ilp_primTheory.cencode_abs_def;

val res = translate cp_to_ilp_primTheory.cencode_min_def;
val res = translate cp_to_ilp_primTheory.cencode_max_def;

val res = translate cp_to_ilp_primTheory.cmk_eq_def;
val res = translate cp_to_ilp_primTheory.cencode_equal_1_def;
val res = translate cp_to_ilp_primTheory.cencode_equal_2_def;
val res = translate cp_to_ilp_primTheory.cencode_equal_def;

val res = translate cp_to_ilp_primTheory.cencode_not_equal_1_def;
val res = translate cp_to_ilp_primTheory.cencode_not_equal_2_def;
val res = translate cp_to_ilp_primTheory.cencode_not_equal_3_def;
val res = translate cp_to_ilp_primTheory.cencode_not_equal_def;

val res = translate cp_to_ilp_primTheory.cencode_order_cmpops_def;

(* multiply: shared pos_num/varc_bnd kernels + non-linear product encoder *)
val res = translate cp_to_ilp_primTheory.mult_width_def;
val res = translate cp_to_ilp_primTheory.mult_binbit_def;
val res = translate cp_to_ilp_primTheory.mult_prodbit_def;
val res = translate cp_to_ilp_primTheory.mult_bin_term_def;
val res = translate cp_to_ilp_primTheory.mult_prod_term_def;
val res = translate cp_to_ilp_primTheory.mult_varc_row_def;
val res = translate cp_to_ilp_primTheory.mult_mag_rows_def;
val res = translate cp_to_ilp_primTheory.cencode_mult_body_def;
val res = translate cp_to_ilp_primTheory.cencode_mult_def;

(* divide / modulus: reuse the multiply product machinery *)
val res = translate cp_to_ilp_primTheory.cencode_div_body_def;
val res = translate cp_to_ilp_primTheory.cencode_div_def;
val res = translate cp_to_ilp_primTheory.cencode_mod_body_def;
val res = translate cp_to_ilp_primTheory.cencode_mod_def;

val res = translate cp_to_ilp_primTheory.cencode_prim_constr_def;

val _ = check_side res;

(* cp_to_ilp_counting *)

val res = translate cp_to_ilp_countingTheory.equal_chain_def;
val res = translate cp_to_ilp_countingTheory.cencode_all_equal_def;

val res = translate cp_to_ilp_countingTheory.cencode_all_different_except_def;
val res = translate cp_to_ilp_countingTheory.cencode_all_different_def;

val res = translate cp_to_ilp_countingTheory.cencode_symmetric_all_different_aux_def;
val res = translate cp_to_ilp_countingTheory.cencode_symmetric_all_different_def;

val res = translate cp_to_ilp_countingTheory.elm_def;

val res = translate cp_to_ilp_countingTheory.cencode_n_value_aux_def;
val res = translate cp_to_ilp_countingTheory.cencode_n_value_def;

val res = translate cp_to_ilp_countingTheory.eqi_def;
val res = translate cp_to_ilp_countingTheory.cencode_count_aux_def;
val res = translate cp_to_ilp_countingTheory.cencode_count_def;

val res = translate cp_to_ilp_countingTheory.cencode_among_aux_def;
val res = translate cp_to_ilp_countingTheory.cencode_among_def;

val res = translate cp_to_ilp_countingTheory.cencode_global_cardinality_aux_def;
val res = translate cp_to_ilp_countingTheory.cencode_global_cardinality_def;

val res = translate cp_to_ilp_countingTheory.bp_atoms_def;
val res = translate cp_to_ilp_countingTheory.cencode_binpacking_aux_def;
val res = translate cp_to_ilp_countingTheory.cencode_binpacking_def;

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

val res = translate PART_DEF;
val res = translate PARTITION_DEF;
val res = translate mk_outr_def;
val res = translate split_varc_in_list_eq;

val res = translate cp_to_ilp_countingTheory.cencode_in_def;
val res = translate cp_to_ilp_countingTheory.cencode_at_most_one_def;

val res = translate cp_to_ilp_countingTheory.cencode_counting_constr_def;

val _ = check_side res;

(* cp_to_ilp_linear *)

val res = translate cp_to_ilp_linearTheory.cencode_lin_equal_1_def;
val res = translate cp_to_ilp_linearTheory.cencode_lin_equal_2_def;

val res = translate cp_to_ilp_linearTheory.cencode_lin_not_equal_1_def;
val res = translate cp_to_ilp_linearTheory.cencode_lin_not_equal_2_def;
val res = translate cp_to_ilp_linearTheory.cencode_lin_not_equal_3_def;

val res = translate cp_to_ilp_linearTheory.cencode_lin_equal_def;
val res = translate cp_to_ilp_linearTheory.cencode_lin_not_equal_def;

val res = translate cp_to_ilp_linearTheory.cencode_linear_constr_def;

val _ = check_side res;

(* cp_to_ilp_array *)

val res = translate cp_to_ilp_arrayTheory.cencode_element_aux_def;
val res = translate cp_to_ilp_arrayTheory.cencode_element_def;

val res = translate cp_to_ilp_arrayTheory.cencode_element2d_aux_def;

val res = translate cp_to_ilp_arrayTheory.cencode_element2d_def;

Theorem cencode_element2d_side:
  cencode_element2d_side a b c d e f g ⇔ T
Proof
  EVAL_TAC>>rw[]>>
  Cases_on`b`>>fs[]
QED

val _ = update_precondition cencode_element2d_side;

val res = translate cp_to_ilp_arrayTheory.cencode_array_max_def;
val res = translate cp_to_ilp_arrayTheory.cencode_array_min_def;

val res = translate cp_to_ilp_arrayTheory.cencode_array_constr_def;

val _ = check_side res;

(* cp_to_ilp_extensional *)

val res = translate cp_to_ilp_extensionalTheory.filter_match_def;
val res = translate cp_to_ilp_extensionalTheory.cencode_tuple_eq_def;
val res = translate cp_to_ilp_extensionalTheory.ctable_al1_def;
val res = translate cp_to_ilp_extensionalTheory.creify_tuple_eq_def;
val res = translate cp_to_ilp_extensionalTheory.creify_tuple_eqs_def;
val res = translate cp_to_ilp_extensionalTheory.cencode_table_def;

(* negative_table *)
val res = translate cp_to_ilp_extensionalTheory.cencode_neg_tuple_def;
val res = translate cp_to_ilp_extensionalTheory.cencode_negative_table_def;

(* smart_table *)
val res = translate (cp_to_ilp_extensionalTheory.smart_key_cmp_def
                     |> SRULE [comparisonTheory.pair_cmp_def, FUN_EQ_THM]);
val _ = add_fmap_for_cmp cp_to_ilp_extensionalTheory.TotOrd_smart_key_cmp;
val res = translate cp_to_ilp_extensionalTheory.smart_cmp_kind_def;
val res = translate cp_to_ilp_extensionalTheory.smart_entry_keys_def;
val res = translate cp_to_ilp_extensionalTheory.smart_positions_def;
val res = translate cp_to_ilp_extensionalTheory.smart_pos_def;
val res = translate cp_to_ilp_extensionalTheory.smart_flag_def;
val res = translate cp_to_ilp_extensionalTheory.smart_entry_lit_def;
val res = translate cp_to_ilp_extensionalTheory.smart_key_body_def;
val res = translate cp_to_ilp_extensionalTheory.cencode_smart_defs_def;
val res = translate cp_to_ilp_extensionalTheory.cencode_smart_entry_def;
val res = translate cp_to_ilp_extensionalTheory.cencode_smart_row_def;
val res = translate (cp_to_ilp_extensionalTheory.smart_flag_map_def
                     |> REWRITE_RULE [GSYM miscTheory.fmap_update_def]);
val res = translate cp_to_ilp_extensionalTheory.cencode_smart_table_def;

(* regular *)

val res = translate cp_to_ilp_extensionalTheory.node_tabs_def;
val res = translate cp_to_ilp_extensionalTheory.edge_lookup_def;
val res = translate (cp_to_ilp_extensionalTheory.edge_map_def
                     |> REWRITE_RULE [GSYM miscTheory.fmap_update_def]);

val res = translate cp_to_ilp_extensionalTheory.reg_state_def;
val res = translate cp_to_ilp_extensionalTheory.state_idx_row;
val res = translate cp_to_ilp_extensionalTheory.state_idx_def;
val res = translate cp_to_ilp_extensionalTheory.start_state_def;
val res = translate cp_to_ilp_extensionalTheory.accept_state_def;
val res = translate cp_to_ilp_extensionalTheory.reg_frame_def;
val res = translate cp_to_ilp_extensionalTheory.reg_trans_def;
val res = translate cp_to_ilp_extensionalTheory.reg_eq_pairs_def;
val res = translate cp_to_ilp_extensionalTheory.cencode_regular_def;

(* mdd *)

val res = translate cp_to_ilp_extensionalTheory.mdd_trans_layer_def;
val res = translate cp_to_ilp_extensionalTheory.mdd_trans_def;
val res = translate cp_to_ilp_extensionalTheory.mdd_state_idx_def;
val res = translate cp_to_ilp_extensionalTheory.mdd_frame_def;
val res = translate cp_to_ilp_extensionalTheory.cencode_mdd_def;

Theorem cencode_mdd_side:
  cencode_mdd_side bnd Xs nodes_per_layer trns finals nm ec ⇔ T
Proof
  rw[fetch "-" "cencode_mdd_side_def"]>>
  Cases_on ‘nodes_per_layer’>>gvs[]
QED

val _ = update_precondition cencode_mdd_side;

val res = translate cp_to_ilp_extensionalTheory.cencode_extensional_constr_def;

val _ = check_side res;

(* cp_to_ilp_logical *)

val res = translate cp_to_ilp_logicalTheory.reif_term_def;

val res = translate cp_to_ilp_logicalTheory.encode_and_aux_def;
val res = translate cp_to_ilp_logicalTheory.cencode_and_aux_def;
val res = translate cp_to_ilp_logicalTheory.cencode_and_def;

val res = translate cp_to_ilp_logicalTheory.encode_or_aux_def;
val res = translate cp_to_ilp_logicalTheory.cencode_or_aux_def;
val res = translate cp_to_ilp_logicalTheory.cencode_or_def;

val res = translate cp_to_ilp_logicalTheory.encode_xor_def;
val res = translate cp_to_ilp_logicalTheory.cencode_parity_chain_def;
val res = translate cp_to_ilp_logicalTheory.cencode_parity_aux_def;
val res = translate cp_to_ilp_logicalTheory.cencode_parity_def;

val res = translate cp_to_ilp_logicalTheory.cencode_parity_system_rows_def;
val res = translate cp_to_ilp_logicalTheory.cencode_parity_system_def;

val res = translate cp_to_ilp_logicalTheory.cencode_logical_constr_def;

val _ = check_side res;

(* cp_to_ilp_lexicographical *)

val res = translate cp_to_ilp_lexicographicalTheory.pref_eq_def;
val res = translate cp_to_ilp_lexicographicalTheory.dec_at_def;
val res = translate cp_to_ilp_lexicographicalTheory.inc_at_def;

val _ = ml_translatorLib.use_sub_check true;

val res = translate cp_to_ilp_lexicographicalTheory.pref_imp_pref_def;
val res = translate cp_to_ilp_lexicographicalTheory.pref_imp_eq_def;
val res = translate cp_to_ilp_lexicographicalTheory.dec_imp_pref_def;
val res = translate cp_to_ilp_lexicographicalTheory.inc_imp_pref_def;
val res = translate cp_to_ilp_lexicographicalTheory.dec_imp_gt_def;
val res = translate cp_to_ilp_lexicographicalTheory.inc_imp_lt_def;
val res = translate cp_to_ilp_lexicographicalTheory.mk_lex_gte_al1_def;
val res = translate cp_to_ilp_lexicographicalTheory.lex_gte_def;
val res = translate cp_to_ilp_lexicographicalTheory.mk_lex_lte_al1_def;
val res = translate cp_to_ilp_lexicographicalTheory.lex_lte_def;
val res = translate cp_to_ilp_lexicographicalTheory.cencode_lex_gte_def;
val res = translate cp_to_ilp_lexicographicalTheory.cencode_lex_lte_def;
val res = translate cp_to_ilp_lexicographicalTheory.cencode_lex_def;

(* shared proof-only-natural kernel + value/seq precede
   (pos_num, varc_bnd translated earlier, for multiply) *)
val res = translate cp_to_ilp_lexicographicalTheory.vp_posbit_def;
val res = translate cp_to_ilp_lexicographicalTheory.vp_ge_flag_def;
val res = translate cp_to_ilp_lexicographicalTheory.vp_width_def;
val res = translate cp_to_ilp_lexicographicalTheory.vp_pos_num_def;
val res = translate cp_to_ilp_lexicographicalTheory.vp_geq_term_def;
val res = translate cp_to_ilp_lexicographicalTheory.vp_diff_term_def;
val res = translate cp_to_ilp_lexicographicalTheory.vp_ge_defs_def;
val res = translate cp_to_ilp_lexicographicalTheory.vp_ub_pins_def;
val res = translate cp_to_ilp_lexicographicalTheory.vp_ex_pins_def;
val res = translate cp_to_ilp_lexicographicalTheory.vp_value_block_def;
val res = translate cp_to_ilp_lexicographicalTheory.vp_precede_blocks_def;
val res = translate cp_to_ilp_lexicographicalTheory.vp_blocks_def;
val res = translate cp_to_ilp_lexicographicalTheory.cencode_value_precede_def;
val res = translate cp_to_ilp_lexicographicalTheory.vp_seq_m_def;

Theorem vp_seq_m_side[local]:
  vp_seq_m_side bnd Xs ⇔ T
Proof
  rw[fetch "-" "vp_seq_m_side_def"]>>intLib.ARITH_TAC
QED
val _ = update_precondition vp_seq_m_side;

val res = translate cp_to_ilp_lexicographicalTheory.vp_clamp_def;
val res = translate cp_to_ilp_lexicographicalTheory.cencode_seq_precede_chain_def;

val res = translate cp_to_ilp_lexicographicalTheory.cencode_lexicographical_constr_def;

val _ = ml_translatorLib.use_sub_check false;

val _ = check_side res;

(* cp_to_ilp_channeling *)

val res = translate cp_to_ilp_channelingTheory.cencode_inverse_pairs_def;
val res = translate cp_to_ilp_channelingTheory.cencode_inverse_rows_def;
val res = translate cp_to_ilp_channelingTheory.cencode_inverse_def;

val res = translate cp_to_ilp_channelingTheory.cencode_inverse_injective_rows_def;
val res = translate cp_to_ilp_channelingTheory.cencode_inverse_injective_def;

val res = translate cp_to_ilp_channelingTheory.cencode_channeling_constr_def;

val _ = check_side res;

(* cp_to_ilp_misc *)

val res = translate cp_to_ilp_miscTheory.cencode_circuit_pos_def;

Theorem cencode_circuit_pos_side[local]:
  cencode_circuit_pos_side bnd Xs nm ⇔ 1 ≤ LENGTH Xs
Proof
  rw[fetch "-" "cencode_circuit_pos_side_def"]>>gvs[]
QED

val _ = update_precondition cencode_circuit_pos_side;

val res = translate cp_to_ilp_miscTheory.cencode_circuit_aux_def;

Theorem cencode_circuit_aux_side[local]:
  cencode_circuit_aux_side bnd Xs nm ⇔ 1 ≤ LENGTH Xs
Proof
  rw[fetch "-" "cencode_circuit_aux_side_def"]>>gvs[]
QED

val _ = update_precondition cencode_circuit_aux_side;

val res = translate cp_to_ilp_miscTheory.cencode_circuit_def;

Theorem cencode_circuit_side:
  cencode_circuit_side bnd Xs nm ec ⇔ T
Proof
  rw[fetch "-" "cencode_circuit_side_def"]>>gvs[]>>Cases_on ‘Xs’>>gvs[]
QED

val _ = update_precondition cencode_circuit_side;

val res = translate cp_to_ilp_miscTheory.cencode_knapsack1_def;
val res = translate cp_to_ilp_miscTheory.cencode_knapsack_def;

val res = translate cp_to_ilp_miscTheory.mindist_nnum_def;

Theorem mindist_nnum_side[local]:
  mindist_nnum_side d ⇔ T
Proof
  EVAL_TAC>>rw[]>>
  intLib.ARITH_TAC
QED

val _ = update_precondition mindist_nnum_side;

val res = translate cp_to_ilp_miscTheory.mindist_psites_def;

val res = translate miscTheory.lookup_any_def;
val res = translate cp_to_ilp_miscTheory.mindist_pos_map_def;
val res = translate sptreeTheory.fromList_def;
val res = translate sptreeTheory.list_insert_def;
val res = translate cp_to_ilp_miscTheory.mindist_dtab_def;
val res = translate cp_to_ilp_miscTheory.mindist_dist_def;
val res = translate cp_to_ilp_miscTheory.mindist_dpairs_def;
val res = translate cp_to_ilp_miscTheory.mindist_pairs_map_def;
val res = translate cp_to_ilp_miscTheory.mindist_prep_def;
val res = translate cp_to_ilp_miscTheory.mindist_flag_def;
val res = translate cp_to_ilp_miscTheory.mindist_used_def;
val res = translate cp_to_ilp_miscTheory.mindist_dup_def;
val res = translate cp_to_ilp_miscTheory.mindist_pair_def;
val res = translate cp_to_ilp_miscTheory.mindist_req_row_def;
val res = translate cp_to_ilp_miscTheory.mindist_req_def;
val res = translate cp_to_ilp_miscTheory.mindist_ws_def;
val res = translate cp_to_ilp_miscTheory.mindist_ladder_def;
val res = translate cp_to_ilp_miscTheory.mindist_rows_def;
val res = translate cp_to_ilp_miscTheory.mindist_eqpairs_def;
val res = translate cp_to_ilp_miscTheory.mindist_ztriples_def;
val res = translate cp_to_ilp_miscTheory.mindist_valid_def;
val res = translate cp_to_ilp_miscTheory.cencode_mindistance_def;

val res = translate cp_to_ilp_miscTheory.cencode_difference_def;

val res = translate cp_to_ilp_miscTheory.cencode_misc_constr_def;

val _ = check_side res;

(* cp_to_ilp_scheduling *)
val res = translate cp_to_ilp_schedulingTheory.disj_before_def;
val res = translate cp_to_ilp_schedulingTheory.disj_zero_def;
val res = translate cp_to_ilp_schedulingTheory.zsize_inactive_def;
val res = translate cp_to_ilp_schedulingTheory.zsize_lit_def;
val res = translate cp_to_ilp_schedulingTheory.mk_before_links_def;
val res = translate cp_to_ilp_schedulingTheory.mk_zero_links_def;
val res = translate cp_to_ilp_schedulingTheory.mk_sep_clauses_def;
val res = translate cp_to_ilp_schedulingTheory.pres_inactive_def;
val res = translate cp_to_ilp_schedulingTheory.val_lit_def;
val res = translate cp_to_ilp_schedulingTheory.val_eq_def;
val res = translate cp_to_ilp_schedulingTheory.mk_pres_range_def;
val res = translate cp_to_ilp_schedulingTheory.disj_task_info_def;
val res = translate cp_to_ilp_schedulingTheory.disj_pres_eqs_def;
val res = translate cp_to_ilp_schedulingTheory.cencode_disjunctive_rows_def;
val res = translate cp_to_ilp_schedulingTheory.cencode_disjunctive_def;
val res = translate cp_to_ilp_schedulingTheory.zsize_ub_inactive_def;
val res = translate cp_to_ilp_schedulingTheory.disj2d_task_info_def;
val res = translate cp_to_ilp_schedulingTheory.cencode_disjunctive2d_rows_def;
val res = translate cp_to_ilp_schedulingTheory.cencode_disjunctive2d_def;

(* cumulative *)
val res = translate cp_to_ilp_schedulingTheory.cumul_sb_def;
val res = translate cp_to_ilp_schedulingTheory.cumul_sa_def;
val res = translate cp_to_ilp_schedulingTheory.cumul_sact_def;
val res = translate cp_to_ilp_schedulingTheory.cumul_scc_def;
val res = translate cp_to_ilp_schedulingTheory.cumul_sccs_def;
val res = translate cp_to_ilp_schedulingTheory.cumul_task_active_def;
val res = translate cp_to_ilp_schedulingTheory.cumul_hw_def;
val res = translate cp_to_ilp_schedulingTheory.cumul_active_def;
val res = translate cp_to_ilp_schedulingTheory.cumul_pair_def;
val res = translate cp_to_ilp_schedulingTheory.cumul_diag_def;
val res = translate cp_to_ilp_schedulingTheory.cumul_contrib_def;
val res = translate cp_to_ilp_schedulingTheory.cumul_gate_def;
val res = translate cp_to_ilp_schedulingTheory.cumul_scap_row_def;
val res = translate cp_to_ilp_schedulingTheory.cumul_nonneg_def;
val res = translate cp_to_ilp_schedulingTheory.cencode_cumulative_rows_def;
val res = translate cp_to_ilp_schedulingTheory.cumul_pres_eqs_def;
val res = translate cp_to_ilp_schedulingTheory.cencode_cumulative_def;

val res = translate cp_to_ilp_schedulingTheory.cencode_scheduling_constr_def;

val _ = check_side res;

(* cp_to_ilp_sorting *)
val res = translate cp_to_ilp_sortingTheory.sort_chain_def;
val res = translate cp_to_ilp_sortingTheory.cencode_sorted_def;

(* Sort core.  sort_width is translated via its value-preserving,
   subtraction-free alt form (sort_width_alt) so the truncated subtraction n-1
   doesn't carry a precondition through the encoder. *)
val res = translate cp_to_ilp_sortingTheory.sort_bf_def;
val res = translate cp_to_ilp_sortingTheory.sort_posbit_def;
val res = translate cp_to_ilp_sortingTheory.sort_width_alt;
val res = translate cp_to_ilp_sortingTheory.sort_pos_num_def;
val res = translate cp_to_ilp_sortingTheory.sort_before_sum_def;
val res = translate cp_to_ilp_sortingTheory.sort_chain_le_def;
val res = translate cp_to_ilp_sortingTheory.sort_bf_lines_def;
val res = translate cp_to_ilp_sortingTheory.sort_rank_lines_def;
val res = translate cp_to_ilp_sortingTheory.sort_guard_def;
val res = translate cp_to_ilp_sortingTheory.sort_chan_lines_def;
val res = translate cp_to_ilp_sortingTheory.cencode_sort_def;

(* ArgSort *)
val res = translate cp_to_ilp_sortingTheory.argsort_ybit_def;
val res = translate cp_to_ilp_sortingTheory.argsort_ysgn_def;
val res = translate cp_to_ilp_sortingTheory.argsort_yge_def;
val res = translate cp_to_ilp_sortingTheory.argsort_y_num_def;
val res = translate cp_to_ilp_sortingTheory.argsort_width_def;
val res = translate cp_to_ilp_sortingTheory.lin_ge_varc_def;
val res = translate cp_to_ilp_sortingTheory.lin_le_varc_def;
val res = translate cp_to_ilp_sortingTheory.lin_ge_lin_def;
val res = translate cp_to_ilp_sortingTheory.lin_ge_const_def;
val res = translate cp_to_ilp_sortingTheory.lin_le_const_def;
val res = translate cp_to_ilp_sortingTheory.argsort_chain_le_alt;
val res = translate cp_to_ilp_sortingTheory.argsort_pos_chan_def;
val res = translate cp_to_ilp_sortingTheory.argsort_p_range_def;
val res = translate cp_to_ilp_sortingTheory.argsort_perm_def;
val res = translate cp_to_ilp_sortingTheory.argsort_valchan_def;
val res = translate cp_to_ilp_sortingTheory.argsort_rankchan_def;
val res = translate cp_to_ilp_sortingTheory.adj_pairs_def;
val res = translate cp_to_ilp_sortingTheory.argsort_tiebreak_alt;
val res = translate cp_to_ilp_sortingTheory.cencode_argsort_aux_def;
val res = translate cp_to_ilp_sortingTheory.cencode_argsort_def;

val res = translate cp_to_ilp_sortingTheory.cencode_sorting_constr_def;

val _ = check_side res;

(* cp_to_ilp_graph *)

val res = translate cp_to_ilp_graphTheory.sg_row_def;
val res = translate cp_to_ilp_graphTheory.cencode_subgraph_edge_def;
val res = translate cp_to_ilp_graphTheory.cencode_subgraph_def;

val res = translate cp_to_ilp_graphTheory.cencode_graph_constr_def;

val _ = check_side res;

(* cp_to_ilp_all *)

val res = translate cencode_constraint_def;

val _ = check_side res;

val res = translate cencode_constraints_def;

(* cp_encScript *)

val res = translate cencode_bound_var_def;
val res = translate cencode_bound_all_def;

val res = translate (alist_to_fmap_def
                     |> REWRITE_RULE [GSYM miscTheory.fmap_update_def]
                     |> INST_TYPE [alpha |-> “:mlstring”]);
val res = translate map_bnd_lookup_def;

val res = translate avar_epb_def;
val res = translate cp_encTheory.encode_def;
val res = translate encode_nivar_def;
val res = translate proj_ivar_def;
val res = translate encode_prob_type_def;
val res = translate format_string_def;
val res = translate annot_list_def;
val res = translate full_encode_def;
val res = translate conv_concl_def;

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
  qmatch_assum_rename_tac`SUM_TYPE _ _ res _`>>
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

val res = translate cp_sat_str_def;
val res = translate cp_unsat_str_def;
val res = translate cp_bound_str_def;
val res = translate cp_no_concl_str_def;
val res = translate cp_enum_str_def;
val res = translate print_cp_concl_str_def;

Definition map_concl_to_string_def:
  (map_concl_to_string cpobj (INL s) = (INL s)) ∧
  (map_concl_to_string cpobj (INR (out,bnd,c)) =
    case conv_concl cpobj c of
      NONE => INL («invalid conclusion type for CP problem\n»)
    | SOME concl => INR (print_cp_concl_str concl))
End

val res = translate map_concl_to_string_def;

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
  rename1`SUM_TYPE _ _ res _`>>
  namedCases_on`res` ["x","y"]>>fs[SUM_TYPE_def]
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
    rename1`get_cp_inst _ _ = SOME inst`>>rename1`conv_concl _ _ = SOME x`>>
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
    qmatch_asmsub_rename_tac`inst = (bnd,cs,pty)`>>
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
  rename1`SUM_TYPE _ _ res _`>>
  namedCases_on`res` ["x","y"]>>fs[SUM_TYPE_def]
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

val r = translate usage_string_def;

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
  namedCases_on `cl` ["","c0 args"] >- fs[wfcl_def] >>
  namedCases_on`args` ["","f1 rest"]>>fs[LIST_TYPE_def]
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
  namedCases_on`rest` ["","f2 rest2"]>>fs[LIST_TYPE_def]
  >- (
    xmatch>>
    xapp>>rw[]>>
    rpt(first_x_assum (irule_at Any)>>xsimpl)>>
    fs[wfcl_def]>>
    rw[]>>metis_tac[STDIO_refl])>>
  namedCases_on`rest2` ["","f3 rest3"]>>fs[LIST_TYPE_def]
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
  \\ qmatch_goalsub_rename_tac`COMMANDLINE cl * STDIO (add_stdout (add_stderr _ err) out)`
  \\ qexists_tac`add_stdout (add_stderr fs err) out`
  \\ xsimpl
  \\ qexists_tac`out`
  \\ qexists_tac`err`
  \\ xsimpl
  \\ simp[GSYM add_stdo_with_numchars,with_same_numchars]
QED

Theorem main_semantics =
  prove_sem_thm "main"
                "main_prog"
                main_whole_prog_spec2;
