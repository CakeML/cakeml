(*
  Prove perms theorems for kernel functions
 *)
Theory candle_kernel_perms
Libs
  preamble helperLib ml_progLib
Ancestors
  candle_kernel_vals perms misc[qualified] semanticPrimitives
  semanticPrimitivesProps sptree evaluate namespaceProps
  evaluateProps candle_kernelProg candle_prover_inv
  ml_hol_kernel_funsProg ast_extras


val eval_nsLookup_tac =
  rewrite_tac [ml_progTheory.nsLookup_merge_env]
  \\ CONV_TAC(DEPTH_CONV ml_progLib.nsLookup_conv)

(* Functions translated with 'translate' should be proved for any ps *)

Theorem perms_ok_word8_fromint_v[simp]:
  perms_ok ps word8_fromint_v
Proof
  rw[perms_ok_def, Word8ProgTheory.word8_fromint_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
QED

Theorem perms_ok_fst_v[simp]:
  perms_ok ps fst_v
Proof
  rw[perms_ok_def, std_preludeTheory.fst_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
QED

Theorem perms_ok_snd_v[simp]:
  perms_ok ps snd_v
Proof
  rw[perms_ok_def, std_preludeTheory.snd_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
QED

Theorem perms_ok_exists_v[simp]:
  perms_ok ps ListProg$exists_v
Proof
  rw[perms_ok_def, ListProgTheory.exists_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
QED

Theorem perms_ok_length_aux_v[simp]:
  perms_ok ps ListProg$length_aux_v
Proof
  rw[perms_ok_def, ListProgTheory.length_aux_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
QED

Theorem perms_ok_length_v[simp]:
  perms_ok ps ListProg$length_v
Proof
  rw[perms_ok_def, ListProgTheory.length_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ EVAL_TAC \\ rw[]
QED

Theorem perms_ok_map_1_v[simp]:
  perms_ok ps ListProg$map_1_v
Proof
  rw[perms_ok_def, ListProgTheory.map_1_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
QED

Theorem perms_ok_member_v[simp]:
  perms_ok ps ListProg$member_v
Proof
  rw[perms_ok_def, ListProgTheory.member_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
QED

Theorem perms_ok_filter_1_v[simp]:
  perms_ok ps ListProg$filter_1_v
Proof
  rw[perms_ok_def, ListProgTheory.filter_1_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
QED

Theorem perms_ok_every_v[simp]:
  perms_ok ps ListProg$every_v
Proof
  rw[perms_ok_def, ListProgTheory.every_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
QED

Theorem perms_ok_sort2_tail_v[simp]:
  perms_ok ps ListProg$sort2_tail_v
Proof
  rw[perms_ok_def, ListProgTheory.sort2_tail_v_def, astTheory.pat_bindings_def,perms_ok_env_def]
QED

Theorem perms_ok_sort3_tail_v[simp]:
  perms_ok ps ListProg$sort3_tail_v
Proof
  rw[perms_ok_def, ListProgTheory.sort3_tail_v_def, astTheory.pat_bindings_def,perms_ok_env_def]
QED

Theorem perms_ok_div2_v[simp]:
  perms_ok ps ListProg$div2_v
Proof
  rw[perms_ok_def, ListProgTheory.div2_v_def, astTheory.pat_bindings_def,perms_ok_env_def]
QED

Theorem perms_ok_rev_1_v[simp]:
  perms_ok ps ListProg$rev_1_v
Proof
  rw[perms_ok_def, ListProgTheory.rev_1_v_def, astTheory.pat_bindings_def,perms_ok_env_def]
QED

Theorem perms_ok_drop_1_v[simp]:
  perms_ok ps ListProg$drop_1_v
Proof
  rw[perms_ok_def, ListProgTheory.drop_1_v_def, astTheory.pat_bindings_def,perms_ok_env_def]
QED

Theorem perms_ok_merge_tail[simp]:
  perms_ok ps ListProg$merge_tail_v
Proof
  rw[perms_ok_def, ListProgTheory.merge_tail_v_def, astTheory.pat_bindings_def,perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_mergesortn_tail_v[simp]:
  perms_ok ps ListProg$mergesortn_tail_v
Proof
  rw[perms_ok_def, ListProgTheory.mergesortn_tail_v_def, astTheory.pat_bindings_def,perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_mergesort_tail_v[simp]:
  perms_ok ps ListProg$mergesort_tail_v
Proof
  rw[perms_ok_def, ListProgTheory.mergesort_tail_v_def, astTheory.pat_bindings_def,perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_sort_v[simp]:
  perms_ok ps ListProg$sort_v
Proof
  rw[perms_ok_def, ListProgTheory.sort_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_strcat_v[simp]:
  perms_ok ps strcat_v
Proof
  rw[perms_ok_def, StringProgTheory.strcat_v_def, perms_ok_env_def]
QED

Theorem perms_ok_string_lt_v[simp]:
  perms_ok ps string_lt_v
Proof
  rw[perms_ok_def, string_lt_v_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_string_le_v[simp]:
  perms_ok ps string_le_v
Proof
  rw[perms_ok_def, string_le_v_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_mmap_1_v[simp]:
  perms_ok ps ml_hol_kernel_funsProg$map_1_v
Proof
  rw[perms_ok_def, map_1_v_def, perms_ok_env_def, astTheory.pat_bindings_def]
QED

Theorem perms_ok_vfree_in_v[simp]:
  perms_ok ps vfree_in_v
Proof
  rw[perms_ok_def, vfree_in_v_def, astTheory.pat_bindings_def,perms_ok_env_def]
QED

Theorem perms_ok_call_vfree_in_v[simp]:
  perms_ok ps call_vfree_in_v
Proof
  rw[perms_ok_def, call_vfree_in_v_def, astTheory.pat_bindings_def,perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_variant_v[simp]:
  perms_ok ps variant_v
Proof
  rw[perms_ok_def, variant_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_call_variant_v[simp]:
  ∀ps. perms_ok ps call_variant_v
Proof
  rw[perms_ok_def, call_variant_v_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_concl_v[simp]:
  ∀ps. perms_ok ps concl_v
Proof
  rw[perms_ok_def, concl_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
QED

Theorem perms_ok_assoc_v[simp]:
  perms_ok ps assoc_v
Proof
  rw[perms_ok_def, assoc_v_def, perms_ok_env_def, astTheory.pat_bindings_def]
QED

Theorem perms_ok_alphavars_v[simp]:
  perms_ok ps alphavars_v
Proof
  rw[perms_ok_def, alphavars_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
QED

Theorem perms_ok_raconv_v[simp]:
  perms_ok ps raconv_v
Proof
  rw[perms_ok_def, raconv_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_aconv_v[simp]:
  perms_ok ps aconv_v
Proof
  rw[perms_ok_def, aconv_v_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_try_v[simp]:
  perms_ok ps try_v
Proof
  rw[perms_ok_def, try_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
QED

Theorem perms_ok_o_1_v[simp]:
  perms_ok ps o_1_v
Proof
  rw[perms_ok_def, std_preludeTheory.o_1_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
QED

Theorem perms_ok_dest_vartype_v[simp]:
  perms_ok ps dest_vartype_v
Proof
  rw[perms_ok_def, dest_vartype_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
QED

Theorem perms_ok_dest_type_v[simp]:
  perms_ok ps dest_type_v
Proof
  rw[perms_ok_def, dest_type_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
QED

Theorem perms_ok_is_type_v[simp]:
  perms_ok ps is_type_v
Proof
  rw[perms_ok_def, is_type_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
QED

Theorem perms_ok_is_vartype_v[simp]:
  perms_ok ps is_vartype_v
Proof
  rw[perms_ok_def, is_vartype_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
QED

Theorem perms_ok_rev_assocd_v[simp]:
  perms_ok ps rev_assocd_v
Proof
  rw[perms_ok_def, rev_assocd_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
QED

Theorem perms_ok_type_subst_v[simp]:
  perms_ok ps type_subst_v
Proof
  rw[perms_ok_def, type_subst_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ gvs[]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ simp []
QED

Theorem perms_ok_call_type_subst_v[simp]:
  perms_ok ps call_type_subst_v
Proof
  rw[perms_ok_def, call_type_subst_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_itlist_v[simp]:
  perms_ok ps itlist_v
Proof
  rw[perms_ok_def, itlist_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
QED

Theorem perms_ok_insert_1_v[simp]:
  perms_ok ps insert_1_v
Proof
  rw[perms_ok_def, insert_1_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_union_1_v[simp]:
  perms_ok ps union_1_v
Proof
  rw[perms_ok_def, union_1_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_subtract_v[simp]:
  perms_ok ps subtract_v
Proof
  rw[perms_ok_def, subtract_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_forall_v[simp]:
  perms_ok ps forall_v
Proof
  rw[perms_ok_def, forall_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
QED

Theorem perms_ok_tyvars_v[simp]:
  ∀ps. perms_ok ps tyvars_v
Proof
  rw[perms_ok_def, tyvars_v_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_call_tyvars_v[simp]:
  ∀ps. perms_ok ps call_tyvars_v
Proof
  rw[perms_ok_def, call_tyvars_v_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_frees_v[simp]:
  perms_ok ps frees_v
Proof
  rw[perms_ok_def, frees_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_call_frees_v[simp]:
  perms_ok ps call_frees_v
Proof
  rw[perms_ok_def, call_frees_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_freesl_v[simp]:
  perms_ok ps freesl_v
Proof
  rw[perms_ok_def, freesl_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ CONV_TAC(DEPTH_CONV ml_progLib.nsLookup_conv)
  \\ rw[]
QED

Theorem perms_ok_freesin_v[simp]:
  perms_ok ps freesin_v
Proof
  rw[perms_ok_def, freesin_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_call_freesin_v[simp]:
  perms_ok ps call_freesin_v
Proof
  rw[perms_ok_def, call_freesin_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_type_vars_in_term_v[simp]:
  perms_ok ps type_vars_in_term_v
Proof
  rw[perms_ok_def, type_vars_in_term_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_call_type_vars_in_term_v[simp]:
  perms_ok ps call_type_vars_in_term_v
Proof
  rw[perms_ok_def, call_type_vars_in_term_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_dest_var_v[simp]:
  perms_ok ps dest_var_v
Proof
  rw[perms_ok_def, dest_var_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
QED

Theorem perms_ok_dest_const_v[simp]:
  perms_ok ps dest_const_v
Proof
  rw[perms_ok_def, dest_const_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
QED

Theorem perms_ok_dest_comb_v[simp]:
  perms_ok ps dest_comb_v
Proof
  rw[perms_ok_def, dest_comb_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
QED

Theorem perms_ok_dest_abs_v[simp]:
  perms_ok ps dest_abs_v
Proof
  rw[perms_ok_def, dest_abs_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
QED

Theorem perms_ok_dest_thm_v[simp]:
  perms_ok ps dest_thm_v
Proof
  rw[perms_ok_def, dest_thm_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
QED

Theorem perms_ok_hyp_v[simp]:
  perms_ok ps hyp_v
Proof
  rw[perms_ok_def, hyp_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
QED

Theorem perms_ok_rand_v[simp]:
  perms_ok ps rand_v
Proof
  rw[perms_ok_def, rand_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
QED

Theorem perms_ok_rator_v[simp]:
  perms_ok ps rator_v
Proof
  rw[perms_ok_def, rator_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
QED

Theorem perms_ok_dest_eq_v[simp]:
  perms_ok ps dest_eq_v
Proof
  rw[perms_ok_def, dest_eq_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
QED

Theorem perms_ok_is_var_v[simp]:
  perms_ok ps is_var_v
Proof
  rw[perms_ok_def, is_var_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
QED

Theorem perms_ok_is_const_v[simp]:
  perms_ok ps is_const_v
Proof
  rw[perms_ok_def, is_const_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
QED

Theorem perms_ok_is_comb_v[simp]:
  perms_ok ps is_comb_v
Proof
  rw[perms_ok_def, is_comb_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
QED

Theorem perms_ok_is_abs_v[simp]:
  perms_ok ps is_abs_v
Proof
  rw[perms_ok_def, is_abs_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
QED

Theorem perms_ok_vsubst_aux_v[simp]:
  perms_ok ps vsubst_aux_v
Proof
  rw[perms_ok_def, vsubst_aux_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_inst_aux_v[simp]:
  perms_ok ps inst_aux_v
Proof
  rw[perms_ok_def, inst_aux_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_inst_v[simp]:
  perms_ok ps inst_v
Proof
  rw[perms_ok_def, inst_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_mk_vartype_v[simp]:
  perms_ok ps mk_vartype_v
Proof
  rw[perms_ok_def, mk_vartype_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
QED

Theorem perms_ok_mk_var_v[simp]:
  perms_ok ps mk_var_v
Proof
  rw[perms_ok_def, mk_var_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
QED

Theorem perms_ok_mk_abs_v[simp]:
  perms_ok ps mk_abs_v
Proof
  rw[perms_ok_def, mk_abs_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
QED

Theorem perms_ok_compare_1_v[simp]:
  perms_ok ps StringProg$compare_1_v
Proof
  rw[perms_ok_def, StringProgTheory.compare_1_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ EVAL_TAC \\ rw[]
QED

Theorem perms_ok_type_cmp_v[simp]:
  perms_ok ps type_cmp_v
Proof
  rw[perms_ok_def, type_cmp_v_def, astTheory.pat_bindings_def, perms_ok_env_def] \\ fs[] \\ rw[]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_term_cmp_v[simp]:
  perms_ok ps term_cmp_v
Proof
  rw[perms_ok_def, term_cmp_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_ordav_v[simp]:
  perms_ok ps ordav_v
Proof
  rw[perms_ok_def, ordav_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_codomain_v[simp]:
  perms_ok ps codomain_v
Proof
  rw[perms_ok_def, codomain_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
QED

Theorem perms_ok_typeof_v[simp]:
  perms_ok ps typeof_v
Proof
  rw[perms_ok_def, typeof_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_orda_v[simp]:
  perms_ok ps orda_v
Proof
  rw[perms_ok_def, orda_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_term_union_v[simp]:
  perms_ok ps term_union_v
Proof
  rw[perms_ok_def, term_union_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_term_image_v[simp]:
  perms_ok ps term_image_v
Proof
  rw[perms_ok_def, term_image_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_eq_mp_v[simp]:
  perms_ok ps eq_mp_v
Proof
  rw[perms_ok_def, eq_mp_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_inst_type_v[simp]:
  perms_ok ps inst_type_v
Proof
  rw[perms_ok_def, inst_type_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_term_remove_v[simp]:
  perms_ok ps term_remove_v
Proof
  rw[perms_ok_def, term_remove_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_can_v[simp]:
  perms_ok ps can_v
Proof
  rw[perms_ok_def, can_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
QED

Theorem perms_ok_subset_v[simp]:
  perms_ok ps subset_v
Proof
  rw[perms_ok_def, subset_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_flatten_v[simp]:
  perms_ok ps flatten_v
Proof
  rw[perms_ok_def, SexpProgTheory.flatten_v_def, astTheory.pat_bindings_def,
     perms_ok_env_def] \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_get_size_v[simp]:
  perms_ok ps get_size_v
Proof
  rw[perms_ok_def, SexpProgTheory.get_size_v_def, astTheory.pat_bindings_def,
     perms_ok_env_def] \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_get_next_size_v[simp]:
  perms_ok ps get_next_size_v
Proof
  rw[perms_ok_def, SexpProgTheory.get_next_size_v_def, astTheory.pat_bindings_def,
     perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_remove_all_v[simp]:
  perms_ok ps remove_all_v
Proof
  rw[perms_ok_def, SexpProgTheory.remove_all_v_def, astTheory.pat_bindings_def,
     perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_smart_remove_v[simp]:
  perms_ok ps smart_remove_v
Proof
  rw[perms_ok_def, SexpProgTheory.smart_remove_v_def, astTheory.pat_bindings_def,
     perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_annotate_v[simp]:
  perms_ok ps annotate_v
Proof
  rw[perms_ok_def, SexpProgTheory.annotate_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_exp_1_v[simp]:
  perms_ok ps exp_1_v
Proof
  rw[perms_ok_def, std_preludeTheory.exp_1_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
  \\ rw[perms_ok_def, std_preludeTheory.exp_aux_v_def,
        astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_newlines_v[simp]:
  perms_ok ps newlines_v
Proof
  rw[perms_ok_def, SexpProgTheory.newlines_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_v2pretty_v[simp]:
  perms_ok ps v2pretty_v
Proof
  rw[perms_ok_def, SexpProgTheory.v2pretty_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ gvs [] \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_str_tree_to_strs_v[simp]:
  perms_ok ps str_tree_to_strs_v
Proof
  rw[perms_ok_def, SexpProgTheory.str_tree_to_strs_v_def, astTheory.pat_bindings_def,
     perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_null_v[simp]:
  perms_ok ps ListProg$null_v
Proof
  rw[perms_ok_def, ListProgTheory.null_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_flat_v[simp]:
  perms_ok ps ListProg$flat_v
Proof
  rw[perms_ok_def, ListProgTheory.flat_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_exp_for_dec_enc_v[simp]:
  perms_ok ps exp_for_dec_enc_v
Proof
  simp [perms_ok_def,
        IntProgTheory.exp_for_dec_enc_v_thm |> CONV_RULE EVAL]
QED

Theorem perms_ok_tochar_v[simp]:
  perms_ok ps IntProg$tochar_v
Proof
  rw[perms_ok_def, IntProgTheory.tochar_v_def,
     astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_num_to_chars_v[simp]:
  perms_ok ps IntProg$num_to_chars_v
Proof
  rw[perms_ok_def, IntProgTheory.num_to_chars_v_def,
     astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_int_to_string_v[simp]:
  perms_ok ps IntProg$int_to_string_v
Proof
  rw[perms_ok_def, IntProgTheory.int_to_string_v_def,
     astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_tostring_v[simp]:
  perms_ok ps IntProg$tostring_v
Proof
  rw[perms_ok_def, IntProgTheory.tostring_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_ty_to_v_v[simp]:
  perms_ok ps ty_to_v_v
Proof
  rw[perms_ok_def, ty_to_v_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_term_to_v_v[simp]:
  perms_ok ps term_to_v_v
Proof
  rw[perms_ok_def, term_to_v_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_thm_to_v_v[simp]:
  perms_ok ps thm_to_v_v
Proof
  rw[perms_ok_def, thm_to_v_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_update_to_v_v[simp]:
  perms_ok ps update_to_v_v
Proof
  rw[perms_ok_def, update_to_v_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_str_every_v[simp]:
  perms_ok ps str_every_v
Proof
  rw[perms_ok_def, SexpProgTheory.str_every_v_def,
     astTheory.pat_bindings_def, perms_ok_env_def] \\ gvs []
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_isspace_v[simp]:
  perms_ok ps isspace_v
Proof
  rw[perms_ok_def, CharProgTheory.isspace_v_def,
     astTheory.pat_bindings_def, perms_ok_env_def] \\ gvs []
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_is_safe_char_v[simp]:
  perms_ok ps is_safe_char_v
Proof
  rw[perms_ok_def, SexpProgTheory.is_safe_char_v_def,
     astTheory.pat_bindings_def, perms_ok_env_def] \\ gvs []
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_char_escape_seq_v[simp]:
  perms_ok ps char_escape_seq_v
Proof
  rw[perms_ok_def, StringProgTheory.char_escape_seq_v_def,
     astTheory.pat_bindings_def, perms_ok_env_def] \\ gvs []
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_char_escaped_v[simp]:
  perms_ok ps char_escaped_v
Proof
  rw[perms_ok_def, StringProgTheory.char_escaped_v_def,
     astTheory.pat_bindings_def, perms_ok_env_def] \\ gvs []
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_escape_str_v[simp]:
  perms_ok ps escape_str_v
Proof
  rw[perms_ok_def, StringProgTheory.escape_str_v_def,
     astTheory.pat_bindings_def, perms_ok_env_def] \\ gvs []
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_make_str_safe_v[simp]:
  perms_ok ps make_str_safe_v
Proof
  rw[perms_ok_def, SexpProgTheory.make_str_safe_v_def,
     astTheory.pat_bindings_def, perms_ok_env_def] \\ gvs []
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_sexp2tree_v[simp]:
  perms_ok ps sexp2tree_v
Proof
  rw[perms_ok_def, SexpProgTheory.sexp2tree_v_def,
     astTheory.pat_bindings_def, perms_ok_env_def] \\ gvs []
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_sexp_to_pretty_string_v[simp]:
  perms_ok ps sexp_to_pretty_string_v
Proof
  rw[perms_ok_def, SexpProgTheory.sexp_to_pretty_string_v_def,
     astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_append_aux_v[simp]:
  perms_ok ps std_prelude$append_aux_v
Proof
  rw[perms_ok_def, std_preludeTheory.append_aux_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_append_v[simp]:
  perms_ok ps std_prelude$append_v
Proof
  rw[perms_ok_def, std_preludeTheory.append_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_sexp_to_app_list_v[simp]:
  perms_ok ps sexp_to_app_list_v
Proof
  rw[perms_ok_def, SexpProgTheory.sexp_to_app_list_v_def,
     astTheory.pat_bindings_def, perms_ok_env_def] \\ gvs []
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_sexps_to_app_list_v[simp]:
  perms_ok ps sexps_to_app_list_v
Proof
  rw[perms_ok_def, SexpProgTheory.sexps_to_app_list_v_def,
     astTheory.pat_bindings_def, perms_ok_env_def] \\ gvs []
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_sexp_to_string_v[simp]:
  perms_ok ps sexp_to_string_v
Proof
  rw[perms_ok_def, SexpProgTheory.sexp_to_string_v_def,
     astTheory.pat_bindings_def, perms_ok_env_def] \\ gvs []
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_is_binder_v[simp]:
  perms_ok ps is_binder_v
Proof
  rw[perms_ok_def, is_binder_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_infix_prec_v[simp]:
  perms_ok ps infix_prec_v
Proof
  rw[perms_ok_def, infix_prec_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_name_text_v[simp]:
  perms_ok ps name_text_v
Proof
  rw[perms_ok_def, name_text_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_paren_v[simp]:
  perms_ok ps paren_v
Proof
  rw[perms_ok_def, paren_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_infix_text_v[simp]:
  perms_ok ps infix_text_v
Proof
  rw[perms_ok_def, infix_text_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_term_to_text_v[simp]:
  perms_ok ps term_to_text_v
Proof
  rw[perms_ok_def, term_to_text_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ gvs []
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_binder_text_v[simp]:
  perms_ok ps binder_text_v
Proof
  mp_tac perms_ok_term_to_text_v
  \\ rewrite_tac [perms_ok_def, term_to_text_v_def, binder_text_v_def]
QED

Theorem perms_ok_commas_v[simp]:
  perms_ok ps commas_v
Proof
  rw[perms_ok_def, commas_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_type_to_text_v[simp]:
  perms_ok ps type_to_text_v
Proof
  rw[perms_ok_def, type_to_text_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_type_decl_text_v[simp]:
  perms_ok ps type_decl_text_v
Proof
  rw[perms_ok_def, type_decl_text_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_type_params_v[simp]:
  perms_ok ps type_params_v
Proof
  rw[perms_ok_def, type_params_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_hyps_text_v[simp]:
  perms_ok ps hyps_text_v
Proof
  rw[perms_ok_def, hyps_text_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_thm_to_text_v[simp]:
  perms_ok ps thm_to_text_v
Proof
  rw[perms_ok_def, thm_to_text_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_is_def_v[simp]:
  perms_ok ps is_def_v
Proof
  rw[perms_ok_def, is_def_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_set_text_v[simp]:
  perms_ok ps set_text_v
Proof
  rw[perms_ok_def, set_text_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_update_to_text_v[simp]:
  perms_ok ps update_to_text_v
Proof
  rw[perms_ok_def, update_to_text_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_fields_alt_aux_v[simp]:
  perms_ok ps fields_alt_aux_v
Proof
  rw[perms_ok_def, StringProgTheory.fields_alt_aux_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_fields_v[simp]:
  perms_ok ps fields_v
Proof
  rw[perms_ok_def, StringProgTheory.fields_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_wrap_words_v[simp]:
  perms_ok ps wrap_words_v
Proof
  rw[perms_ok_def, wrap_words_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_wrap_v[simp]:
  perms_ok ps wrap_v
Proof
  rw[perms_ok_def, wrap_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_one_line_v[simp]:
  perms_ok ps one_line_v
Proof
  rw[perms_ok_def, one_line_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_comment_v[simp]:
  perms_ok ps comment_v
Proof
  rw[perms_ok_def, comment_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_thm_to_string_v[simp]:
  perms_ok ps thm_to_string_v
Proof
  rw[perms_ok_def, thm_to_string_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw [] \\ fs []
QED

Theorem perms_ok_funpow_v[simp]:
  perms_ok ps funpow_v
Proof
  rw[perms_ok_def, std_preludeTheory.funpow_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_app_type_v[simp]:
  perms_ok ps app_type_v
Proof
  rw[perms_ok_def, app_type_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_num2bit_v[simp]:
  perms_ok ps num2bit_v
Proof
  rw[perms_ok_def, num2bit_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_cv2term_v[simp]:
  perms_ok ps cv2term_v
Proof
  rw[perms_ok_def, cv2term_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_safemod_v[simp]:
  perms_ok ps safemod_v
Proof
  rw[perms_ok_def, safemod_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_safediv_v[simp]:
  perms_ok ps safediv_v
Proof
  rw[perms_ok_def, safediv_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED
Theorem perms_ok_alookup_v[simp]:
  perms_ok ps ListProg$alookup_v
Proof
  rw[perms_ok_def, ListProgTheory.alookup_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_zip_v[simp]:
  perms_ok ps ListProg$zip_v
Proof
  rw[perms_ok_def, ListProgTheory.zip_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_option_v[simp]:
  perms_ok ps option_v
Proof
  rw[perms_ok_def, option_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_check_v[simp]:
  perms_ok ps check_v
Proof
  rw[perms_ok_def, check_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_get_code_v[simp]:
  perms_ok ps get_code_v
Proof
  rw[perms_ok_def, get_code_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ gs [] \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw[]
QED

Theorem perms_ok_env_lookup_v[simp]:
  perms_ok ps env_lookup_v
Proof
  rw[perms_ok_def, env_lookup_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ gs [] \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw[]
QED

Theorem perms_ok_exec_v[simp]:
  perms_ok ps exec_v
Proof
  rw[perms_ok_def, exec_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ gs [] \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw[]
QED

Theorem perms_ok_cv_t_v[simp]:
  perms_ok ps cv_t_v
Proof
  mp_tac candle_kernelProgTheory.cv_t_v_thm
  \\ qabbrev_tac ‘a = cv_t_v’ \\ EVAL_TAC
  \\ rw[perms_ok_def, astTheory.pat_bindings_def, perms_ok_env_def]
QED

Theorem perms_ok_cv_f_v[simp]:
  perms_ok ps cv_f_v
Proof
  mp_tac candle_kernelProgTheory.cv_f_v_thm
  \\ qabbrev_tac ‘a = cv_f_v’ \\ EVAL_TAC
  \\ rw[perms_ok_def, astTheory.pat_bindings_def, perms_ok_env_def]
QED

Theorem perms_ok_to_num_v[simp]:
  perms_ok ps to_num_v
Proof
  rw[perms_ok_def, to_num_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ gs [] \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw[]
QED

Theorem perms_ok_monop_fst_v[simp]:
  perms_ok ps monop_fst_v
Proof
  rw[perms_ok_def, monop_fst_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ gs [] \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw[]
QED

Theorem perms_ok_monop_snd_v[simp]:
  perms_ok ps monop_snd_v
Proof
  rw[perms_ok_def, monop_snd_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ gs [] \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw[]
QED

Theorem perms_ok_monop_ispair_v[simp]:
  perms_ok ps monop_ispair_v
Proof
  rw[perms_ok_def, monop_ispair_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ gs [] \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw[]
QED

Theorem perms_ok_monop_v[simp]:
  perms_ok ps monop_v
Proof
  rw[perms_ok_def, monop_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ gs [] \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw[]
QED

Theorem perms_ok_binop_add_v[simp]:
  perms_ok ps binop_add_v
Proof
  rw[perms_ok_def, binop_add_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ gs [] \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw[]
QED

Theorem perms_ok_binop_sub_v[simp]:
  perms_ok ps binop_sub_v
Proof
  rw[perms_ok_def, binop_sub_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ gs [] \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw[]
QED

Theorem perms_ok_binop_mul_v[simp]:
  perms_ok ps binop_mul_v
Proof
  rw[perms_ok_def, binop_mul_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ gs [] \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw[]
QED

Theorem perms_ok_binop_div_v[simp]:
  perms_ok ps binop_div_v
Proof
  rw[perms_ok_def, binop_div_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ gs [] \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw[]
QED

Theorem perms_ok_binop_mod_v[simp]:
  perms_ok ps binop_mod_v
Proof
  rw[perms_ok_def, binop_mod_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ gs [] \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw[]
QED

Theorem perms_ok_binop_eq_v[simp]:
  perms_ok ps binop_eq_v
Proof
  rw[perms_ok_def, binop_eq_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ gs [] \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw[]
QED

Theorem perms_ok_binop_less_v[simp]:
  perms_ok ps binop_less_v
Proof
  rw[perms_ok_def, binop_less_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ gs [] \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw[]
QED

Theorem perms_ok_binop_v[simp]:
  perms_ok ps binop_v
Proof
  rw[perms_ok_def, binop_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ gs [] \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw[]
QED

Theorem perms_ok_findi_1_v[simp]:
  perms_ok ps findi_1_v
Proof
  rw[perms_ok_def, findi_1_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ gs [] \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw[]
QED

Theorem perms_ok_to_ce_v[simp]:
  perms_ok ps to_ce_v
Proof
  rw[perms_ok_def, to_ce_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ gs [] \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw[]
QED

Theorem perms_ok_rev_v[simp]:
  perms_ok ps ListProg$rev_v
Proof
  rw[perms_ok_def, ListProgTheory.rev_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ gs [] \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw[]
QED

Theorem perms_ok_reverse_v[simp]:
  perms_ok ps ListProg$reverse_v
Proof
  rw[perms_ok_def, ListProgTheory.reverse_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ gs [] \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw[]
QED

Theorem perms_ok_prune_data[simp]:
  perms_ok ps eta_prop_v ∧ perms_ok ps select_prop_v ∧ perms_ok ps choice_basis_v
Proof
  simp (map (MATCH_MP TERM_TYPE_perms_ok) [eta_prop_v_thm, select_prop_v_thm])
  >> assume_tac choice_basis_v_thm
  >> drule_at_then Any irule LIST_TYPE_perms_ok
  >> metis_tac[UPDATE_TYPE_perms_ok]
QED

Theorem perms_ok_prune_helpers[simp]:
  perms_ok ps type_deps_v ∧ perms_ok ps introduces_v ∧
  perms_ok ps protected_count_v ∧ perms_ok ps simple_drop_v ∧
  perms_ok ps non_subtype_v ∧ perms_ok ps ground_type_v ∧
  perms_ok ps has_basis_v ∧ perms_ok ps may_drop_v
Proof
  rw[perms_ok_def, astTheory.pat_bindings_def, perms_ok_env_def,
     type_deps_v_def, introduces_v_def, protected_count_v_def,
     simple_drop_v_def, non_subtype_v_def, ground_type_v_def,
     has_basis_v_def, may_drop_v_def]
  >> pop_assum mp_tac >> eval_nsLookup_tac >> rw [] >> fs []
QED

Theorem perms_ok_prune_terms[simp]:
  perms_ok ps term_deps_v ∧ perms_ok ps ground_term_v ∧
  perms_ok ps before_subtypes_v
Proof
  rw[perms_ok_def, astTheory.pat_bindings_def, perms_ok_env_def,
     term_deps_v_def, ground_term_v_def, before_subtypes_v_def]
  >> pop_assum mp_tac >> eval_nsLookup_tac >> rw [] >> fs []
QED

Theorem perms_ok_prune_updates[simp]:
  perms_ok ps update_deps_v ∧ perms_ok ps sequent_deps_v ∧
  perms_ok ps supported_v
Proof
  rw[perms_ok_def, astTheory.pat_bindings_def, perms_ok_env_def,
     update_deps_v_def, sequent_deps_v_def, supported_v_def]
  >> pop_assum mp_tac >> eval_nsLookup_tac >> rw [] >> fs []
QED

Theorem perms_ok_prune[simp]:
  perms_ok ps good_axioms_v ∧ perms_ok ps prune_v
Proof
  rw[perms_ok_def, astTheory.pat_bindings_def, perms_ok_env_def,
     good_axioms_v_def, prune_v_def]
  >> pop_assum mp_tac >> eval_nsLookup_tac >> rw [] >> fs []
QED

Theorem perms_ok_shrink_context_v[simp]:
  perms_ok ps shrink_context_v
Proof
  rw[perms_ok_def, astTheory.pat_bindings_def, perms_ok_env_def,
     shrink_context_v_def]
  >> pop_assum mp_tac >> eval_nsLookup_tac >> rw [] >> fs []
QED

Theorem perms_ok_prune_context_v[simp]:
  perms_ok ps prune_context_v
Proof
  rw[perms_ok_def, astTheory.pat_bindings_def, perms_ok_env_def,
     prune_context_v_def]
  >> pop_assum mp_tac >> eval_nsLookup_tac >> rw [] >> fs []
QED

Theorem perms_ok_compile_to_ce_v[simp]:
  perms_ok ps compile_to_ce_v
Proof
  rw[perms_ok_def, compile_to_ce_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ gs [] \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw[]
QED

Theorem perms_ok_build_funs_v[simp]:
  perms_ok ps build_funs_v
Proof
  rw[perms_ok_def, build_funs_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ gs [] \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw[]
QED

Theorem perms_ok_compute_thms_v[simp]:
  perms_ok ps compute_thms_v
Proof
  irule LIST_TYPE_THM_perms_ok
  \\ irule_at Any compute_thms_v_thm
QED

Theorem perms_ok_compute_init_v[simp]:
  perms_ok ps compute_init_v
Proof
  rw[perms_ok_def, compute_init_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_list_dest_comb_v[simp]:
  perms_ok ps list_dest_comb_v
Proof
  once_rewrite_tac [list_dest_comb_v_def]
  \\ rw[perms_ok_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw[]
QED

Theorem perms_ok_mapoption_v[simp]:
  perms_ok ps mapoption_v
Proof
  rw[perms_ok_def, mapoption_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw[]
QED

Theorem perms_ok_i_v[simp]:
  perms_ok ps i_v
Proof
  rw[perms_ok_def, std_preludeTheory.i_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw[]
QED

Theorem perms_ok_dest_num_v[simp]:
  perms_ok ps dest_num_v
Proof
  rw[perms_ok_def, dest_num_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_dest_numeral_v[simp]:
  perms_ok ps dest_numeral_v
Proof
  rw[perms_ok_def, dest_numeral_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_dest_binary_v[simp]:
  perms_ok ps dest_binary_v
Proof
  rw[perms_ok_def, dest_binary_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_dest_numeral_opt_v[simp]:
  perms_ok ps dest_numeral_opt_v
Proof
  rw[perms_ok_def, dest_numeral_opt_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_hd_v[simp]:
  perms_ok ps ListProg$hd_v
Proof
  rw[perms_ok_def, ListProgTheory.hd_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_dest_cexp_v[simp]:
  perms_ok ps dest_cexp_v
Proof
  once_rewrite_tac [dest_cexp_v_def]
  \\ rw[perms_ok_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw[]
QED

Theorem perms_ok_check_cexp_closed_v[simp]:
  perms_ok ps check_cexp_closed_v
Proof
  rw[perms_ok_def, check_cexp_closed_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_map_2_v[simp]:
  perms_ok ps map_2_v
Proof
  rw[perms_ok_def, map_2_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_all_distinct_v[simp]:
  perms_ok ps ListProg$all_distinct_v
Proof
  rw[perms_ok_def, ListProgTheory.all_distinct_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_check_var_v[simp]:
  perms_ok ps check_var_v
Proof
  rw[perms_ok_def, check_var_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_var_list_v[simp]:
  perms_ok ps var_list_v
Proof
  rw[perms_ok_def, var_list_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_check_eqn_v[simp]:
  perms_ok ps check_eqn_v
Proof
  rw[perms_ok_def, check_eqn_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_const_list_v[simp]:
  perms_ok ps const_list_v
Proof
  rw[perms_ok_def, const_list_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_check_consts_v[simp]:
  perms_ok ps check_consts_v
Proof
  rw[perms_ok_def, check_consts_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_compute_default_clock_v[simp]:
  perms_ok ps compute_default_clock_v
Proof
  assume_tac compute_default_clock_v_thm
  \\ gs [computeTheory.compute_default_clock, ml_translatorTheory.NUM_def,
         ml_translatorTheory.INT_def, perms_ok_def]
QED

Theorem perms_ok_bool_ty_v[simp]:
  perms_ok kernel_perms bool_ty_v
Proof
  assume_tac $ (bool_ty_v_thm |> CONV_RULE EVAL) >> fs []
  >> rw [perms_ok_def]
QED

Theorem perms_ok_aty_v[simp]:
  perms_ok kernel_perms aty_v
Proof
  assume_tac $ (aty_v_thm |> CONV_RULE EVAL) >> fs []
  >> rw [perms_ok_def]
QED

(* Functions translated with 'm_translate' should be proved for kernel_perms *)

Theorem perms_ok_the_type_constants[simp]:
  perms_ok kernel_perms the_type_constants
Proof
  rw[perms_ok_def, the_type_constants_def]
  \\ rw[kernel_perms_def, kernel_locs_def, the_type_constants_def]
QED

Theorem perms_ok_the_term_constants[simp]:
  perms_ok kernel_perms the_term_constants
Proof
  rw[perms_ok_def, the_term_constants_def]
  \\ rw[kernel_perms_def, kernel_locs_def, the_term_constants_def]
QED

Theorem perms_ok_the_axioms[simp]:
  perms_ok kernel_perms the_axioms
Proof
  rw[perms_ok_def, the_axioms_def]
  \\ rw[kernel_perms_def, kernel_locs_def, the_axioms_def]
QED

Theorem perms_ok_constants_v[simp]:
  perms_ok kernel_perms constants_v
Proof
  rw[perms_ok_def, constants_v_def, astTheory.pat_bindings_def]
  \\ rw[perms_ok_env_def] \\ pop_assum mp_tac
  \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_types_v[simp]:
  perms_ok kernel_perms types_v
Proof
  rw[perms_ok_def, types_v_def, astTheory.pat_bindings_def]
  \\ rw[perms_ok_env_def] \\ pop_assum mp_tac
  \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_axioms_v[simp]:
  perms_ok kernel_perms axioms_v
Proof
  rw[perms_ok_def, axioms_v_def, astTheory.pat_bindings_def]
  \\ rw[perms_ok_env_def] \\ pop_assum mp_tac
  \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_get_type_arity_v[simp]:
  perms_ok kernel_perms get_type_arity_v
Proof
  rw[perms_ok_def, get_type_arity_v_def, perms_ok_env_def]
  \\ pop_assum mp_tac
  \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_mk_type_v[simp]:
  perms_ok kernel_perms mk_type_v
Proof
  rw[perms_ok_def, mk_type_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_mk_fun_ty_v[simp]:
  perms_ok kernel_perms mk_fun_ty_v
Proof
  rw[perms_ok_def, mk_fun_ty_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_type_of_v[simp]:
  perms_ok kernel_perms type_of_v
Proof
  rw[perms_ok_def, type_of_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_call_type_of_v[simp]:
  perms_ok kernel_perms call_type_of_v
Proof
  rw[perms_ok_def, call_type_of_v_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_get_const_type_v[simp]:
  perms_ok kernel_perms get_const_type_v
Proof
  rw[perms_ok_def, get_const_type_v_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_mk_const_v[simp]:
  perms_ok kernel_perms mk_const_v
Proof
  rw[perms_ok_def, mk_const_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_mk_comb_v[simp]:
  perms_ok kernel_perms mk_comb_v
Proof
  rw[perms_ok_def, mk_comb_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_mk_eq_v[simp]:
  perms_ok kernel_perms mk_eq_v
Proof
  rw[perms_ok_def, mk_eq_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_safe_mk_eq_v[simp]:
  perms_ok kernel_perms safe_mk_eq_v
Proof
  rw [perms_ok_def, safe_mk_eq_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_mk_comb_1_v[simp]:
  perms_ok kernel_perms mk_comb_1_v
Proof
  rw[perms_ok_def, mk_comb_1_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_refl_v[simp]:
  perms_ok kernel_perms refl_v
Proof
  rw[perms_ok_def, refl_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw[]
QED

Theorem perms_ok_assume_v[simp]:
  perms_ok kernel_perms assume_v
Proof
  rw[perms_ok_def, assume_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac \\ rw[]
QED

Theorem perms_ok_deduct_antisym_rule_v[simp]:
  perms_ok kernel_perms deduct_antisym_rule_v
Proof
  rw[perms_ok_def, deduct_antisym_rule_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_vsubst_v[simp]:
  perms_ok kernel_perms vsubst_v
Proof
  rw[perms_ok_def, vsubst_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_inst_1_v[simp]:
  perms_ok kernel_perms inst_1_v
Proof
  rw[perms_ok_def, inst_1_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_beta_v[simp]:
  perms_ok kernel_perms beta_v
Proof
  rw[perms_ok_def, beta_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_trans_v[simp]:
  perms_ok kernel_perms trans_v
Proof
  rw[perms_ok_def, trans_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_abs_v[simp]:
  perms_ok kernel_perms abs_v
Proof
  rw[perms_ok_def, abs_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_check_for_dups_v[simp]:
  perms_ok ps check_for_dups_v
Proof
  rw[perms_ok_def, check_for_dups_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_add_constants_v[simp]:
 perms_ok kernel_perms add_constants_v
Proof
  rw[perms_ok_def, add_constants_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ TRY(pop_assum mp_tac \\ eval_nsLookup_tac)
  \\ rw[] \\ rw[kernel_perms_def]
QED

Theorem perms_ok_the_context[simp]:
  perms_ok kernel_perms the_context
Proof
  rw[the_context_def, perms_ok_def, kernel_perms_def, kernel_locs_def]
QED

Theorem perms_ok_add_def_v[simp]:
  perms_ok kernel_perms add_def_v
Proof
  rw[perms_ok_def, add_def_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ TRY(pop_assum mp_tac \\ CONV_TAC(DEPTH_CONV nsLookup_conv))
  \\ rw[] \\ rw[kernel_perms_def]
QED

Theorem perms_ok_new_constant_v[simp]:
 perms_ok kernel_perms new_constant_v
Proof
  rw[perms_ok_def, new_constant_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_add_type_v[simp]:
  perms_ok kernel_perms add_type_v
Proof
  rw[perms_ok_def, add_type_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ TRY(pop_assum mp_tac \\ eval_nsLookup_tac)
  \\ rw[] \\ rw[kernel_perms_def]
QED

Theorem perms_ok_new_type_v[simp]:
  perms_ok kernel_perms new_type_v
Proof
  rw[perms_ok_def, new_type_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_call_new_type_v[simp]:
  perms_ok kernel_perms call_new_type_v
Proof
  rw[perms_ok_def, call_new_type_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_new_axiom_v[simp]:
 perms_ok kernel_perms new_axiom_v
Proof
  rw[perms_ok_def, new_axiom_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ TRY(pop_assum mp_tac \\ eval_nsLookup_tac)
  \\ rw[] \\ rw[kernel_perms_def]
QED

Theorem perms_ok_new_specification_v[simp]:
 perms_ok kernel_perms new_specification_v
Proof
  rw[perms_ok_def, new_specification_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_new_basic_definition_v[simp]:
 perms_ok kernel_perms new_basic_definition_v
Proof
  rw[perms_ok_def, new_basic_definition_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[] \\ rw[kernel_perms_def]
QED

Theorem perms_ok_new_basic_type_definition_v[simp]:
 perms_ok kernel_perms new_basic_type_definition_v
Proof
  rw[perms_ok_def, new_basic_type_definition_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_compute_add_v[simp]:
  perms_ok kernel_perms compute_add_v
Proof
  rw[perms_ok_def, compute_add_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

Theorem perms_ok_compute_v[simp]:
  perms_ok kernel_perms compute_v
Proof
  rw[perms_ok_def, compute_v_def, astTheory.pat_bindings_def, perms_ok_env_def]
  \\ pop_assum mp_tac \\ eval_nsLookup_tac
  \\ rw[]
QED

(*
Theorem perms_ok_member_v:
  perms_ok ps member_v
Proof
  rw [member_v_def, perms_ok_def, perms_ok_exp_def,
      astTheory.pat_bindings_def]
  \\ qmatch_goalsub_abbrev_tac ‘perms_ok_env ps fvs’
  \\ ‘fvs = EMPTY’
    by (rw [Abbr ‘fvs’, EXTENSION, astTheory.pat_bindings_def]
        \\ rw [DISJ_EQ_IMP, EQ_IMP_THM] \\ gs [])
  \\ gs [perms_ok_env_def]
QED

Theorem perms_ok_list_union_v:
  perms_ok ps list_union_v
Proof
  rw [list_union_v_def, perms_ok_def, perms_ok_exp_def,
      astTheory.pat_bindings_def]
  \\ qmatch_goalsub_abbrev_tac ‘perms_ok_env ps fvs’
  \\ ‘fvs = {Short "member"}’
    by (rw [Abbr ‘fvs’, EXTENSION, astTheory.pat_bindings_def]
        \\ rw [DISJ_EQ_IMP, EQ_IMP_THM] \\ gs [])
  \\ gs [perms_ok_env_def]
  \\ CONV_TAC (DEPTH_CONV ml_progLib.nsLookup_conv) \\ simp []
  \\ CONV_TAC (DEPTH_CONV ml_progLib.nsLookup_conv) \\ simp []
  \\ simp [perms_ok_member_v]
QED

Theorem perms_ok_conj_v:
  perms_ok ps conj_v
Proof
  rw [conj_v_def, perms_ok_def, perms_ok_exp_def]
  \\ qmatch_goalsub_abbrev_tac ‘perms_ok_env ps fvs’
  \\ ‘fvs = {Short "list_union"}’
    by (rw [Abbr ‘fvs’, EXTENSION, astTheory.pat_bindings_def]
        \\ rw [DISJ_EQ_IMP, EQ_IMP_THM] \\ gs [])
  \\ gs [perms_ok_env_def]
  \\ CONV_TAC (DEPTH_CONV ml_progLib.nsLookup_conv) \\ simp []
  \\ CONV_TAC (DEPTH_CONV ml_progLib.nsLookup_conv) \\ simp []
  \\ simp [perms_ok_list_union_v]
QED

Theorem perms_ok_disj1_v:
  perms_ok ps disj1_v
Proof
  rw [disj1_v_def, perms_ok_def, perms_ok_exp_def]
  \\ qmatch_goalsub_abbrev_tac ‘perms_ok_env ps fvs’
  \\ ‘fvs = EMPTY’
    by (rw [Abbr ‘fvs’, EXTENSION, astTheory.pat_bindings_def]
        \\ rw [DISJ_EQ_IMP, EQ_IMP_THM] \\ gs []
        \\ CCONTR_TAC \\ gs [])
  \\ gs [perms_ok_env_def]
QED
*)

Theorem evaluate_kernel_perms_lemma[local]:
  ∀ps.
    evaluate s env [exp] = (s',res) ∧
    perms_ok_exp ps exp ∧ perms_ok_env ps (freevars exp) env ∧ perms_ok_state ps s ∧
    DoFFI ∉ ps ∧ RefAlloc ∉ ps ∧ W8Alloc ∉ ps ⇒
    LENGTH s'.refs = LENGTH s.refs ∧
    s'.ffi = s.ffi ∧
    s'.eval_state = s.eval_state
Proof
  metis_tac [evaluate_perms_ok_exp]
QED

Theorem evaluate_kernel_perms =
  evaluate_kernel_perms_lemma
  |> Q.SPEC ‘kernel_perms’
  |> SIMP_RULE (srw_ss()) [kernel_perms_def]
  |> REWRITE_RULE [GSYM kernel_perms_def];

Theorem evaluate_empty_perms =
  evaluate_kernel_perms_lemma
  |> Q.SPEC ‘{}’
  |> SIMP_RULE (srw_ss()) [];
