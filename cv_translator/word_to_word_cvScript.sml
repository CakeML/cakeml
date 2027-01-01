(*
  Translation of the wordLang-to-wordLang passes that are shared by every target.
*)
Theory word_to_word_cv[no_sig_docs]
Ancestors
  mllist mergesort cv_std basis_cv backend backend_types_cv
Libs
  preamble cv_transLib

val _ = cv_memLib.use_long_names := true;

val _ = cv_trans word_instTheory.three_to_two_reg_def;
val _ = cv_trans word_instTheory.three_to_two_reg_prog_def;

Definition max_var_exp_list_def:
  max_var_exp_list ls = MAX_LIST (MAP max_var_exp ls)
End

Theorem max_var_exp_list_thm[local]:
  max_var_exp_list ([]:wordLang$exp list) = 0 ∧
  ∀e es:wordLang$exp list.
    max_var_exp_list (e::es) = MAX (max_var_exp e) (max_var_exp_list es)
Proof
  gvs [max_var_exp_list_def,MAX_LIST_def,MAX_DEF] \\ rw []
QED

Theorem max_var_exp_eq =
  CONJ wordLangTheory.max_var_exp_def max_var_exp_list_thm |> CONJUNCTS
  |> LIST_CONJ |> REWRITE_RULE [GSYM max_var_exp_list_def];

val _ = cv_auto_trans word_allocTheory.every_even_colour_def;
val _ = cv_auto_trans word_allocTheory.total_colour_def;
val _ = cv_trans word_allocTheory.numset_list_insert_def;

Definition check_partial_col'_def:
  check_partial_col' f xs t ft = check_partial_col (total_colour f) xs t ft
End

Definition check_col'_def:
  check_col' f t = check_col (total_colour f) t
End

Definition check_clash_tree'_def:
  check_clash_tree' f x live flive = check_clash_tree (total_colour f) x live flive
End

Definition apply_nummap_key'_def:
  apply_nummap_key' f = apply_nummap_key (total_colour f)
End

Definition apply_nummaps_key'_def:
  apply_nummaps_key' f = apply_nummaps_key (total_colour f)
End

Definition apply_colour_imm'_def:
  apply_colour_imm' f = apply_colour_imm (total_colour f)
End

Definition apply_colour_exp'_def:
  apply_colour_exp' f = apply_colour_exp (total_colour f)
End

Definition apply_colour_exp'_list_def:
  apply_colour_exp'_list f = MAP (λx. apply_colour_exp' f x)
End

Definition apply_colour_inst'_def:
  apply_colour_inst' f = apply_colour_inst (total_colour f)
End

Definition apply_colour'_def:
  apply_colour' f = apply_colour (total_colour f)
End

val defs = [GSYM check_partial_col'_def,
            GSYM check_col'_def,
            GSYM check_clash_tree'_def,
            GSYM apply_nummap_key'_def,
            GSYM apply_nummaps_key'_def,
            GSYM apply_colour_imm'_def,
            GSYM apply_colour_exp'_def,
            GSYM apply_colour_exp'_list_def,
            GSYM apply_colour_exp'_list_def |> SRULE [SF ETA_ss],
            GSYM apply_colour_inst'_def,
            GSYM apply_colour'_def]

val tm = “total_colour colour”
val f = mk_var("f",type_of tm)
fun set_f th = th |> CONJUNCTS
                  |> map (INST [f|->tm] o SPEC_ALL)
                  |> LIST_CONJ |> REWRITE_RULE defs

Theorem check_partial_col'_eq = reg_allocTheory.check_partial_col_def |> set_f
Theorem check_col'_eq = reg_allocTheory.check_col_def |> set_f
Theorem check_clash_tree'_eq = reg_allocTheory.check_clash_tree_def |> set_f
Theorem apply_colour'_eq = word_allocTheory.apply_colour_def |> set_f
Theorem apply_colour_inst'_eq = word_allocTheory.apply_colour_inst_def |> set_f
Theorem apply_colour_imm'_eq = word_allocTheory.apply_colour_imm_def |> set_f
Theorem apply_colour_nummap_key'_eq = word_allocTheory.apply_nummap_key_def
  |> ISPEC tm |> set_f
Theorem apply_colour_nummaps_key'_eq = word_allocTheory.apply_nummaps_key_def
  |> ISPEC tm |> set_f
Theorem apply_colour_exp'_eq =
  (CONJUNCTS word_allocTheory.apply_colour_exp_def @
   map (Q.ISPEC ‘apply_colour_exp' f’) (CONJUNCTS MAP))
  |> LIST_CONJ |> set_f

val new_P = “λn. m ≤ n:num”
val P = mk_var("P",type_of new_P)

Definition every_stack_var'_def:
  every_stack_var' m = every_stack_var ^new_P
End

Definition every_name'_def:
  every_name' m = every_name ^new_P
End

val P_defs = [GSYM every_stack_var'_def, GSYM every_name'_def]

fun set_P th = th |> CONJUNCTS
                  |> map (INST [P|->new_P] o SPEC_ALL)
                  |> LIST_CONJ |> PURE_REWRITE_RULE P_defs

Theorem every_stack_var'_eq = wordLangTheory.every_stack_var_def |> set_P;
Theorem every_name'_eq = wordLangTheory.every_name_def |> set_P;

Theorem oracle_colour_ok_eq = word_allocTheory.oracle_colour_ok_def
                                |> SRULE [Once LET_THM,GREATER_EQ]
                                |> REWRITE_RULE (defs @ P_defs);

val _ = every_name'_eq |> cv_auto_trans;

val _ = check_col'_eq |> cv_auto_trans;

val pre = check_partial_col'_eq |> cv_trans_pre "";
Theorem check_partial_col'_pre[cv_pre]:
  ∀colour v t ft. check_partial_col'_pre colour v t ft
Proof
  Induct_on ‘v’ \\ rw [] \\ simp [Once pre]
QED

val pre = check_clash_tree'_eq |> cv_auto_trans_pre "";
Theorem check_clash_tree'_pre[cv_pre]:
  ∀colour v live flive. check_clash_tree'_pre colour v live flive
Proof
  Induct_on ‘v’ \\ rw [] \\ simp [Once pre]
QED

val _ = cv_auto_trans apply_colour_nummap_key'_eq;
val _ = cv_auto_trans apply_colour_nummaps_key'_eq;

Definition get_reads_exp_list_def:
  get_reads_exp_list xs = FLAT (MAP get_reads_exp xs)
End

Theorem get_reads_exp_list_thm[local]:
  get_reads_exp_list ([]:wordLang$exp list) = [] ∧
  ∀x xs:wordLang$exp list.
    get_reads_exp_list (x::xs) = get_reads_exp x ++ get_reads_exp_list xs
Proof
  gvs [get_reads_exp_list_def]
QED

Theorem get_reads_exp_eq =
  CONJUNCTS (SRULE [GSYM get_reads_exp_list_def] word_allocTheory.get_reads_exp_def)
  @ CONJUNCTS get_reads_exp_list_thm |> LIST_CONJ;


Definition get_live_exps_def:
  get_live_exps ls = big_union (MAP get_live_exp ls)
End

Theorem get_live_exps_thm[local]:
  get_live_exps ([]:wordLang$exp list) = LN ∧
  get_live_exps (x::xs:wordLang$exp list) = union (get_live_exp x) (get_live_exps xs)
Proof
  gvs [get_live_exps_def,word_allocTheory.big_union_def]
QED

Theorem get_live_exp_eq[local] =
  CONJUNCTS word_allocTheory.get_live_exp_def
  @ CONJUNCTS get_live_exps_thm |> map GEN_ALL
  |> LIST_CONJ |> SRULE [GSYM get_live_exps_def];

val pre = cv_trans_pre "" get_live_exp_eq

Theorem word_alloc_get_live_exp_pre[cv_pre]:
  (∀v:wordLang$exp. word_alloc_get_live_exp_pre v) ∧
  (∀v:wordLang$exp list. get_live_exps_pre v)
Proof
  qsuff_tac ‘∀v:wordLang$exp. word_alloc_get_live_exp_pre v’
  >- (strip_tac \\ gvs [] \\ Induct \\ gvs [Once pre])
  \\ ho_match_mp_tac wordLangTheory.exp_induction \\ rw [] \\ simp [Once pre]
  \\ Induct_on ‘l’ \\ rw [] \\ simp [Once pre] \\ gvs []
QED

val _ = cv_trans word_instTheory.is_Lookup_CurrHeap_def;
val _ = cv_trans word_instTheory.pull_ops_def;

Definition pull_exp_list_def:
  pull_exp_list ls = MAP pull_exp ls
End

Theorem pull_exp_list_thm[local]:
  pull_exp_list ([]:wordLang$exp list) = [] ∧
  ∀x xs:wordLang$exp list.
    pull_exp_list (x::xs) = pull_exp x :: pull_exp_list xs
Proof
  gvs [pull_exp_list_def]
QED

Theorem pull_exp_eq =
  CONJUNCTS (CONJ word_instTheory.pull_exp_def pull_exp_list_thm) |> LIST_CONJ
  |> REWRITE_RULE [GSYM pull_exp_list_def]

Definition flatten_exp_list_def:
  flatten_exp_list ls = MAP flatten_exp ls
End

Theorem flatten_exp_list_thm[local]:
  flatten_exp_list ([]:wordLang$exp list) = [] ∧
  ∀x xs:wordLang$exp list.
    flatten_exp_list (x::xs) = flatten_exp x :: flatten_exp_list xs
Proof
  gvs [flatten_exp_list_def]
QED

Theorem flatten_exp_eq =
  CONJUNCTS (CONJ word_instTheory.flatten_exp_def flatten_exp_list_thm) |> LIST_CONJ
  |> REWRITE_RULE [GSYM flatten_exp_list_def]

val _ = word_cseTheory.empty_data_def |> CONV_RULE (RAND_CONV EVAL) |> cv_trans;
val _ = word_cseTheory.intToNum_def |> cv_trans;

Definition lookup_listCmp_def:
  lookup_listCmp = balanced_map$lookup listCmp
End

val _ = cv_trans (word_cseTheory.listCmp_def |> SRULE [GREATER_DEF]);

val lookup_listCmp_eq =
  balanced_mapTheory.lookup_def |> CONJUNCTS |> map (ISPEC “listCmp”) |> LIST_CONJ
    |> REWRITE_RULE [GSYM lookup_listCmp_def];

val pre = cv_trans_pre "" lookup_listCmp_eq;
Theorem lookup_listCmp_pre[cv_pre]:
  ∀k v. lookup_listCmp_pre k v
Proof
  Induct_on ‘v’ \\ gvs [] \\ simp [Once pre]
QED

Definition insert_listCmp_def:
  insert_listCmp = insert listCmp
End

val insert_listCmp_eq =
  balanced_mapTheory.insert_def |> CONJUNCTS |> map (ISPEC “listCmp”) |> LIST_CONJ
    |> REWRITE_RULE [GSYM insert_listCmp_def,balanced_mapTheory.singleton_def];

val pre = insert_listCmp_eq |> cv_trans_pre "";
Theorem insert_listCmp_pre[cv_pre]:
  ∀k v t. insert_listCmp_pre k v t
Proof
  Induct_on ‘t’ \\ simp [Once pre]
QED

val _ = cv_trans word_cseTheory.keep_data_def;
val _ = cv_auto_trans word_cseTheory.invalidate_data_def;
val _ = cv_trans word_cseTheory.invalidate_regs_def;
val _ = cv_trans word_cseTheory.register_read_def;
val _ = cv_trans word_cseTheory.register_reads_def;
val _ = cv_auto_trans word_cseTheory.canonicalRegs_def;
val _ = cv_trans word_cseTheory.canonicalRegs'_def;
val _ = cv_trans word_cseTheory.canonicalImmReg_def;
val _ = cv_trans word_cseTheory.canonicalImmReg'_def;
val _ = cv_auto_trans word_cseTheory.canonicalMultRegs_def;
val _ = cv_trans word_cseTheory.map_insert_def;
val _ = cv_auto_trans word_cseTheory.canonicalMoveRegs_def;
val _ = cv_trans word_cseTheory.canonicalArith_def;
val _ = cv_trans word_cseTheory.canonicalFp_def;
val _ = cv_trans word_cseTheory.shiftToNum_def;
val _ = cv_trans word_cseTheory.arithOpToNum_def;
val _ = cv_trans word_cseTheory.regImmToNumList_def;
val _ = cv_trans word_cseTheory.arithToNumList_def;
val _ = cv_auto_trans word_cseTheory.instToNumList_def;
val _ = cv_trans word_cseTheory.firstRegOfArith_def;
val _ = cv_trans word_cseTheory.arithWrites_def;
val _ = cv_trans word_cseTheory.arithReads_def;
val _ = cv_trans word_cseTheory.fpWrites_def;
val _ = cv_auto_trans (word_cseTheory.add_to_data_aux_def
                         |> SRULE [GSYM insert_listCmp_def,GSYM lookup_listCmp_def]);
val _ = cv_trans word_cseTheory.add_to_data_def;
val _ = cv_auto_trans (word_cseTheory.add_to_data_const_def
                         |> SRULE [GSYM insert_listCmp_def,GSYM lookup_listCmp_def]);
val _ = cv_trans word_cseTheory.memOpToNum_def;
val _ = cv_trans word_cseTheory.loadToNumList_def;
val _ = cv_auto_trans (word_cseTheory.add_to_load_aux_def
                         |> SRULE [GSYM insert_listCmp_def,GSYM lookup_listCmp_def]);
val _ = cv_trans word_cseTheory.can_mem_arith_def;
val _ = cv_trans word_cseTheory.is_store_def;
val _ = cv_auto_trans word_cseTheory.word_cseInst_def;
val _ = cv_trans word_cseTheory.dest_Var_def;
val _ = cv_auto_trans (word_cseTheory.bm_inter_eq_acc_def
                         |> SRULE [GSYM insert_listCmp_def,GSYM lookup_listCmp_def]);
val _ = cv_auto_trans word_cseTheory.bm_inter_eq_def;
val _ = cv_auto_trans word_cseTheory.merge_data_def;

val pre = cv_auto_trans_pre "" word_cseTheory.word_cse_def;
Theorem word_cse_word_cse_pre[cv_pre,local]:
  ∀data v. word_cse_word_cse_pre data v
Proof
  qsuff_tac ‘∀v data. word_cse_word_cse_pre data v’ >- gvs []
  \\ Induct \\ rpt strip_tac \\ simp [Once pre]
QED

val _ = cv_trans word_cseTheory.word_common_subexp_elim_def;

val _ = word_allocTheory.next_var_rename_def |> cv_trans;
val _ = word_allocTheory.list_next_var_rename_def |> cv_trans;
val _ = word_allocTheory.even_list_def |> cv_auto_trans;
val _ = word_allocTheory.option_lookup_def |> cv_trans;

Definition ssa_cc_trans_exp_list_def:
  ssa_cc_trans_exp_list t =  MAP (ssa_cc_trans_exp t)
End

Theorem list_thm[local]:
  (∀t. ssa_cc_trans_exp_list t ([]:wordLang$exp list) = []) ∧
  ∀x (xs:wordLang$exp list) t.
    ssa_cc_trans_exp_list t (x::xs) = ssa_cc_trans_exp t x :: ssa_cc_trans_exp_list t xs
Proof
  gvs [ssa_cc_trans_exp_list_def]
QED

Theorem ssa_cc_trans_exp_eq =
  CONJUNCTS (CONJ word_allocTheory.ssa_cc_trans_exp_def list_thm) |> LIST_CONJ
  |> SRULE [GSYM ssa_cc_trans_exp_list_def];

Definition const_fp_exp_list_def:
  const_fp_exp_list bits ls cs = MAP (λa. const_fp_exp bits a cs) ls
End

Theorem list_thm[local]:
  (∀bits cs. const_fp_exp_list bits ([]:wordLang$exp list) cs = []) ∧
  ∀x (xs:wordLang$exp list) bits cs.
    const_fp_exp_list bits (x::xs) cs = const_fp_exp bits x cs :: const_fp_exp_list bits xs cs
Proof
  gvs [const_fp_exp_list_def]
QED

Theorem const_fp_exp_eq =
  CONJUNCTS (CONJ word_simpTheory.const_fp_exp_def list_thm) |> LIST_CONJ
  |> SRULE [GSYM const_fp_exp_list_def];

val _ = word_simpTheory.dest_If_def |> cv_trans;
val _ = word_simpTheory.dest_If_Eq_Imm_def |> cv_trans;
val _ = word_simpTheory.dest_Seq_def |> cv_trans;
val _ = word_simpTheory.dest_Seq_Assign_Const_def |> cv_trans;
val _ = word_simpTheory.const_fp_move_cs_def |> cv_trans;

val pre = cv_trans_pre "" word_simpTheory.push_out_if_aux_def;

Theorem word_simp_push_out_if_aux_pre[cv_pre]:
  ∀p. word_simp_push_out_if_aux_pre p
Proof
  ho_match_mp_tac word_simpTheory.push_out_if_aux_ind>>
  rw[]>>simp[Once pre]
QED
val _ = word_simpTheory.push_out_if_def |> cv_trans;

val _ = cv_trans word_to_wordTheory.next_n_oracle_def;

val _ = wordLangTheory.max_var_inst_def |> cv_trans

val pre = max_var_exp_eq |> cv_trans_pre "";
Theorem wordLang_max_var_exp_pre[cv_pre]:
  (∀v. wordLang_max_var_exp_pre v) ∧
  (∀v. max_var_exp_list_pre v)
Proof
  qsuff_tac ‘∀v. wordLang_max_var_exp_pre v’
  >- (strip_tac \\ gvs [] \\ Induct \\ gvs [Once pre])
  \\ ho_match_mp_tac wordLangTheory.exp_induction \\ rw [] \\ simp [Once pre]
  \\ Induct_on ‘l’ \\ rw [] \\ simp [Once pre] \\ gvs []
QED

val _ = wordLangTheory.max_var_def |> cv_auto_trans;

val pre = every_stack_var'_eq |> cv_trans_pre "";
Theorem every_stack_var'_pre[cv_pre]:
  ∀v m. every_stack_var'_pre m v
Proof
  ho_match_mp_tac (wordLangTheory.every_stack_var_ind
    |> Q.SPEC ‘λx. Q’ |> SRULE [] |> GEN_ALL)
  \\ rw [] \\ simp [Once pre]
QED

val _ = apply_colour_imm'_eq |> cv_trans;
val _ = apply_colour_inst'_eq |> cv_trans;

val pre = apply_colour_exp'_eq |> cv_trans_pre "";
Theorem apply_colour_exp'_pre[cv_pre]:
  (∀v colour. apply_colour_exp'_pre colour v) ∧
  (∀v colour. apply_colour_exp'_list_pre colour v)
Proof
  qsuff_tac ‘∀v colour. apply_colour_exp'_pre colour v’
  >- (strip_tac \\ gvs [] \\ Induct \\ gvs [Once pre])
  \\ ho_match_mp_tac wordLangTheory.exp_induction \\ rw [] \\ simp [Once pre]
  \\ Induct_on ‘l’ \\ rw [] \\ simp [Once pre] \\ gvs []
QED

val pre = apply_colour'_eq |> cv_auto_trans_pre "";
Theorem apply_colour'_pre[cv_pre]:
  ∀v colour. apply_colour'_pre colour v
Proof
  ho_match_mp_tac (word_allocTheory.apply_colour_ind
                  |> Q.SPEC ‘λx. Q’ |> SRULE [] |> GEN_ALL)
  \\ rw [] \\ simp [Once pre]
QED

val _ = oracle_colour_ok_eq |> cv_auto_trans;

val pre = get_reads_exp_eq |> cv_trans_pre "";
Theorem word_alloc_get_reads_exp_pre[cv_pre]:
  (∀v. word_alloc_get_reads_exp_pre v) ∧
  (∀v. get_reads_exp_list_pre v)
Proof
  qsuff_tac ‘∀v. word_alloc_get_reads_exp_pre v’
  >- (strip_tac \\ gvs [] \\ Induct \\ gvs [Once pre])
  \\ ho_match_mp_tac wordLangTheory.exp_induction \\ rw [] \\ simp [Once pre]
  \\ Induct_on ‘l’ \\ rw [] \\ simp [Once pre] \\ gvs []
QED

val _ = word_allocTheory.get_delta_inst_def |> cv_trans;
val _ = word_allocTheory.get_clash_tree_def |> cv_trans;
val _ = word_removeTheory.remove_must_terminate_def |> cv_trans;

val pre = word_allocTheory.remove_dead_def |> cv_auto_trans_pre "";
Theorem word_alloc_remove_dead_pre[cv_pre]:
  ∀bits v live nlive lt. word_alloc_remove_dead_pre bits v live nlive lt
Proof
  ho_match_mp_tac word_allocTheory.remove_dead_ind \\ rw [] \\ simp [Once pre]
QED

val _ = word_allocTheory.remove_dead_prog_def |> cv_trans;

val _ = word_instTheory.op_consts_def |> cv_trans;

val _ = word_instTheory.reduce_const_def |> cv_auto_trans;

val _ = cv_auto_trans word_simpTheory.int_op_def;

val pre = word_instTheory.optimize_consts_def |> cv_auto_trans_pre "";
Theorem optimize_consts_pre:
  ∀op ls. op ≠ Sub ⇒ word_inst_optimize_consts_pre op ls
Proof
  simp [Once pre]
  \\ gvs [word_simpTheory.int_op_def |> oneline, AllCaseEqs()]
  \\ rw [] \\ gvs []
  \\ Cases_on ‘PARTITION is_const ls’ \\ gvs []
  \\ Cases_on ‘op’ \\ gvs []
QED

val _ = word_instTheory.convert_sub_def |> cv_auto_trans;

val pre = pull_exp_eq |> cv_trans_pre "";
Theorem word_inst_pull_exp_pre[cv_pre]:
  (∀v. word_inst_pull_exp_pre v) ∧
  (∀v. pull_exp_list_pre v)
Proof
  qsuff_tac ‘∀v. word_inst_pull_exp_pre v’
  >- (strip_tac \\ gvs [] \\ Induct \\ gvs [Once pre])
  \\ ho_match_mp_tac wordLangTheory.exp_induction \\ rw [] \\ simp [Once pre]
  \\ ‘pull_exp_list_pre l’
       by (Induct_on ‘l’ \\ rw [] \\ simp [Once pre] \\ gvs [])
  \\ rw [] \\ gvs [] \\ irule optimize_consts_pre \\ gvs []
QED

val pre = flatten_exp_eq |> cv_trans_pre "";
Theorem word_inst_flatten_exp_pre[cv_pre]:
  (∀v. word_inst_flatten_exp_pre v) ∧
  (∀v. flatten_exp_list_pre v)
Proof
  qsuff_tac
    ‘∀n. (∀v. exp_size v = n ⇒ word_inst_flatten_exp_pre v) ∧
         (∀v. list_size (exp_size) v = n ⇒ flatten_exp_list_pre v)’
  >- metis_tac []
  \\ completeInduct_on ‘n’ \\ reverse (rw []) \\ gvs [PULL_FORALL]
  \\ simp [Once pre]
QED


val _ = word_allocTheory.limit_var_def |> cv_trans;
val _ = word_allocTheory.setup_ssa_def |> cv_trans;
val _ = word_allocTheory.ssa_cc_trans_inst_def |> cv_trans;

val pre = ssa_cc_trans_exp_eq |> cv_trans_pre "";
Theorem word_alloc_ssa_cc_trans_exp_pre[cv_pre,local]:
  (∀v t. word_alloc_ssa_cc_trans_exp_pre t v) ∧
  (∀v t. ssa_cc_trans_exp_list_pre t v)
Proof
  qsuff_tac ‘∀v t. word_alloc_ssa_cc_trans_exp_pre t v’
  >- (strip_tac \\ gvs [] \\ Induct \\ gvs [Once pre])
  \\ ho_match_mp_tac wordLangTheory.exp_induction \\ rw [] \\ simp [Once pre]
  \\ Induct_on ‘l’ \\ rw [] \\ simp [Once pre] \\ gvs []
QED

val pre = word_allocTheory.ssa_cc_trans_def |> cv_auto_trans_pre "";
Theorem word_alloc_ssa_cc_trans_pre[cv_pre]:
  ∀bits v ssa na lt. word_alloc_ssa_cc_trans_pre bits v ssa na lt
Proof
  ho_match_mp_tac word_allocTheory.ssa_cc_trans_ind \\ rw[] \\ simp [Once pre]
QED

val _ = word_allocTheory.full_ssa_cc_trans_def |> cv_trans;

val _ = word_simpTheory.SmartSeq_def |> cv_trans;
val _ = word_simpTheory.Seq_assoc_def |> cv_trans;
val _ = word_simpTheory.const_fp_inst_cs_def |> cv_trans;
val _ = word_simpTheory.strip_const_def |> cv_trans;
val pre = cv_trans_pre "" word_simpTheory.int_unsigned_def;
Theorem word_simp_int_unsigned_pre[cv_pre]:
  ∀bits i. word_simp_int_unsigned_pre bits i
Proof
  simp [pre]
QED

val _ = cv_trans word_simpTheory.int_signed_def;
val pre = cv_trans_pre "" word_simpTheory.int_sh_def;
Theorem word_simp_int_sh_pre[cv_pre]:
  ∀bits sh i j. word_simp_int_sh_pre bits sh i j
Proof
  rw [pre] \\ Cases_on ‘sh’ \\ gvs []
QED

val _ = cv_trans word_simpTheory.int_cmp_def;

val pre = const_fp_exp_eq |> cv_auto_trans_pre "";
Theorem word_simp_const_fp_exp_pre[cv_pre,local]:
  (∀bits t v. word_simp_const_fp_exp_pre bits t v) ∧
  (∀bits t v. const_fp_exp_list_pre bits t v)
Proof
  qsuff_tac ‘∀bits t v. word_simp_const_fp_exp_pre bits t v’
  >- (strip_tac \\ gvs [] \\ gen_tac \\ Induct \\ gvs [Once pre])
  \\ gen_tac
  \\ ho_match_mp_tac wordLangTheory.exp_induction \\ rw [] \\ simp [Once pre]
  \\ Induct_on ‘l’ \\ rw [] \\ simp [Once pre] \\ gvs []
QED

val pre = word_simpTheory.const_fp_loop_def |> cv_auto_trans_pre "";
Theorem word_simp_const_fp_loop_pre[cv_pre,local]:
  ∀bits v cs. word_simp_const_fp_loop_pre bits v cs
Proof
  ho_match_mp_tac word_simpTheory.const_fp_loop_ind \\ rw[] \\ simp [Once pre]
QED

val _ = word_simpTheory.const_fp_def |> cv_trans;
val _ = word_simpTheory.is_simple_def |> cv_trans;
val _ = word_simpTheory.dest_Raise_num_def |> cv_trans;
val _ = word_simpTheory.try_if_hoist2_def |> cv_trans;
val _ = word_simpTheory.rewrite_duplicate_if_max_reassoc_def |> cv_trans;
val _ = word_simpTheory.try_if_hoist1_def |> cv_trans;
val _ = word_simpTheory.simp_duplicate_if_def |> cv_trans;
val _ = word_simpTheory.dest_Assign_And_def |> cv_trans;
val _ = word_simpTheory.use_test_def |> cv_trans;
val _ = word_simpTheory.simp_test_def |> cv_trans;
val _ = word_simpTheory.compile_exp_def |> cv_trans;

val _ = word_allocTheory.get_coalescecost_def |> cv_trans;
val _ = word_allocTheory.get_spillcost_def |> cv_trans;
val _ = word_allocTheory.canonize_moves_aux_def |> cv_trans;
val _ = word_allocTheory.heu_max_all_def |> cv_auto_trans;

val tm = word_allocTheory.canonize_moves_def
           |> concl |> find_term (can (match_term “sort _”)) |> rand;

Definition sort_canonize_def:
  sort_canonize ls =
    sort ^tm ls
End

Definition merge_tail_canonize_def:
  merge_tail_canonize b ls accl accr =
    merge_tail b ^tm ls accl accr
End

val merge_tail_eq = merge_tail_def
            |> CONJUNCTS |> map SPEC_ALL |> LIST_CONJ
            |> Q.GEN ‘R’ |> ISPEC tm |> SRULE [GSYM merge_tail_canonize_def]
            |> GEN_ALL |> SRULE [FORALL_PROD] |> SPEC_ALL

val pre = cv_trans_pre "" merge_tail_eq;

Theorem merge_tail_canonize_pre[cv_pre]:
  ∀negate v0 v acc. merge_tail_canonize_pre negate v0 v acc
Proof
  Induct_on`v` \\ rw[]
  >- simp[Once pre]
  \\ qid_spec_tac`acc`
  \\ Induct_on`v0` \\ rw[]
  >- simp[Once pre]
  \\ simp[Once pre]
  \\ rw[]
  \\ metis_tac[]
QED

Definition mergesortN_tail_canonize_def:
  mergesortN_tail_canonize b n ls =
    mergesortN_tail b ^tm n ls
End

val mergesortN_tail_eq = mergesortN_tail_def
            |> CONJUNCTS |> map SPEC_ALL |> LIST_CONJ
            |> Q.GEN ‘R’ |> ISPEC tm |> SRULE [GSYM mergesortN_tail_canonize_def, GSYM merge_tail_canonize_def]
            |> GEN_ALL |> SRULE [FORALL_PROD] |> SPEC_ALL;

Theorem c2b_b2c[local]:
  cv$c2b (b2c b) = b
Proof
  fs[cvTheory.b2c_if,cvTheory.c2b_def]
  \\ rw[]
QED

val pre = cv_auto_trans_pre_rec "" mergesortN_tail_eq
  (WF_REL_TAC ‘measure (cv_size o FST o SND)’ \\ rw []
   \\ rename1`_ < cv_size cvv`
   \\ Cases_on`cvv`
   \\ simp[GSYM cv_arithmetic_DIV2_thm]
   \\ rw[DIV2_def]
   \\ cv_termination_tac
   \\ fs[c2b_b2c]
   \\ intLib.ARITH_TAC);

Theorem mergesortN_tail_canonize_pre[cv_pre]:
  ∀negate n l. mergesortN_tail_canonize_pre negate n l
Proof
  completeInduct_on`n`>>
  rw[Once pre,DIV2_def]>>
  first_x_assum irule>>
  intLib.ARITH_TAC
QED

val pre = cv_auto_trans (sort_canonize_def |> SRULE [sort_def,mergesort_tail_def,GSYM mergesortN_tail_canonize_def]);

val res = word_allocTheory.canonize_moves_def |> SRULE[GSYM sort_canonize_def] |> cv_auto_trans

val _ = word_allocTheory.get_prefs_def |> cv_auto_trans;
val _ = word_allocTheory.add_occ_def |> cv_trans;

val lam = word_allocTheory.add_occ_exp_def |> SPEC_ALL |> concl |> find_term is_abs;

Definition add_occ_foldi_def:
  add_occ_foldi = foldi ^lam
End

val add_occ_foldi_eq = sptreeTheory.foldi_def
  |> CONJUNCTS |> map (ISPEC lam) |> LIST_CONJ
  |> REWRITE_RULE [GSYM add_occ_foldi_def] |> SIMP_RULE std_ss [];

val pre = cv_trans_pre "add_occ_foldi_pre" add_occ_foldi_eq;

Theorem add_occ_foldi_pre[cv_pre]:
  ∀a0 a1 a2. add_occ_foldi_pre a0 a1 a2
Proof
  Induct_on ‘a2’ \\ gvs [] \\ simp [Once pre]
QED

val _ = word_allocTheory.add_occ_exp_def
  |> REWRITE_RULE [GSYM add_occ_foldi_def] |> cv_trans;
val _ = word_allocTheory.get_heu_inst_def |> cv_trans;

val pre = word_allocTheory.get_heu_def |> cv_auto_trans_pre "";
Theorem word_alloc_get_heu_pre[cv_pre]:
  ∀fc v0 v. word_alloc_get_heu_pre fc v0 v
Proof
  simp [FORALL_PROD]
  \\ ho_match_mp_tac word_allocTheory.get_heu_ind \\ rw [] \\ simp [Once pre]
QED

val _ = word_allocTheory.get_heuristics_def |> cv_auto_trans;

val _ = cv_trans word_unreachTheory.dest_Seq_Move_def;
val _ = cv_auto_trans word_unreachTheory.merge_moves_def;
val _ = cv_trans word_unreachTheory.SimpSeq_def;
val _ = cv_trans word_unreachTheory.Seq_assoc_right_def;
val _ = cv_trans word_unreachTheory.remove_unreach_def;

val pre = cv_auto_trans_pre "" word_copyTheory.copy_prop_prog_def;

Theorem word_copy_copy_prop_prog_pre[cv_pre]:
  ∀v cs. word_copy_copy_prop_prog_pre v cs
Proof
  ho_match_mp_tac word_copyTheory.copy_prop_prog_ind >>
  rw[]>>
  simp[Once pre]
QED

val _ = cv_trans word_copyTheory.copy_prop_def;

val _ = cv_auto_trans word_allocTheory.get_stack_only_def;
