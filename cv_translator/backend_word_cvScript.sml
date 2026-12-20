(*
  Translate the shared backend for every target.
*)
Theory backend_word_cv[no_sig_docs]
Ancestors
  cv_std backend_cv to_data_cv backend int_bitwise
Libs
  preamble cv_transLib

val _ = cv_memLib.use_long_names := true;

Overload Num[local] = “cv$Num”;
Overload Pair[local] = “cv$Pair”;

(* Translate signed bitwise operations through their finite bit lists. *)
val _ = cv_trans int_bitwiseTheory.int_not_def;
val _ = cv_trans_rec int_bitwiseTheory.bits_of_num_def
  (WF_REL_TAC ‘measure cv$c2n’ \\ Cases \\ gvs [DIV_LT_X]
   \\ Cases_on ‘m’ \\ gvs []);
val _ = cv_auto_trans int_bitwiseTheory.bits_of_int_def;
val _ = cv_auto_trans int_bitwiseTheory.num_of_bits_def;
val _ = cv_auto_trans int_bitwiseTheory.int_of_bits_def;

Definition bits_and_def:
  bits_and p q = int_bitwise$bits_bitwise ($/\ : bool -> bool -> bool) p q
End
Definition bits_or_def:
  bits_or p q = int_bitwise$bits_bitwise ($\/ : bool -> bool -> bool) p q
End
Definition bits_xor_def:
  bits_xor p q = int_bitwise$bits_bitwise ($<> : bool -> bool -> bool) p q
End

fun prove_pre ind pre =
 let
  val goal = pre |> CONJUNCTS |> map (fn th =>
    let val (vs,eq) = strip_forall (concl th)
    in list_mk_forall (vs,lhs eq) end) |> list_mk_conj;
  val total = prove (goal,
    simp [FORALL_PROD] \\ ho_match_mp_tac ind \\ rw [] \\ simp [Once pre]);
  val name = pre |> CONJUNCTS |> hd |> SPEC_ALL |> concl |> lhs
    |> strip_comb |> fst |> dest_const |> fst;
 in save_thm (name ^ "[cv_pre]",total); () end;

fun translate_bits f def =
 let
  val ind = int_bitwiseTheory.bits_bitwise_ind
    |> INST_TYPE [alpha |-> “:bool”, beta |-> “:bool”, gamma |-> “:bool”]
    |> Q.SPEC ‘λf p q. P p q’ |> SRULE [] |> Q.GEN ‘P’;
  val equations = int_bitwiseTheory.bits_bitwise_def
  |> INST_TYPE [alpha |-> “:bool”, beta |-> “:bool”, gamma |-> “:bool”]
  |> CONJUNCTS
  |> map (INST [“f:bool -> bool -> bool” |-> f] o SPEC_ALL) |> LIST_CONJ
  |> REWRITE_RULE [GSYM def];
  val pre = cv_trans_pre_rec "" equations
    (WF_REL_TAC ‘measure (λ(p,q). cv_size p + cv_size q)’
     \\ cv_termination_tac);
 in
  prove_pre ind pre
 end;
val _ = translate_bits “$/\ : bool -> bool -> bool” bits_and_def;
val _ = translate_bits “$\/ : bool -> bool -> bool” bits_or_def;
val _ = translate_bits “$<> : bool -> bool -> bool” bits_xor_def;

val _ = cv_auto_trans (int_bitwiseTheory.int_and_def
  |> SRULE [FUN_EQ_THM,int_bitwiseTheory.int_bitwise_def,GSYM bits_and_def]);
val _ = cv_auto_trans (int_bitwiseTheory.int_or_def
  |> SRULE [FUN_EQ_THM,int_bitwiseTheory.int_bitwise_def,GSYM bits_or_def]);
val _ = cv_auto_trans (int_bitwiseTheory.int_xor_def
  |> SRULE [FUN_EQ_THM,int_bitwiseTheory.int_bitwise_def,GSYM bits_xor_def]);

val _ = data_to_wordTheory.SetBool_def |> SRULE [] |> cv_trans;
val _ = data_to_wordTheory.AssignCmp_def |> SRULE [] |> cv_trans;
val _ = stack_to_labTheory.compile_jump_def |> cv_trans;
val _ = stack_to_labTheory.is_Seq_def |> cv_trans;

val _ = stack_to_labTheory.is_loop_jump_def |> cv_trans;
val _ = stack_to_labTheory.loop_jump_target_def |> cv_trans;

val pre = stack_to_labTheory.flatten_def |> cv_trans_pre "";
Theorem stack_to_lab_flatten_pre[cv_pre,local]:
  ∀t p n m cs bs. stack_to_lab_flatten_pre t p n m cs bs
Proof
  ho_match_mp_tac stack_to_labTheory.flatten_ind \\ rw [] \\ simp [Once pre]
QED

val _ = stack_allocTheory.next_lab_def |> cv_trans;
val _ = stack_to_labTheory.blocks_aux_def |> cv_trans;
val _ = stack_to_labTheory.prog_to_section_def |> cv_trans;
val _ = stack_namesTheory.ri_find_name_def |> cv_trans;
val _ = stack_namesTheory.inst_find_name_def |> cv_trans;
val _ = stack_namesTheory.live_find_name_def |> cv_auto_trans;
val _ = stack_namesTheory.comp_def |> cv_trans;
val prog_spec = INST_TYPE [alpha |-> “:num”,beta |-> “:metadata”];
val _ = stack_namesTheory.prog_comp_def |> prog_spec |> cv_trans;
val _ = stack_namesTheory.compile_def |> prog_spec |> cv_auto_trans;
val _ = stack_removeTheory.word_offset_def |> cv_trans;
val _ = stack_removeTheory.store_offset_def |> cv_trans;
val _ = stack_removeTheory.halt_inst_def |> cv_trans;
val _ = stack_removeTheory.single_stack_alloc_def |> cv_auto_trans;
val _ = stack_removeTheory.stack_alloc_def |> cv_auto_trans;
val _ = stack_removeTheory.single_stack_free_def |> cv_auto_trans;
val _ = stack_removeTheory.stack_free_def |> cv_auto_trans;
val _ = stackLangTheory.list_Seq_def |> cv_trans;
val _ = stack_removeTheory.copy_each_def |> cv_trans;
val _ = stack_removeTheory.copy_loop_def |> cv_trans;
val _ = cv_trans_rec (stack_removeTheory.upshift_def)
 (WF_REL_TAC ‘measure $ cv$c2n o SND o SND’ \\ Cases \\ gvs [] \\ rw [] \\ gvs []);
val _ = cv_trans_rec (stack_removeTheory.downshift_def)
 (WF_REL_TAC ‘measure $ cv$c2n o SND o SND’ \\ Cases \\ gvs [] \\ rw [] \\ gvs []);
val _ = stack_removeTheory.stack_store_def |> cv_trans;
val _ = stack_removeTheory.stack_load_def |> cv_trans;
val _ = stack_removeTheory.add_reserved_def |> cv_trans;
val _ = stack_removeTheory.comp_def |> cv_trans;
val _ = stack_removeTheory.prog_comp_def |> prog_spec |> cv_trans;
val _ = stack_removeTheory.store_list_code_def |> cv_trans;
val _ = stack_removeTheory.init_memory_def |> cv_trans;
val _ = (stack_removeTheory.init_code_def
           |> SRULE [EVAL “REVERSE store_list”,stack_removeTheory.store_init_def,
                     APPLY_UPDATE_THM,miscTheory.UPDATE_LIST_def]) |> cv_trans
val _ = stack_removeTheory.malloc_lims_code_def
          |> SRULE [backend_commonTheory.word_shift_def] |> cv_trans;
val _ = stack_removeTheory.malloc_init_code_def |> cv_trans;
val _ = stack_removeTheory.init_check_def |> cv_trans;
val _ = stack_removeTheory.init_prog_def |> cv_trans;
val _ = stack_removeTheory.init_stubs_def |> cv_trans;
val _ = stack_removeTheory.compile_def |> cv_auto_trans;

val _ = stack_allocTheory.memcpy_code_def |> cv_trans;
val _ = stack_allocTheory.clear_top_inst_def |> cv_trans;
val _ = stack_allocTheory.word_gc_move_code_def |> cv_trans;
val _ = stack_allocTheory.word_gc_move_list_code_def |> cv_trans;
val _ = stack_allocTheory.word_gc_move_loop_code_def |> cv_trans;
val _ = stack_allocTheory.word_gc_move_bitmap_code_def |> cv_trans;
val _ = stack_allocTheory.word_gc_move_bitmaps_code_def |> cv_trans;
val _ = stack_allocTheory.word_gc_move_roots_bitmaps_code_def |> cv_trans;
val _ = stack_allocTheory.word_gen_gc_move_code_def |> cv_trans;
val _ = stack_allocTheory.word_gen_gc_partial_move_code_def |> cv_trans;
val _ = stack_allocTheory.word_gen_gc_move_bitmap_code_def |> cv_trans;
val _ = stack_allocTheory.word_gen_gc_partial_move_bitmap_code_def |> cv_trans;
val _ = stack_allocTheory.word_gen_gc_move_bitmaps_code_def |> cv_trans;
val _ = stack_allocTheory.word_gen_gc_partial_move_bitmaps_code_def |> cv_trans;
val _ = stack_allocTheory.word_gen_gc_move_roots_bitmaps_code_def |> cv_trans;
val _ = stack_allocTheory.word_gen_gc_partial_move_roots_bitmaps_code_def |> cv_trans;
val _ = stack_allocTheory.word_gen_gc_move_list_code_def |> cv_trans;
val _ = stack_allocTheory.word_gen_gc_partial_move_list_code_def |> cv_trans;
val _ = stack_allocTheory.word_gen_gc_move_data_code_def |> cv_trans;
val _ = stack_allocTheory.word_gen_gc_partial_move_ref_list_code_def |> cv_trans;
val _ = stack_allocTheory.word_gen_gc_partial_move_data_code_def |> cv_trans;
val _ = stack_allocTheory.word_gen_gc_move_refs_code_def |> cv_trans;
val _ = stack_allocTheory.word_gen_gc_move_loop_code_def |> cv_trans;
val _ = stack_allocTheory.word_gc_partial_or_full_def |> cv_trans;
val _ = stack_allocTheory.SetNewTrigger_def |> cv_trans;
val _ = stack_allocTheory.grow_halt_code_def |> cv_trans;
val _ = data_to_wordTheory.heap_grow_limit_def
          |> SRULE [data_to_wordTheory.max_heap_limit_def,
                    backend_commonTheory.word_shift_def] |> cv_trans;
val _ = data_to_wordTheory.malloc_heap_lim_def |> cv_trans;
val _ = stack_allocTheory.grow_len_code_def
          |> SRULE [backend_commonTheory.word_shift_def] |> cv_trans;
val _ = stack_allocTheory.grow_code_def |> cv_trans;
val _ = stack_allocTheory.word_gc_code_def |> cv_trans;
val _ = stack_allocTheory.stubs_def |> cv_auto_trans;
val _ = stack_allocTheory.stub_names_def |> cv_auto_trans;

val _ = stackLangTheory.store_consts_live_def |> cv_auto_trans;
val pre = stack_allocTheory.comp_def |> cv_trans_pre "";
Theorem stack_alloc_comp_pre[cv_pre,local]:
  ∀n m p. stack_alloc_comp_pre n m p
Proof
  ho_match_mp_tac stack_allocTheory.comp_ind \\ rw [] \\ simp [Once pre]
QED

val _ = stack_allocTheory.prog_comp_def
  |> INST_TYPE [alpha |-> “:metadata”] |> cv_trans;
val _ = stack_allocTheory.compile_def |> SRULE [stack_allocTheory.stubs_def]
                                                   |> cv_auto_trans;

val _ = stack_rawcallTheory.seq_stack_alloc_def |> cv_trans;
val _ = stack_rawcallTheory.collect_info_def |> cv_trans;
val _ = stack_rawcallTheory.dest_case_def |> cv_trans;
val _ = stack_rawcallTheory.comp_seq_def |> cv_trans;
val _ = stack_rawcallTheory.comp_def |> cv_trans;
val _ = stack_rawcallTheory.comp_top_def |> cv_trans;
val _ = stack_rawcallTheory.compile_def |> cv_auto_trans;
val _ = stack_to_labTheory.compile_def |> cv_auto_trans;
val _ = word_to_stackTheory.live_regs_def |> cv_auto_trans;
val _ = word_to_stackTheory.wReg1_def |> cv_trans;
val _ = word_to_stackTheory.wReg2_def |> cv_trans;
val _ = word_to_stackTheory.wStackLoad_def |> cv_trans;
val _ = word_to_stackTheory.wStackStore_def |> cv_trans;
val _ = word_to_stackTheory.wMoveSingle_def |> cv_trans;
val _ = word_to_stackTheory.wMoveAux_def |> cv_trans;
val _ = word_to_stackTheory.wInst_def |> cv_auto_trans;
val _ = word_to_stackTheory.wMove_def |> cv_auto_trans;

Theorem cv_DROP_lemma[local]:
  ∀n cv_xs. cv_size (cv_DROP (Num n) cv_xs) ≤ cv_size cv_xs
Proof
  Induct \\ rw [] \\ simp [Once cv_DROP_def]
  \\ Cases_on ‘cv_xs’ \\ gvs []
  \\ irule LESS_EQ_TRANS
  \\ pop_assum $ irule_at Any \\ gvs []
QED

val _ = word_to_stackTheory.SeqStackFree_def |> cv_trans;
val _ = word_to_stackTheory.call_dest_def |> cv_auto_trans;
val _ = word_to_stackTheory.stack_free_def |> cv_trans;
val _ = word_to_stackTheory.stack_move_def |> cv_trans;
val _ = word_to_stackTheory.StackArgs_def |> cv_trans;
val _ = word_to_stackTheory.perf_call_prefix_def |> cv_auto_trans;
val _ = word_to_stackTheory.perf_call_suffix_def |> cv_auto_trans;
val _ = word_to_stackTheory.StackHandlerArgs_def |> cv_trans;
val _ = word_to_stackTheory.PushHandler_def |> cv_auto_trans;
val _ = word_to_stackTheory.PopHandler_def |> cv_trans;
val _ = word_to_stackTheory.raise_stub_def |> cv_auto_trans;
val _ = word_to_stackTheory.store_consts_stub_def |> cv_trans;
val _ = word_to_stackTheory.copy_ret_def |> cv_auto_trans;

Theorem cv_rep_if_lt[cv_rep]:
  cv_rep p1a c1a Num m /\
  cv_rep p1b c1b Num n /\
  cv_rep p2 c2 f t /\
  cv_rep p3 c3 f e ==>
  cv_rep (p1a /\ p1b /\ (m < n ==> p2) /\ (~(m < n) ==> p3))
         (cv_if (cv_sub c1b c1a) c2 c3) f (if m < n then t else e)
Proof
  fs [cv_repTheory.cv_rep_def] \\ rw [] \\ gvs []
  \\ Cases_on ‘n - m’ \\ gvs []
QED

(* Numeric bitmap values are shared by every target. *)
  val _ = word_to_stackTheory.bits_to_word_def |> cv_trans;
  val _ = cv_trans_rec (word_to_stackTheory.word_list_def)
   (WF_REL_TAC ‘measure $ cv_size o FST’ \\ Cases \\ rw []
    \\ Cases_on ‘cv_d’ \\ gvs []
    >- (last_x_assum mp_tac \\ simp [cv_LENGTH_def,Once cv_LEN_def] \\ gvs [])
    \\ rename [‘Num n’] \\ Cases_on ‘n’ \\ gvs []
    \\ simp [Once cv_DROP_def]
    \\ irule LESS_EQ_LESS_TRANS \\ irule_at Any cv_DROP_lemma \\ gvs []);

  val _ = word_to_stackTheory.write_bitmap_def |> SRULE [] |> cv_auto_trans;
  val _ = word_to_stackTheory.wLive_def |> cv_trans;
  val _ = word_to_stackTheory.chunk_to_bits_def |> cv_trans;
  val _ = word_to_stackTheory.chunk_to_bitmap_def |> cv_auto_trans;
  val pre = cv_auto_trans_pre_rec "" word_to_stackTheory.const_words_to_bitmap_def
   (WF_REL_TAC ‘measure $ cv_size o SND o SND’
    \\ rw [] \\ Cases_on ‘cv_bits’ \\ Cases_on ‘cv_ws_len’
    \\ gvs [cvTheory.cv_size_def,cvTheory.cv_if_def0,cvTheory.c2b_def,
            cvTheory.cv_lt_def,cvTheory.cv_sub_def,cvTheory.cv_eq_def]
    \\ rpt (qpat_x_assum ‘∀k:num. _’ (mp_tac o Q.SPEC ‘0’))
    \\ rw [] \\ gvs []);
  val _ = prove_pre (word_to_stackTheory.const_words_to_bitmap_ind |> SRULE []) pre;


val _ = wordLangTheory.max_var_inst_def |> cv_trans

val pre = max_var_exp_eq |> cv_trans_pre "";
Theorem wordLang_max_var_exp_pre[cv_pre]:
  (∀v. wordLang_max_var_exp_pre v) ∧
  (∀v. backend_cv_max_var_exp_list_pre v)
Proof
  qsuff_tac ‘∀v. wordLang_max_var_exp_pre v’
  >- (strip_tac \\ gvs [] \\ Induct \\ gvs [Once pre])
  \\ ho_match_mp_tac wordLangTheory.exp_induction \\ rw [] \\ simp [Once pre]
  \\ Induct_on ‘l’ \\ rw [] \\ simp [Once pre] \\ gvs []
QED

val _ = wordLangTheory.max_var_def |> cv_auto_trans;

val pre = every_stack_var'_eq |> cv_trans_pre "";
Theorem backend_cv_every_stack_var'_pre[cv_pre]:
  ∀v m. backend_cv_every_stack_var'_pre m v
Proof
  ho_match_mp_tac (wordLangTheory.every_stack_var_ind
    |> Q.SPEC ‘λx. Q’ |> SRULE [] |> GEN_ALL)
  \\ rw [] \\ simp [Once pre]
QED

val _ = apply_colour_imm'_eq |> cv_trans;
val _ = apply_colour_inst'_eq |> cv_trans;

val pre = apply_colour_exp'_eq |> cv_trans_pre "";
Theorem backend_cv_apply_colour_exp'_pre[cv_pre]:
  (∀v colour. backend_cv_apply_colour_exp'_pre colour v) ∧
  (∀v colour. backend_cv_apply_colour_exp'_list_pre colour v)
Proof
  qsuff_tac ‘∀v colour. backend_cv_apply_colour_exp'_pre colour v’
  >- (strip_tac \\ gvs [] \\ Induct \\ gvs [Once pre])
  \\ ho_match_mp_tac wordLangTheory.exp_induction \\ rw [] \\ simp [Once pre]
  \\ Induct_on ‘l’ \\ rw [] \\ simp [Once pre] \\ gvs []
QED

val pre = apply_colour'_eq |> cv_auto_trans_pre "";
Theorem apply_colour'_pre[cv_pre]:
  ∀v colour. backend_cv_apply_colour'_pre colour v
Proof
  ho_match_mp_tac (word_allocTheory.apply_colour_ind
                  |> Q.SPEC ‘λx. Q’ |> SRULE [] |> GEN_ALL)
  \\ rw [] \\ simp [Once pre]
QED

val _ = oracle_colour_ok_eq |> cv_auto_trans;

val pre = get_reads_exp_eq |> cv_trans_pre "";
Theorem word_alloc_get_reads_exp_pre[cv_pre]:
  (∀v. word_alloc_get_reads_exp_pre v) ∧
  (∀v. backend_cv_get_reads_exp_list_pre v)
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
  (∀v. backend_cv_pull_exp_list_pre v)
Proof
  qsuff_tac ‘∀v. word_inst_pull_exp_pre v’
  >- (strip_tac \\ gvs [] \\ Induct \\ gvs [Once pre])
  \\ ho_match_mp_tac wordLangTheory.exp_induction \\ rw [] \\ simp [Once pre]
  \\ ‘backend_cv_pull_exp_list_pre l’
       by (Induct_on ‘l’ \\ rw [] \\ simp [Once pre] \\ gvs [])
  \\ rw [] \\ gvs [] \\ irule optimize_consts_pre \\ gvs []
QED

val pre = flatten_exp_eq |> cv_trans_pre "";
Theorem word_inst_flatten_exp_pre[cv_pre]:
  (∀v. word_inst_flatten_exp_pre v) ∧
  (∀v. backend_cv_flatten_exp_list_pre v)
Proof
  qsuff_tac
    ‘∀n. (∀v. exp_size v = n ⇒ word_inst_flatten_exp_pre v) ∧
         (∀v. list_size (exp_size) v = n ⇒ backend_cv_flatten_exp_list_pre v)’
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
  (∀v t. backend_cv_ssa_cc_trans_exp_list_pre t v)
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
  (∀bits t v. backend_cv_const_fp_exp_list_pre bits t v)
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

val _ = data_to_wordTheory.real_addr_def
          |> SRULE [backend_commonTheory.word_shift_def] |> cv_trans;
val _ = data_to_wordTheory.real_offset_def |> SRULE [] |> cv_trans;
val _ = data_to_wordTheory.real_byte_offset_def |> SRULE [] |> cv_trans;
val _ = data_to_wordTheory.real_bit_offset_def |> SRULE [] |> cv_trans;
val _ = data_to_wordTheory.make_header_def |> SRULE [] |> cv_trans;
val _ = data_to_wordTheory.make_byte_header_def |> SRULE [] |> cv_trans;
val _ = data_to_wordTheory.encode_header_def |> SRULE [] |> cv_trans;
val _ = data_to_wordTheory.GiveUp_def |> SRULE [] |> cv_trans;
val _ = data_to_wordTheory.BignumHalt_def |> SRULE [] |> cv_trans;
val _ = data_to_wordTheory.list_Seq_def |> cv_trans;
val _ = data_to_wordTheory.SilentFFI_def |> SRULE [] |> cv_trans;
val _ = data_to_wordTheory.ShiftVar_def |> SRULE [] |> cv_trans;
val _ = data_to_wordTheory.AllocVar_def |> SRULE [] |> cv_trans;
val _ = data_to_wordTheory.StoreEach_def |> SRULE [] |> cv_trans;
val _ = data_to_wordTheory.WriteWord64_def |> SRULE [] |> cv_trans;
val _ = data_to_wordTheory.WriteWord64_on_32_def |> SRULE [] |> cv_trans;
val _ = data_to_wordTheory.WriteWord32_on_32_def |> SRULE [] |> cv_trans;
val _ = data_to_wordTheory.WordShift64_on_32_def |> SRULE [] |> cv_trans;
val _ = data_to_wordTheory.WordShiftVar64_def |> SRULE [] |> cv_trans;
val _ = data_to_wordTheory.WordShiftVar64_on_32_def |> SRULE [] |> cv_trans;
val _ = data_to_wordTheory.ShiftW8_def |> SRULE [] |> cv_trans;
val _ = data_to_wordTheory.WordOp64_on_32_def |> SRULE [] |> cv_trans;
val _ = data_to_wordTheory.LoadBignum_def |> SRULE [] |> cv_trans;
val _ = data_to_wordTheory.LoadWord64_def |> SRULE [] |> cv_trans;
val _ = data_to_wordTheory.AnyHeader_def |> SRULE [] |> cv_trans;
val _ = data_to_wordTheory.tag_mask_def |> SRULE [] |> cv_trans;
val _ = data_to_wordTheory.AddNumSize_def |> SRULE [] |> cv_trans;
val _ = data_to_wordTheory.SmallLsr_def |> SRULE [] |> cv_trans;
val _ = data_to_wordTheory.Smallnum_def |> SRULE [] |> cv_trans;
val _ = data_to_wordTheory.WriteLastByte_aux_def |> SRULE [] |> cv_trans;
val _ = data_to_wordTheory.WriteLastBytes_def |> SRULE [] |> cv_trans;
val _ = data_to_wordTheory.MakeBytes_def |> SRULE [] |> cv_trans;
val _ = data_to_wordTheory.all_ones_def |> SRULE []
        |> SRULE [wordsTheory.word_2comp_n2w,wordsTheory.word_slice_n2w] |> cv_trans;
val _ = data_to_wordTheory.maxout_bits_def
        |> SRULE [GSYM GREATER_DEF] |> cv_trans;
val _ = data_to_wordTheory.ptr_bits_def |> SRULE [] |> cv_trans;
val _ = data_to_wordTheory.Maxout_bits_code_def
          |> SRULE [backend_commonTheory.word_shift_def] |> cv_trans;
val _ = data_to_wordTheory.Make_ptr_bits_code_def
          |> SRULE [backend_commonTheory.word_shift_def] |> cv_trans;

val pre = cv_trans_pre "" data_to_wordTheory.get_lowerbits_def;
Theorem data_to_word_get_lowerbits_pre[cv_pre]:
  ∀c w. data_to_word_get_lowerbits_pre c w
Proof
  simp [pre]
QED

Theorem num_abs[local]:
  ∀i. Num (ABS i) = Num i
Proof
  Cases \\ gvs []
QED

fun translate_word_conversions arch_size =
 let
  val arch_spec = INST_TYPE [alpha |-> arch_size]
  val _ = byteTheory.byte_index_def |> arch_spec |> cv_trans;
  val _ = cv_trans (if arch_size = “:32” then byteTheory.set_byte_32 else byteTheory.set_byte_64);
  val _ = byteTheory.bytes_to_word_def |> arch_spec |> cv_trans;
  val pre = cv_trans_pre_rec "" (multiwordTheory.n2mw_def |> arch_spec |> SRULE [n2w_mod] |> SRULE [])
    (WF_REL_TAC ‘measure cv$c2n’
     \\ Cases \\ gvs [DIV_LT_X] \\ Cases_on ‘m’ \\ gvs []);
  val _ = prove_pre (multiwordTheory.n2mw_ind |> arch_spec) pre;
  val _ = multiwordTheory.i2mw_def |> arch_spec |> SRULE [num_abs] |> cv_trans;
 in () end;
val _ = List.app translate_word_conversions [“:32”,“:64”];
val _ = data_to_wordTheory.write_bytes_def |> SRULE [LET_THM] |> cv_auto_trans;
val _ = data_to_wordTheory.lookup_mem_def |> cv_trans;

val _ = data_to_wordTheory.part_to_words_def
          |> SRULE [backend_commonTheory.word_shift_def,GSYM GREATER_DEF,
                    data_to_wordTheory.small_int_def,
                    data_to_wordTheory.byte_len_def] |> cv_auto_trans;
val _ = data_to_wordTheory.parts_to_words_def
          |> SRULE [backend_commonTheory.word_shift_def] |> cv_trans;
val _ = data_to_wordTheory.const_parts_to_words_def
          |> SRULE [backend_commonTheory.word_shift_def] |> cv_trans;
val _ = data_to_wordTheory.MemEqList_def |> cv_trans;
val _ = data_to_wordTheory.SmallDivMod_def |> cv_trans;
val _ = cv_trans data_to_wordTheory.StoreAnyConsts_def;

val locs_thm =
  DB.find "location_def" |> map fst |> filter (fn s => fst s = "data_to_word") |> map snd
  |> map (fetch "data_to_word") |> map (EVAL o lhs o concl) |> LIST_CONJ;

val _ = data_to_wordTheory.SmallnumCompare_def |> cv_trans;
val _ = data_to_wordTheory.SmallnumMul_def |> cv_trans;
val _ = data_to_wordTheory.SmallnumShift_def |> cv_trans;
val _ = data_to_wordTheory.SmallnumDivLoop_def |> cv_trans;
val _ = data_to_wordTheory.SmallnumUnsignedDiv_def |> cv_trans;
val _ = data_to_wordTheory.SmallnumDivMod_def |> cv_trans;
val _ = data_to_wordTheory.SmallnumDivCall_def |> SRULE [locs_thm] |> cv_trans;
val _ = data_to_wordTheory.SmallnumDiv_def |> cv_trans;

val _ = data_to_wordTheory.ScanByte_step_def |> cv_trans;
val _ = data_to_wordTheory.ScanByte_tail_code_def |> SRULE [LET_THM] |> cv_trans;
val _ = data_to_wordTheory.ScanByte_word_body_def |> SRULE [LET_THM] |> cv_trans;
val _ = data_to_wordTheory.ScanByte_bulk_def |> SRULE [LET_THM] |> cv_trans;
val _ = data_to_wordTheory.ScanByte_code_def |> SRULE [LET_THM] |> cv_trans;

val code_defs =
  DB.find "_code_def" |> map fst |> filter (fn s => fst s = "data_to_word") |> map snd
  |> filter (fn s => not (mem s ["Maxout_bits_code_def", "Make_ptr_bits_code_def",
                                 "ScanByte_tail_code_def", "ScanByte_code_def"]))
  |> map (fetch "data_to_word");

Theorem inline = [data_to_wordTheory.Unit_def,
                  backend_commonTheory.partial_app_tag_def,
                  backend_commonTheory.closure_tag_def,
                  locs_thm, to_adjust_vars, COND_RATOR,
                  GSYM GREATER_DEF,
                  backend_commonTheory.word_shift_def,
                  data_to_wordTheory.list_Seq_def] |> LIST_CONJ;

(* Equal_code binds local functions with let, which cv_trans cannot handle *)
fun defines_Equal_code th =
  th |> concl |> strip_forall |> snd |> lhs |> strip_comb |> fst
     |> same_const “data_to_word$Equal_code”
  handle HOL_ERR _ => false;

val assigns =
  code_defs @ (data_to_wordTheory.all_assign_defs |> CONJUNCTS)
  |> map (fn th => if defines_Equal_code th then SRULE [inline, LET_THM] th
                   else SRULE [inline] th) |> rev;

val problem_count = assigns
  |> mapi (fn i => fn th => (i+1,th))
  |> filter (fn (i,th) => not (can cv_trans th))
  |> map (fn (i,th) =>
       print ("cv_trans (el " ^ int_to_string i ^ " assigns):\n" ^
              thm_to_string th ^ "\n"))
  |> length

val _ = problem_count = 0 orelse failwith("Some assign_def didn't translate")

val _ = cv_trans (data_to_wordTheory.assign_def |> SRULE
  [data_to_wordTheory.arg1_def, to_adjust_vars,
   data_to_wordTheory.arg2_def,
   data_to_wordTheory.arg3_def,
   data_to_wordTheory.arg4_def])

val _ = cv_trans (data_to_wordTheory.force_thunk_def);

val pre = data_to_wordTheory.comp_def |> SRULE [to_adjust_vars] |> cv_trans_pre "";
Theorem data_to_word_comp_pre[cv_pre,local]:
  ∀c secn l p. data_to_word_comp_pre c secn l p
Proof
  ho_match_mp_tac (data_to_wordTheory.comp_ind)
  \\ rw [] \\ simp [Once pre]
QED

val _ = data_to_wordTheory.compile_part_def |> cv_trans;
val _ = map_compile_part_def |> cv_trans;

val _ = word_bignumTheory.generated_bignum_stubs_def
  |> SPEC_ALL |> CONV_RULE (RAND_CONV EVAL) |> SRULE [] |> cv_trans;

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
