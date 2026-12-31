(*
  Translation of the passes from dataLang to wordLang, and from wordLang to
  labLang, that are shared by every target. The passes that go from wordLang
  to wordLang are in word_to_word_cv.
*)
Theory backend_word_cv[no_sig_docs]
Ancestors
  cv_std basis_cv backend backend_types_cv
Libs
  preamble cv_transLib

val _ = cv_memLib.use_long_names := true;

Overload Num[local] = “cv$Num”;
Overload Pair[local] = “cv$Pair”;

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

Theorem shift_def[cv_inline] = backend_commonTheory.word_shift_def;

val _ = asmTheory.arch_width_bits_def |> cv_trans;
val _ = asmTheory.arch_bytes_def |> cv_trans;
val _ = asmTheory.arch_shift_def |> cv_trans;
val _ = asmTheory.int_offset_ok_def |> cv_trans;
val _ = data_to_wordTheory.get_gen_size_def |> cv_trans;

val _ = word_to_stackTheory.format_var_def |> cv_trans;
val _ = word_to_stackTheory.perf_rbp_def |> cv_trans;
val _ = word_to_stackTheory.perf_rsp_def |> cv_trans;
val _ = word_to_stackTheory.handler_slots_def |> cv_trans;

val _ = cv_trans stack_to_labTheory.find_lab_def;
val _ = cv_trans stack_to_labTheory.negate_def;
val _ = cv_trans stack_to_labTheory.is_gen_gc_def;
val _ = stack_namesTheory.dest_find_name_def |> cv_trans;
val _ = stack_removeTheory.store_list_def |> cv_trans;
val _ = cv_auto_trans stack_removeTheory.store_pos_def;
val _ = stack_removeTheory.store_length_def |> CONV_RULE (RAND_CONV EVAL) |> cv_trans;
val _ = stack_removeTheory.stub_names_def |> cv_trans;
val _ = cv_trans data_to_wordTheory.shift_length_def;
val _ = cv_trans data_to_wordTheory.small_shift_length_def;
val _ = word_to_stackTheory.insert_bitmap_def |> cv_trans;
val _ = word_to_stackTheory.stack_arg_count_def |> cv_trans;

Definition split_at_pki_def:
  split_at_pki p k [] i acc = k (REVERSE acc) [] ∧
  split_at_pki p k (h::t) i acc =
    if p i h then k (REVERSE acc) (h::t) else
      split_at_pki p k t (i+1:num) (h::acc)
End

Theorem split_at_pki_thm[cv_inline]:
  splitAtPki p k xs = split_at_pki p k (xs:'a list) 0 []
Proof
  qsuff_tac ‘∀(xs:'a list) p k i acc.
               split_at_pki p k xs i acc =
               splitAtPki (λn. p (n + i)) (λx y. k (REVERSE acc ++ x) y) xs’
  >- gvs [SF ETA_ss]
  \\ Induct \\ gvs [split_at_pki_def,listTheory.splitAtPki_def] \\ rw []
  \\ rewrite_tac [GSYM APPEND_ASSOC,APPEND]
  \\ gvs [o_DEF,ADD1]
QED

val _ = cv_auto_trans parmoveTheory.fstep_def;
val _ = cv_trans parmoveTheory.pmov_def;
val _ = cv_auto_trans parmoveTheory.parmove_def;

Definition map_pair_def:
  map_pair f g [] = [] ∧
  map_pair f g ((x,y)::xs) = (f x, g y) :: map_pair f g xs
End

Theorem map_pair_thm[cv_inline]:
  MAP (f ## g) = map_pair f g
Proof
  gvs [FUN_EQ_THM]
  \\ Induct \\ gvs [map_pair_def,FORALL_PROD]
QED

val _ = data_to_wordTheory.SetBool_def |> SRULE [] |> cv_trans;
val _ = data_to_wordTheory.AssignCmp_def |> SRULE [] |> cv_trans;
val _ = stack_to_labTheory.compile_jump_def |> cv_trans;
val _ = stack_to_labTheory.is_Seq_def |> cv_trans;

val _ = stack_to_labTheory.is_loop_jump_def |> cv_trans;
val _ = stack_to_labTheory.loop_jump_target_def |> cv_trans;

val pre = stack_to_labTheory.flatten_def |> cv_trans_pre "";
Theorem stack_to_lab_flatten_pre[cv_pre,local]:
  ∀hr t p n m cs bs. stack_to_lab_flatten_pre hr t p n m cs bs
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

Definition adjust_vars_def:
  adjust_vars [] = [] ∧
  adjust_vars (x::xs) = adjust_var x :: adjust_vars xs
End

Theorem to_adjust_vars:
  MAP adjust_var = adjust_vars
Proof
  gvs [FUN_EQ_THM] \\ Induct \\ gvs [adjust_vars_def]
QED

val _ = cv_trans data_to_wordTheory.adjust_var_def;
val _ = cv_trans adjust_vars_def;
val _ = cv_auto_trans data_to_wordTheory.adjust_set_def;
val _ = data_to_wordTheory.adjust_sets_def |> cv_trans;
val _ = cv_trans data_to_wordTheory.get_names_def;
val _ = cv_trans data_to_wordTheory.lookup_word_op_def;
val _ = cv_trans data_to_wordTheory.fp_cmp_inst_def;
val _ = cv_trans data_to_wordTheory.fp_top_inst_def;
val _ = cv_trans data_to_wordTheory.fp_bop_inst_def;
val _ = cv_trans data_to_wordTheory.fp_uop_inst_def;
val _ = bitTheory.SLICE_def |> SRULE [bitTheory.MOD_2EXP_def] |> cv_trans;

Definition map_compile_part_def:
  map_compile_part c [] = [] ∧
  map_compile_part c (p::ps) = data_to_word$compile_part c p :: map_compile_part c ps
End

Theorem to_map_compile_part:
  ∀ps. MAP (compile_part c) ps = map_compile_part c ps
Proof
  Induct \\ gvs [map_compile_part_def]
QED

val _ = data_to_wordTheory.real_addr_def
          |> SRULE [backend_commonTheory.word_shift_def] |> cv_trans;
val _ = data_to_wordTheory.real_offset_def |> SRULE [] |> cv_trans;
val _ = data_to_wordTheory.real_byte_offset_def |> SRULE [] |> cv_trans;
val _ = data_to_wordTheory.real_bit_offset_def |> SRULE [] |> cv_trans;
val _ = data_to_wordTheory.make_header_def |> SRULE [] |> cv_trans;
val _ = data_to_wordTheory.make_byte_header_def |> SRULE [] |> cv_trans;
val _ = data_to_wordTheory.encode_header_def |> SRULE [] |> cv_trans;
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

val _ = cv_trans data_to_wordTheory.add_err_def;
val _ = cv_trans data_to_wordTheory.with_err_def;
val _ = cv_trans data_to_wordTheory.header_err_def;
val _ = cv_trans data_to_wordTheory.tag_err_def;
val _ = cv_trans data_to_wordTheory.mutcons_err_def;
val _ = cv_trans data_to_wordTheory.const_err_def;
val _ = cv_trans data_to_wordTheory.fp_err_def;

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

Definition add_all_def:
  add_all n [] = [] ∧
  add_all n (k::ks) = (k + n:num) :: add_all n ks
End

val _ = cv_trans add_all_def;

Theorem to_add_all[local]:
  ∀js.
    MAP (λk. k + 1n) js = add_all 1 js ∧
    MAP (λk. k + 2n) js = add_all 2 js
Proof
  Induct \\ simp [add_all_def]
QED

val pre = data_to_wordTheory.comp_def |> SRULE [to_adjust_vars, to_add_all]
            |> cv_trans_pre "";
Theorem data_to_word_comp_pre[cv_pre,local]:
  ∀c secn l err js p. data_to_word_comp_pre c secn l err js p
Proof
  ho_match_mp_tac (data_to_wordTheory.comp_ind)
  \\ rw [] \\ simp [Once pre]
  \\ rpt strip_tac \\ gvs [to_add_all]
QED

val _ = data_to_wordTheory.compile_part_def |> cv_trans;
val _ = map_compile_part_def |> cv_trans;
val _ = data_to_wordTheory.in_function_def |> cv_trans;
val pre = data_to_wordTheory.compile_parts_def |> cv_trans_pre "";
Theorem data_to_word_compile_parts_pre[cv_pre]:
  ∀c v. data_to_word_compile_parts_pre c v
Proof
  gen_tac \\ Induct \\ rw [Once pre]
QED

val _ = word_bignumTheory.generated_bignum_stubs_def
  |> SPEC_ALL |> CONV_RULE (RAND_CONV EVAL) |> SRULE [] |> cv_trans;

val _ = cv_auto_trans data_to_wordTheory.stub_names_def;
