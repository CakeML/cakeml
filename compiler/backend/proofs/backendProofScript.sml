(*
  Composes the correctness theorems for all of the compiler phases.
*)
Theory backendProof
Ancestors
  wordSem
  primSemEnv semanticsProps backend source_eval_semProof
  source_eval_initProof source_to_sourceProof source_to_flatProof flat_to_closProof clos_to_bvlProof
  bvl_to_bviProof bvi_inlineProof bvi_to_dataProof data_to_wordProof
  data_to_word_syntaxProof
  word_to_stackProof stack_to_labProof lab_to_targetProof
  backend_common backendProps word_to_stack dataProps[qualified]
  backend_passes[qualified]
Libs
  preamble finite_mapSyntax[qualified]

val _ = temp_delsimps ["NORMEQ_CONV"]
val _ = temp_delsimps ["lift_disj_eq", "lift_imp_disj"]
val _ = diminish_srw_ss ["ABBREV"]

val _ = Parse.set_grammar_ancestry
  [ "backend", "backend_common", "backendProps",
    "primSemEnv", "semanticsProps",
    "labProps",
    "source_eval_oracleProof" (* for compiler instance structure *)
  ];

Theorem upper_n2w_eq_upper_w2w:
  dimindex (:α) = arch_width_bits aw ⇒
  upper_n2w aw n = wordSem$upper_w2w (n2w n:α word)
Proof
  Cases_on `aw`
  >> rw [asmTheory.arch_width_bits_def,upper_n2w_def,wordSemTheory.upper_w2w_def]
  >> simp [w2w_def,w2n_n2w,dimword_def,word_lsl_n2w]
  >> simp [Once MULT_COMM,MOD_COMMON_FACTOR]
QED

Theorem MAP_upper_n2w_eq_upper_w2w[simp]:
  isa_bits asm_conf = dimindex (:α) ⇒
  MAP wordSem$upper_w2w (MAP n2w ns:α word list) =
  MAP (upper_n2w (arch_wordsize asm_conf.ISA)) ns
Proof
  rw [MAP_MAP_o,o_DEF,MAP_EQ_f,GSYM upper_n2w_eq_upper_w2w]
QED

(* TODO: move/rephrase *)

Theorem byte_aligned_mult:
   good_dimindex (:'a) ==>
    byte_aligned (a + bytes_in_word * n2w i) = byte_aligned (a:'a word)
Proof
  fs [alignmentTheory.byte_aligned_def,good_dimindex_def]
  \\ rw [] \\ fs [bytes_in_word_def,word_mul_n2w]
  \\ once_rewrite_tac [MULT_COMM]
  \\ rewrite_tac [GSYM (EVAL ``2n**2``),GSYM (EVAL ``2n**3``), aligned_add_pow]
QED

Theorem byte_aligned_MOD:
    good_dimindex (:'a) ⇒
  ∀x:'a word.x ∈ byte_aligned ⇒
  w2n x MOD (dimindex (:'a) DIV 8) = 0
Proof
  rw[IN_DEF]>>
  fs [aligned_w2n, alignmentTheory.byte_aligned_def]>>
  rfs[good_dimindex_def] \\ rfs []
QED

(* -- *)

val compile_tap_def = backend_passesTheory.compile_tap_def;

Definition backend_config_ok_def:
  backend_config_ok (asm_conf:asm_config) (c:config) ⇔
    c.source_conf = prim_src_config ∧
    0 < c.clos_conf.max_app ∧ c.clos_conf.max_app ≤ max_app_limit ∧
    c.bvl_conf.next_name2 = bvl_num_stubs + 2 ∧
    LENGTH asm_conf.avoid_regs + 13 ≤ asm_conf.reg_count ∧
    c.lab_conf.pos = 0 ∧
    c.lab_conf.labels = LN ∧
    conf_ok (isa_bits asm_conf) c.data_conf ∧
    (c.data_conf.malloc_heap ⇒
       c.data_conf.gc_kind = Simple ∧
       isa_bits asm_conf DIV 8 ≤ heap_grow_limit (isa_bits asm_conf) c.data_conf) ∧
    (c.data_conf.has_longdiv ⇒ asm_conf.ISA = x86_64) /\
    (c.data_conf.has_div ⇒
      asm_conf.ISA = ARMv8 ∨ asm_conf.ISA = MIPS ∨
      asm_conf.ISA = RISC_V) ∧
    (c.data_conf.has_imul ⇒
      asm_conf.ISA ∈ {x86_64; ARMv7; ARMv8; MIPS; RISC_V}) ∧
    (c.data_conf.has_idiv ⇒
      asm_conf.ISA ∈ {x86_64; ARMv8; MIPS; RISC_V}) ∧
    (c.data_conf.has_fp_tern ⇔
        asm_conf.ISA = ARMv7 ∧ 2 < asm_conf.fp_reg_count) ∧
    (c.data_conf.has_fp_ops ⇔ 1 < asm_conf.fp_reg_count) ∧
    max_stack_alloc ≤ 2 * max_heap_limit (isa_bits asm_conf) c.data_conf − 1 ∧
    c.stack_conf.perf_calls = F ∧
    addr_offset_ok asm_conf 0 ∧
    hw_offset_ok asm_conf 0 ∧
    (∀w. -8 ≤ w ∧ w ≤ 8 ⇒ byte_offset_ok asm_conf w) ∧
    asm_conf.valid_imm (INL Add) 8 ∧
    asm_conf.valid_imm (INL Add) 4 ∧
    asm_conf.valid_imm (INL Add) 1 ∧
    asm_conf.valid_imm (INL Sub) 1 ∧
    OPTION_ALL (EVERY (λx. ∃s. x = ExtCall s)) c.lab_conf.ffi_names ∧
    find_name c.stack_conf.reg_names PERMUTES UNIV ∧
    names_ok c.stack_conf.reg_names asm_conf.reg_count asm_conf.avoid_regs ∧
    stackProps$fixed_names c.stack_conf.reg_names asm_conf ∧
    (∀s. addr_offset_ok asm_conf (store_offset (arch_wordsize asm_conf.ISA) s)) ∧
    (∀s. hw_offset_ok asm_conf (store_offset (arch_wordsize asm_conf.ISA) s)) ∧
    (∀n.
         n ≤ max_stack_alloc ⇒
         asm_conf.valid_imm (INL Sub) (&(n * arch_bytes (arch_wordsize asm_conf.ISA))) ∧
         asm_conf.valid_imm (INL Add) (&(n * arch_bytes (arch_wordsize asm_conf.ISA))))
End

Theorem backend_config_ok_with_bvl_conf_updated[simp]:
   (f cc.bvl_conf).next_name2 = cc.bvl_conf.next_name2 ⇒
   (backend_config_ok asm_conf (cc with bvl_conf updated_by f) ⇔ backend_config_ok asm_conf cc)
Proof
  rw[backend_config_ok_def]
QED

Theorem backend_config_ok_with_word_to_word_conf_updated[simp]:
   backend_config_ok asm_conf (cc with word_to_word_conf updated_by f) ⇔ backend_config_ok asm_conf cc
Proof
  rw[backend_config_ok_def]
QED

Theorem backend_config_ok_call_empty_ffi[simp]:
   backend_config_ok asm_conf (cc with
      data_conf updated_by (λc. c with call_empty_ffi updated_by x)) =
    backend_config_ok asm_conf cc
Proof
  fs [backend_config_ok_def,data_to_wordTheory.conf_ok_def,
      data_to_wordTheory.shift_length_def,
      data_to_wordTheory.heap_grow_limit_def,
      data_to_wordTheory.max_heap_limit_def]
QED

Definition mc_init_ok_def:
  mc_init_ok asm_conf c (mc:('a,'b,'c) machine_config) ⇔
  isa_bits asm_conf = dimindex (:'a) ∧
  EVERY (λr. MEM (find_name c.stack_conf.reg_names (r + mc.target.config.reg_count -(LENGTH mc.target.config.avoid_regs+5))) mc.callee_saved_regs) [2;3;4] ∧
  find_name c.stack_conf.reg_names 4 = mc.len2_reg ∧
  find_name c.stack_conf.reg_names 3 = mc.ptr2_reg ∧
  find_name c.stack_conf.reg_names 2 = mc.len_reg ∧
  find_name c.stack_conf.reg_names 1 = mc.ptr_reg ∧
  find_name c.stack_conf.reg_names 0 =
    (case mc.target.config.link_reg of NONE => 0 | SOME n => n) ∧
  c.data_conf.be = mc.target.config.big_endian ∧
  (* the next four are implied by injectivity of find_name *)
  (case mc.target.config.link_reg of NONE => 0 | SOME n => n) ≠ mc.len_reg ∧
  (case mc.target.config.link_reg of NONE => 0 | SOME n => n) ≠ mc.ptr_reg ∧
  (case mc.target.config.link_reg of NONE => 0 | SOME n => n) ≠ mc.len2_reg ∧
  (case mc.target.config.link_reg of NONE => 0 | SOME n => n) ≠ mc.ptr2_reg ∧
  ¬MEM (case mc.target.config.link_reg of NONE => 0 | SOME n => n) mc.callee_saved_regs ∧
   asm_conf = mc.target.config
End

Theorem mc_init_ok_with_bvl_conf_updated[simp]:
  mc_init_ok asm_conf (cc with bvl_conf updated_by f) mc ⇔
  mc_init_ok asm_conf cc mc
Proof
  rw[mc_init_ok_def]
QED

Theorem mc_init_ok_with_word_to_word_conf_updated[simp]:
  mc_init_ok asm_conf (cc with word_to_word_conf updated_by f) mc ⇔
  mc_init_ok asm_conf cc mc
Proof
  rw[mc_init_ok_def]
QED

Theorem mc_init_ok_with_clos_conf_updated[simp]:
   mc_init_ok asm_conf (cc with clos_conf updated_by f) mc ⇔
   mc_init_ok asm_conf cc mc
Proof
  rw[mc_init_ok_def]
QED

Theorem set_oracle_simp[simp]:
  backend_config_ok asm_conf (set_oracle c x) = backend_config_ok asm_conf c ∧
  mc_init_ok asm_conf (backend$set_oracle c x) = mc_init_ok asm_conf c ∧
  (set_oracle c x).stack_conf = c.stack_conf
Proof
  gvs [backendTheory.set_oracle_def,mc_init_ok_def,FUN_EQ_THM]
QED

Theorem mc_init_ok_call_empty_ffi[simp]:
   mc_init_ok asm_conf (cc with
      data_conf updated_by (λc. c with call_empty_ffi updated_by x)) =
    mc_init_ok asm_conf cc
Proof
  fs [mc_init_ok_def,data_to_wordTheory.conf_ok_def,
      data_to_wordTheory.shift_length_def,FUN_EQ_THM]
QED

Definition heap_regs_def:
  heap_regs reg_names =
    (find_name reg_names 2, find_name reg_names 4)
End

Overload bvl_inline_compile_prog[local] = ``bvl_inline$compile_prog``
Overload bvi_tailrec_compile_prog[local] = ``bvi_tailrec$compile_prog``
Overload bvi_tmc_compile_prog[local] = ``bvi_tmc$compile_prog``
Overload bvi_inline_compile_inc[local] = ``bvi_inline$compile_inc``
Overload bvi_to_data_compile_prog[local] = ``bvi_to_data$compile_prog``
Overload bvl_to_bvi_compile_prog[local] = ``bvl_to_bvi$compile_prog``
Overload bvl_to_bvi_compile_inc[local] = ``bvl_to_bvi$compile_inc``
Overload bvl_to_bvi_compile[local] = ``bvl_to_bvi$compile``
Overload bvi_to_data_compile[local] = ``bvi_to_data$compile``
Overload bvi_let_compile[local] = ``bvi_let$compile``
Overload bvl_const_compile[local] = ``bvl_const$compile``
Overload bvl_handle_compile[local] = ``bvl_handle$compile``
Overload bvl_inline_compile_inc[local] = ``bvl_inline$compile_inc``
Overload bvl_to_bvi_compile_exps[local] = ``bvl_to_bvi$compile_exps``
Overload flat_to_clos_inc_compile[local] = ``flat_to_clos$inc_compile_decs``
Overload stack_remove_prog_comp[local] = ``stack_remove$prog_comp``
Overload stack_alloc_prog_comp[local] = ``stack_alloc$prog_comp``
Overload stack_names_prog_comp[local] = ``stack_names$prog_comp``

(* TODO: remove when theorems are moved *)
Overload obeys_max_app[local] = ``closProps$obeys_max_app``
Overload no_Labels[local] = ``closProps$no_Labels``
Overload every_Fn_SOME[local] = ``closProps$every_Fn_SOME``
Overload code_locs[local] = ``closProps$code_locs``
Overload no_mti[local] = ``closProps$no_mti``

Theorem no_mti_IMP_obeys_max_app:
  !m exp. 0 < m /\ no_mti exp ==> obeys_max_app m exp
Proof
  ho_match_mp_tac closPropsTheory.obeys_max_app_ind
  \\ rpt conj_tac
  \\ simp [closPropsTheory.no_mti_def, ETA_THM]
  \\ rw [EVERY_MAP]
  \\ fs [EVERY_MEM, FORALL_PROD, MEM_MAP, PULL_EXISTS]
  \\ rw []
  \\ res_tac
QED

Theorem EVERY_no_mti_IMP_obeys_max_app:
  !e3. 0 < m /\ EVERY no_mti exps ==> EVERY (obeys_max_app m) exps
Proof
  metis_tac [EVERY_MONOTONIC, no_mti_IMP_obeys_max_app]
QED

(* TODO: move these *)
Theorem compile_common_syntax:
   !cf e3 cf1 e4.
      clos_to_bvl$compile_common cf e3 = (cf1,e4) ==>
      (EVERY no_Labels e3 ==>
       EVERY no_Labels (MAP (FST o SND o SND) e4)) /\
      (0 < cf.max_app /\ EVERY no_mti e3 ==>
       EVERY (obeys_max_app cf.max_app) (MAP (FST o SND o SND) e4)) /\
      every_Fn_SOME (MAP (FST o SND o SND) e4)
Proof
  fs [clos_to_bvlTheory.compile_common_def]
  \\ rpt gen_tac \\ rpt (pairarg_tac \\ fs [])
  \\ strip_tac \\ rveq \\ fs [] \\ rw []
  THEN1 (* no_Labels *)
   (drule (clos_numberProofTheory.renumber_code_locs_no_Labels |> CONJUNCT1)
    \\ impl_tac THEN1
     (Cases_on `cf.do_mti` \\ fs [clos_mtiTheory.compile_def]
      \\ fs [clos_mtiProofTheory.intro_multi_no_Labels])
    \\ strip_tac
    \\ `EVERY no_Labels es'` by
      (Cases_on `cf.known_conf` THEN1 (fs [clos_knownTheory.compile_def] \\ rfs [])
       \\ drule clos_knownProofTheory.compile_no_Labels
       \\ fs [clos_knownTheory.compile_def] \\ rw [] \\ fs [])
    \\ Cases_on `cf.do_call` \\ fs [clos_callTheory.compile_def] \\ rveq \\ fs []
    \\ TRY pairarg_tac \\ fs [] \\ rveq
    \\ TRY (drule clos_callProofTheory.calls_no_Labels
            \\ (impl_tac THEN1 (fs [] \\ EVAL_TAC) \\ rw []))
    \\ match_mp_tac clos_annotateProofTheory.no_Labels_ann
    \\ fs [clos_callProofTheory.state_syntax_def]
    \\ rw [] \\ TRY (match_mp_tac clos_to_bvlProofTheory.chain_exps_no_Labels \\ fs [])
    \\ fs [EVERY_MEM,FORALL_PROD,MEM_MAP,PULL_EXISTS,
           add_metadata_def,EXISTS_PROD]
    \\ rw [] \\ res_tac \\ fs [])
  THEN1 (* obeys_max_app *)
   (drule (clos_numberProofTheory.renumber_code_locs_obeys_max_app
           |> CONJUNCT1 |> GEN_ALL)
    \\ disch_then (qspec_then `cf.max_app` mp_tac)
    \\ impl_tac THEN1
     (Cases_on `cf.do_mti` \\ fs [clos_mtiTheory.compile_def]
      \\ fs [clos_mtiProofTheory.intro_multi_obeys_max_app]
      \\ simp [EVERY_no_mti_IMP_obeys_max_app])
    \\ strip_tac
    \\ `EVERY (obeys_max_app cf.max_app) es'` by
      (Cases_on `cf.known_conf` THEN1 (fs [clos_knownTheory.compile_def] \\ rfs [])
       \\ drule (GEN_ALL clos_knownProofTheory.compile_obeys_max_app)
       \\ disch_then (qspec_then `cf.max_app` mp_tac)
       \\ fs [clos_knownTheory.compile_def] \\ rw [] \\ fs [])
    \\ Cases_on `cf.do_call` \\ fs [clos_callTheory.compile_def] \\ rveq \\ fs []
    \\ TRY pairarg_tac \\ fs [] \\ rveq
    \\ TRY (drule (GEN_ALL clos_callProofTheory.calls_obeys_max_app)
            \\ disch_then (qspec_then `cf.max_app` mp_tac)
            \\ (impl_tac THEN1 (fs [] \\ EVAL_TAC) \\ rw []))
    \\ match_mp_tac clos_annotateProofTheory.obeys_max_app_ann
    \\ fs [clos_callProofTheory.state_syntax_def]
    \\ rw [] \\ TRY (match_mp_tac clos_to_bvlProofTheory.chain_exps_obeys_max_app \\ fs [])
    \\ fs [EVERY_MEM,FORALL_PROD,MEM_MAP,PULL_EXISTS,
           add_metadata_def,EXISTS_PROD]
    \\ rw [] \\ res_tac \\ fs [])
  \\ rename [`renumber_code_locs_list r1 r2`]
  \\ qspecl_then [`r1`,`r2`] mp_tac
      (clos_numberProofTheory.renumber_code_locs_every_Fn_SOME |> CONJUNCT1)
  \\ fs [] \\ strip_tac
  \\ rename [`_ cf.known_conf es = (kc4,es4)`]
  \\ rename [`_ = (r5,r6,r7)`]
  \\ `every_Fn_SOME es4` by
    (Cases_on `cf.known_conf` THEN1 (fs [clos_knownTheory.compile_def] \\ rfs [])
     \\ fs [clos_knownTheory.compile_def]
     \\ pairarg_tac \\ fs [] \\ rveq \\ fs []
     \\ qspecl_then [`x`,`clos_fvs$compile es`,`[]`,`LN`] mp_tac
           clos_knownProofTheory.known_every_Fn_SOME
     \\ fs [] \\ impl_tac THEN1
      (simp [clos_fvsTheory.compile_def,clos_fvsProofTheory.remove_fvs_every_Fn_SOME]
       \\ EVAL_TAC \\ fs [lookup_def])
     \\ strip_tac \\ fs [])
  \\ Cases_on `cf.do_call` \\ fs [clos_callTheory.compile_def] \\ rveq \\ fs []
  \\ TRY pairarg_tac \\ fs [] \\ rveq
  \\ TRY (drule clos_callProofTheory.calls_preserves_every_Fn_SOME
          \\ impl_tac THEN1 (fs [] \\ EVAL_TAC) \\ strip_tac \\ fs [])
  \\ match_mp_tac clos_annotateProofTheory.every_Fn_SOME_ann
  \\ fs [closPropsTheory.every_Fn_SOME_APPEND,add_metadata_def,
         MAP_MAP_o,o_DEF,UNCURRY]
  \\ match_mp_tac (SIMP_RULE std_ss [o_DEF]
       clos_to_bvlProofTheory.chain_exps_every_Fn_SOME) \\ fs []
QED

Theorem word_list_exists_imp:
   dm = stack_removeProof$addresses a n /\
    dimindex (:'a) DIV 8 * n < dimword (:'a) ∧ good_dimindex (:'a) ⇒
    word_list_exists a n (fun2set (m1,dm:'a word set))
Proof
  metis_tac [stack_removeProofTheory.word_list_exists_addresses]
QED

val semantics_thms = [source_to_flatProofTheory.compile_semantics,
  flat_to_closProofTheory.compile_semantics,
  clos_to_bvlProofTheory.compile_semantics,
  bvl_to_bviProofTheory.compile_semantics,
  bvi_to_dataProofTheory.compile_prog_semantics,
  data_to_wordProofTheory.compile_semantics,
  word_to_stackProofTheory.compile_semantics,
  full_make_init_semantics]

Definition cake_configs_def:
  cake_configs (:'a) asm_conf c source =
  state_orac_states
    (compile_inc_progs T asm_conf : config -> (num # num) # ast$dec list ->
      config # backend_progs) c source
End

Definition cake_orac_def:
  cake_orac (:'a) asm_conf c source f (g:backend_progs -> 'b) i =
    let c = cake_configs (:'a) asm_conf c source i in
    let (_, progs) = compile_inc_progs T asm_conf c (source i) in
    (f c, g progs)
End

Definition config_tuple2_def:
  config_tuple2 c = (c.bvl_conf.inlines, c.bvl_conf.next_name1,
    c.bvl_conf.next_name2, c.bvl_conf.next_name3, c.bvl_conf.bvi_inlines,
    c.word_conf.bitmaps_length, c.lab_conf)
End

Definition config_tuple1_def:
  config_tuple1 c = (c.source_conf, c.clos_conf.next_loc,
    clos_known$option_val_approx_spt c.clos_conf.known_conf,
    FST c.clos_conf.call_state, config_tuple2 c)
End

Theorem cake_configs_eq:
  !f. compile asm_conf c prog = SOME (b,bm:num list,c') /\
    f c' = f c /\ (!c p. f (FST (compile_inc_progs T asm_conf c p : config # backend_progs)) = f c) ==>
  f c' = f c /\ (!i. f (cake_configs (:'a) asm_conf c' src x) = f c)
Proof
  rw []
  \\ fs [cake_configs_def]
  \\ Q.ISPECL_THEN [`c'`, `src`, `x`, `compile_inc_progs T asm_conf : config -> (num # num) # ast$dec list -> config # backend_progs`, `\x. f x = f c`]
    mp_tac (GEN_ALL state_orac_states_inv)
  \\ simp [PAIR_FST_SND_EQ]
QED

Theorem PAIR_MAP_EQ_EQ:
  (f ## g) x = y <=> (?x0 x1. x = (x0, x1) /\ (f x0, g x1) = y)
Proof
  Cases_on `x` \\ simp []
QED

Theorem known_compile_IS_SOME:
  compile kc es = (kc',es') ⇒ (IS_SOME kc' <=> IS_SOME kc)
Proof
  Cases_on `kc`
  \\ fs [clos_knownTheory.compile_def]
  \\ pairarg_tac \\ fs []
  \\ rw [] \\ simp []
QED

Theorem attach_bitmaps_SOME:
  attach_bitmaps c bm v = SOME r ==>
  ?bytes c'. v = SOME (bytes, c') /\
  r = (bytes,bm,c with <| lab_conf := c'; symbols := c'.sec_pos_len |>)
Proof
  Cases_on `THE v` \\ Cases_on `v` \\ fs [attach_bitmaps_def]
QED

Theorem known_compile_static_conf:
  compile kc es = (kc',es') ⇒ known_static_conf kc' = known_static_conf kc
Proof
  Cases_on `kc` \\ fs [clos_knownTheory.compile_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ rw []
  \\ fs [clos_knownTheory.known_static_conf_def, clos_knownTheory.reset_inline_factor_def]
QED

Theorem known_option_upd_val_spt_eq:
  IS_SOME (option_upd_val_spt spt kc) = IS_SOME kc /\
  known_static_conf (option_upd_val_spt spt kc) = known_static_conf kc
Proof
  Cases_on `kc` \\ fs [clos_knownTheory.known_static_conf_def,
    clos_knownTheory.option_upd_val_spt_def,
    clos_knownTheory.reset_inline_factor_def]
QED

Theorem source_compile_pattern_cfg:
  (compile c p = (c', p') ==> c'.pattern_cfg = c.pattern_cfg) /\
  (inc_compile env_id c p = (c', p') ==> c'.pattern_cfg = c.pattern_cfg)
Proof
  simp [source_to_flatTheory.compile_def, source_to_flatTheory.inc_compile_def,
    source_to_flatTheory.compile_prog_def, source_to_flatTheory.inc_compile_prog_def]
  \\ rw [UNCURRY]
  \\ simp []
QED

val cake_orac_config_inv_f =
  ``(\ (sc, cc, bc, mc). (sc.pattern_cfg, cc.max_app, cc.do_call, IS_SOME cc.known_conf,
        known_static_conf cc.known_conf, cc.do_mti, bc.inline_size_limit,
        bc.split_main_at_seq, bc.exp_cut, bc.do_tailrec, bc.do_tmc, mc))
    o (\c. (c.source_conf, c.clos_conf, c.bvl_conf, c.data_conf,
            c.word_to_word_conf.reg_alg, c.stack_conf, (asm_conf: asm_config)))``

val cake_orac_config_tuple_eq_step = ISPEC cake_orac_config_inv_f cake_configs_eq
  |> SIMP_RULE std_ss []

val orac_eq_prop = let
    val m = match_term ``A /\ B /\ C ==> P``
        (concl cake_orac_config_tuple_eq_step)
  in subst (fst m) ``A ==> P`` end;

Theorem cake_orac_config_eqs:
  ^orac_eq_prop
Proof
  disch_tac
  \\ drule cake_orac_config_tuple_eq_step
  \\ reverse impl_tac >- fs []
  \\ conj_tac
  \\ TRY (gen_tac \\ pop_assum kall_tac)
  \\ rpt gen_tac
  \\ fs [compile_inc_progs_def, backendTheory.compile_def,
            compile_tap_def, clos_to_bvlTheory.compile_def,
            clos_to_bvlTheory.compile_common_def,
            clos_to_bvlTheory.clos_to_bvl_compile_inc_def, lab_to_targetTheory.compile_def,
            bvl_to_bviTheory.bvl_to_bvi_compile_inc_all_def ]
  \\ rpt (pairarg_tac \\ fs [])
  \\ imp_res_tac attach_bitmaps_SOME \\ fs []
  \\ imp_res_tac known_compile_IS_SOME
  \\ imp_res_tac known_compile_static_conf
  \\ imp_res_tac source_compile_pattern_cfg
  \\ rveq \\ fs []
  \\ fs [known_option_upd_val_spt_eq]
  \\ every_case_tac
  \\ simp []
QED

Theorem decide_inline_reset_spt:
  decide_inline (kc with val_approx_spt updated_by f) = decide_inline kc
Proof
  fs [clos_knownTheory.decide_inline_def, FUN_EQ_THM]
QED

Theorem known_reset_spt:
  !kc. known (kc with val_approx_spt updated_by f) = known (kc)
Proof
  simp [FUN_EQ_THM]
  \\ ho_match_mp_tac clos_knownTheory.known_ind
  \\ rw []
  \\ fs [clos_knownTheory.known_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ TRY (irule listTheory.MAP_CONG)
  \\ rw []
  \\ rpt (pairarg_tac \\ fs [])
  \\ fs [decide_inline_reset_spt, clos_knownTheory.dec_inline_factor_def]
  \\ rpt (CASE_TAC \\ fs [])
QED

Theorem known_reset_to_static_conf:
  known (reset_inline_factor kc) = known (THE (known_static_conf (SOME kc)))
Proof
  fs [clos_knownTheory.known_static_conf_def, known_reset_spt]
QED

Theorem known_co_eq_state_co_inc:
  clos_knownProof$known_co kc co =
  state_co (known_compile_inc (known_static_conf kc)) co
Proof
  Cases_on `kc`
  >- (
    simp [clos_knownTheory.known_static_conf_def, clos_knownTheory.known_compile_inc_def,
        clos_knownProofTheory.known_co_def, FUN_EQ_THM, state_co_def]
  )
  \\ simp [clos_knownTheory.known_static_conf_def, clos_knownTheory.known_compile_inc_def,
      clos_knownProofTheory.known_co_def, FUN_EQ_THM, state_co_def]
  \\ simp [pure_co_def, UNCURRY, clos_to_bvlProofTheory.kcompile_inc_uncurry]
  \\ simp [known_reset_to_static_conf]
  \\ simp [clos_knownTheory.known_static_conf_def, clos_knownTheory.reset_inline_factor_def]
QED

Theorem keep_progs_T[local]:
  keep_progs T = I
Proof
  simp [keep_progs_def, FUN_EQ_THM]
QED

Theorem compile_inc_progs_defs[local] =
  LIST_CONJ [compile_inc_progs_def, keep_progs_T]

Theorem cake_orac_eqs:
  state_co (\c (env_id, decs). inc_compile env_id c
    (source_to_source$inc_compile (source_eval_init$inc_compile_decs decs)))
    (cake_orac (:'a) asm_conf c' src config_tuple1 (\ps. (ps.env_id, ps.source_prog))) =
  cake_orac (:'a) asm_conf c' src (SND o config_tuple1) (\ps. ps.flat_prog)
  /\
  pure_co (flat_to_clos_inc_compile)
    o cake_orac (:'a) asm_conf c' src f1 (\ps. ps.flat_prog) =
  cake_orac (:'a) asm_conf c' src f1 (\ps. ps.clos_prog)
  /\ (
  compile asm_conf c prog = SOME (b,bm:num list,c') /\ clos_c = c.clos_conf ==>
  pure_co (clos_to_bvl$compile_inc clos_c.max_app) o
  pure_co clos_annotate$compile_inc o
  state_co (clos_call$cond_call_compile_inc clos_c.do_call)
    (clos_knownProof$known_co clos_c.known_conf
      (state_co (clos_number$ignore_table clos_number$compile_inc)
        (pure_co (clos_mti$cond_mti_compile_inc clos_c.do_mti
                    clos_c.max_app) o
          cake_orac (:'a) asm_conf c' src (SND o config_tuple1) (\ps. ps.clos_prog)))) =
  cake_orac (:'a) asm_conf c' src config_tuple2 (\ps. ps.bvl_prog)
  )
  /\ (
  compile asm_conf c prog = SOME (b,bm:num list,c') /\ bvl_c = c.bvl_conf ==>
  bvl_to_bviProof$full_co bvl_c
    (cake_orac (:'a) asm_conf c' src config_tuple2 (\ps. ps.bvl_prog)) =
  cake_orac (:'a) asm_conf c' src (SND o SND o SND o SND o SND o config_tuple2) (\ps. ps.bvi_prog)
  )
  /\
  pure_co bvi_to_data_compile_prog o
    cake_orac (:'a) asm_conf c' src f3 (\ps. ps.bvi_prog) =
  cake_orac (:'a) asm_conf c' src f3 (\ps. ps.data_prog)
  /\ (
  compile asm_conf c prog = SOME (b,bm:num list,c') /\
    dc = ensure_fp_conf_ok asm_conf c.data_conf /\
    tr_c = asm_conf.two_reg_arith /\
    reg_c = asm_conf.reg_count -
        (LENGTH asm_conf.avoid_regs + 5) /\
    reg_alg = c.word_to_word_conf.reg_alg
    ==>
  pure_co (MAP (λp. full_compile_single (isa_bits asm_conf) tr_c reg_c reg_alg asm_conf (p,NONE))) o
    pure_co (MAP (compile_part dc)) o cake_orac (:'a) asm_conf c' src f4 (\ps. ps.data_prog) =
  cake_orac (:'a) asm_conf c' src f4 (\ps. ps.word_prog)
  )
  /\
  (
  compile asm_conf c prog = SOME (b,bm:num list,c') ∧ c.stack_conf.perf_calls = F ==>
  (λ((bm0,cfg),prg). (λ(prg2,fs,bm). (cfg,prg2,MAP n2w (append(FST bm))))
    (compile_word_to_stack asm_conf F (asm_conf.reg_count -
      (LENGTH asm_conf.avoid_regs + 5)) prg (Nil, bm0))) ∘
  cake_orac (:'a) asm_conf c' src (SND ∘ SND ∘ SND ∘ SND ∘ SND ∘ config_tuple2) (λps. ps.word_prog) =
  cake_orac (:'a) asm_conf c' src (SND ∘ SND ∘ SND ∘ SND ∘ SND ∘ SND ∘ config_tuple2)
    (λps. (ps.stack_prog,(MAP n2w ps.cur_bm:'a word list)))
  )
  /\
  (
  compile asm_conf c prog = SOME (b,bm:num list,c') /\ reg_nm = c.stack_conf.reg_names /\
    jump = c.stack_conf.jump /\ sp = asm_conf.reg_count -
      (LENGTH asm_conf.avoid_regs + 3) /\
    offs = asm_conf.addr_offset
    ==>
  pure_co (stack_to_lab$compile_no_stubs (arch_wordsize asm_conf.ISA) reg_nm jump offs sp ∘ FST) ∘
  cake_orac (:'a) asm_conf c' src f5 (λps. (ps.stack_prog, (MAP n2w ps.cur_bm:'a word list))) =
  cake_orac (:'a) asm_conf c' src f5 (λps. ps.lab_prog)
  )
Proof
  rw [cake_orac_def, FUN_EQ_THM, config_tuple1_def]
  \\ simp [known_co_eq_state_co_inc, bvl_to_bviProofTheory.full_co_def]
  \\ simp [cake_orac_def, compile_inc_progs_defs, pure_co_def, state_co_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ fs [config_tuple1_def, config_tuple2_def]
  \\ rveq \\ fs []
  (* assumption-free goals need to be proven by now *)
  \\ drule_then assume_tac cake_orac_config_eqs
  \\ gvs []
  >- (
    fs [clos_to_bvlTheory.clos_to_bvl_compile_inc_def,
        config_tuple1_def]
    \\ rpt (pairarg_tac \\ fs [])
    \\ rveq \\ fs []
  )
  >- (
    fs [bvl_to_bviTheory.bvl_to_bvi_compile_inc_all_def, config_tuple2_def]
    \\ rpt (pairarg_tac \\ fs [])
    \\ rveq \\ fs []
  )
QED

val [source_to_flat_orac_eq, flat_to_clos_orac_eq,
    clos_to_bvl_orac_eq, bvl_to_bvi_orac_eq, bvi_to_data_orac_eq,
    data_to_word_orac_eq, word_to_stack_orac_eq, stack_to_lab_orac_eq] =
        map GEN_ALL (CONJUNCTS cake_orac_eqs);

val simple_orac_eqs = LIST_CONJ [source_to_flat_orac_eq, flat_to_clos_orac_eq,
    bvi_to_data_orac_eq];

Theorem cake_orac_0:
  cake_orac (:'a) asm_conf c' src f g 0 = (f c', g (SND (compile_inc_progs T asm_conf c' (src 0))))
Proof
  fs [cake_orac_def, UNCURRY]
  \\ fs [cake_configs_def, state_orac_states_def]
QED

Theorem cake_orac_SUC:
  cake_orac (:'a) asm_conf c' src f g (SUC i) = (let (c'', ps) = cake_orac (:'a) asm_conf c' src I I i in
    let c''' = FST (compile_inc_progs T asm_conf c'' (src i) : config # backend_progs) in
    (f c''', g (SND (compile_inc_progs T asm_conf c''' (src (SUC i))))))
Proof
  simp [cake_orac_def, cake_configs_def, state_orac_states_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ rveq \\ fs []
QED

Theorem cake_configs_state_prefix[local]:
  ∀i src src'.
    (∀j. j < i ⇒ src j = src' j) ⇒
    cake_configs (:'a) asm_conf c src i = cake_configs (:'a) asm_conf c src' i
Proof
  simp [cake_configs_def]
  \\ Induct \\ simp [state_orac_states_def]
  \\ rpt strip_tac
  \\ `state_orac_states (compile_inc_progs T asm_conf) c src i =
      state_orac_states (compile_inc_progs T asm_conf) c src' i` by
       (first_x_assum irule \\ rw []
        \\ first_x_assum irule \\ simp [])
  \\ `src i = src' i` by simp []
  \\ simp []
QED

Theorem cake_configs_prefix:
  (∀j. j < i ⇒ src j = src' j) ⇒
  FST (cake_orac (:'a) asm_conf c src f g i) = FST (cake_orac (:'a) asm_conf c src' f g i)
Proof
  rw [cake_orac_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ `cake_configs (:'a) asm_conf c src i = cake_configs (:'a) asm_conf c src' i` by
       (irule cake_configs_state_prefix \\ simp [])
  \\ fs []
QED

Theorem cake_orac_prefix:
  (∀j. j ≤ i ⇒ src j = src' j) ⇒
  cake_orac (:'a) asm_conf c src f g i = cake_orac (:'a) asm_conf c src' f g i
Proof
  rw [cake_orac_def]
  \\ `cake_configs (:'a) asm_conf c src i = cake_configs (:'a) asm_conf c src' i` by
       (irule cake_configs_state_prefix \\ rw []
        \\ first_x_assum irule \\ simp [])
  \\ `src i = src' i` by simp []
  \\ simp []
QED

Theorem compile_inc_progs_src_env_tup[local]:
  compile_inc_progs T asm_conf cfg p = (cfg', progs) ==>
  progs.env_id = FST p /\ progs.source_prog = SND p
Proof
  simp [compile_inc_progs_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ rw [] \\ simp []
QED

Theorem cake_orac_SUC2:
  cake_orac (:'a) asm_conf c' src f g (SUC i) = (
    let (c'', ps) = cake_orac (:'a) asm_conf c' src I I i in
    let c''' = FST (compile_inc_progs T asm_conf c'' (ps.env_id, ps.source_prog) : config # backend_progs) in
    (f c''', g (SND (compile_inc_progs T asm_conf c''' (src (SUC i))))))
Proof
  simp [cake_orac_def, cake_configs_def, state_orac_states_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ rveq \\ fs []
  \\ imp_res_tac compile_inc_progs_src_env_tup
  \\ simp []
QED

Theorem from_clos_conf_EX:
  from_clos asm_conf c p = v ==>
  ?cc p. from_bvl asm_conf (c with clos_conf := cc) p = v
Proof
  fs [from_clos_def]
  \\ pairarg_tac \\ fs []
  \\ metis_tac []
QED

Theorem from_bvl_conf_EX:
  from_bvl asm_conf c p = v ==>
  ?st bvlcu p.
    from_bvi asm_conf (c with <| bvl_conf updated_by bvlcu;
    clos_conf updated_by (λc. c with start := st) |>) p = v
Proof
  fs [from_bvl_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ metis_tac []
QED

Theorem from_bvi_conf_EX:
  from_bvi asm_conf c p = v ==>
  ?p. from_data asm_conf c p = v
Proof
  fs [from_bvi_def]
  \\ metis_tac []
QED

Theorem from_data_conf_EX:
  from_data asm_conf c p = v ==>
  ?wcu p. from_word asm_conf (c with word_to_word_conf updated_by wcu) p = v
Proof
  fs [from_data_def]
  \\ pairarg_tac \\ fs []
  \\ metis_tac []
QED

Theorem from_word_conf_EX:
  from_word asm_conf c p = v ==>
  ?wc p bm. from_stack asm_conf (c with word_conf := wc) p bm = v
Proof
  fs [from_word_def]
  \\ pairarg_tac \\ fs []
  \\ metis_tac []
QED

Theorem from_stack_conf_EX:
  from_stack asm_conf c p bm = v ==>
  ?p. from_lab asm_conf c p bm = v
Proof
  fs [from_stack_def]
  \\ metis_tac []
QED

Theorem from_lab_conf_EX:
  from_lab asm_conf c p bm = SOME (bytes, bitmap, c') ==>
  ?lc. c' = c with <| lab_conf := lc; symbols := lc.sec_pos_len |>
Proof
  Cases_on `THE (compile asm_conf c.lab_conf p)`
  \\ Cases_on `compile asm_conf c.lab_conf p`
  \\ fs [from_lab_def, attach_bitmaps_def]
  \\ metis_tac []
QED

val from_EXS = [
    from_clos_conf_EX,
    from_bvl_conf_EX,
    from_bvi_conf_EX,
    from_data_conf_EX,
    from_word_conf_EX,
    from_stack_conf_EX,
    from_lab_conf_EX]

(*
Theorem MAP_compile_distinct_setglobals:
  BAG_ALL_DISTINCT (flatProps$elist_globals es) ⇒
  BAG_ALL_DISTINCT (closProps$elist_globals (flat_to_clos_compile m es))
Proof
  fs [closPropsTheory.elist_globals_FOLDR, MAP_MAP_o, o_DEF,
    GSYM pat_to_closProofTheory.set_globals_eq, ETA_THM,
    patPropsTheory.elist_globals_FOLDR]
QED
*)

Theorem oracle_monotonic_globals_flat_to_clos:
  flatProps$no_Mat_decs p /\
  (!n. flatProps$no_Mat_decs (SND (orac n))) /\
  oracle_monotonic (IMAGE SUC ∘ SET_OF_BAG ∘ flatProps$elist_globals
        ∘ SND) $<
    (0 INSERT IMAGE SUC (SET_OF_BAG (flatProps$elist_globals p)))
    orac ==>
  oracle_monotonic (SET_OF_BAG ∘ closProps$elist_globals ∘ FST ∘ SND) $<
    (SET_OF_BAG (closProps$elist_globals (compile_prog p)))
    (pure_co flat_to_clos_inc_compile ∘ orac)
Proof
  rw []
  \\ pop_assum mp_tac
  \\ match_mp_tac backendPropsTheory.oracle_monotonic_subset
  \\ simp [flat_to_closTheory.inc_compile_decs_def, closPropsTheory.elist_globals_append,
           clos_interpProofTheory.elist_globals_insert_interp]
  \\ simp [PULL_FORALL, compile_prog_set_globals]
  \\ simp [PULL_FORALL, compile_decs_set_globals]
  \\ fs [SUBSET_DEF] \\ rw [] \\ fs []
QED

Theorem cake_orac_eq_I:
  !f g. cake_orac (:'a) asm_conf c syntax f g = (f ## g) o cake_orac (:'a) asm_conf c syntax I I
Proof
  simp [FUN_EQ_THM, cake_orac_def, UNCURRY]
QED

Theorem cake_orac_invariant:
  P (f c) /\
  (!c prog. P (f c) ==> P (f (FST (compile_inc_progs T asm_conf c prog : config # backend_progs)))) ==>
  (!i. P (FST (cake_orac (:'a) asm_conf c syntax f g i)))
Proof
  disch_tac
  \\ simp [Once cake_orac_eq_I]
  \\ Induct
  \\ simp [cake_orac_0, cake_orac_SUC2]
  \\ fs [UNCURRY]
QED

fun conseq xs = ConseqConv.CONSEQ_REWRITE_TAC (xs, [], [])

fun qsubpat_x_assum tac = let
    fun m t = can (find_term (can (match_term t)))
    fun ttac t thm = if m t (concl thm) then tac thm else NO_TAC
  in Tactical.Q_TAC (fn t => first_x_assum (ttac t)) end

Theorem bvl_to_bvi_compile_semantics2:
  bvl_to_bvi_compile start c prog =
    (start',prog',inlines,bvi_inlines,n1,n2,n3) ∧
  (?v. FST (co 0) = (inlines, n1, n2, n3, bvi_inlines, v)) ∧
  (∀n. ALL_DISTINCT (MAP FST (SND (co n)))) ∧
  ALL_DISTINCT (MAP FST prog) ∧
  is_state_oracle (bvi_tailrec_compile_prog c.do_tailrec)
    (state_co bvl_to_bvi_compile_inc
      (state_co (bvl_inline_compile_inc c.inline_size_limit
          c.split_main_at_seq c.exp_cut) co)) ∧
  is_state_oracle (bvi_tmc_compile_prog c.do_tmc)
    (state_co (bvi_tailrec_compile_prog c.do_tailrec)
      (state_co bvl_to_bvi_compile_inc
        (state_co (bvl_inline_compile_inc c.inline_size_limit
            c.split_main_at_seq c.exp_cut) co)))
  ⇒
  bvlSem$semantics ffi0 (fromAList prog) co (bvl_to_bviProof$full_cc c cc)
    pe start ≠ Fail ⇒
  bviSem$semantics ffi0 (fromAList prog') (bvl_to_bviProof$full_co c co)
    cc pe aw start' =
  bvlSem$semantics (ffi0 : 'ffi ffi_state) (fromAList prog)
    co (bvl_to_bviProof$full_cc c cc) pe start
Proof
  rw []
  \\ irule bvl_to_bviProofTheory.compile_semantics
  \\ fs []
  \\ Induct
  >- (
    fs []
    \\ fs [bvl_to_bviTheory.compile_def]
    \\ rpt (pairarg_tac \\ fs [])
    \\ rveq \\ fs []
    \\ imp_res_tac bvi_tailrecProofTheory.compile_prog_next_mono
    \\ imp_res_tac bvi_tmcProofTheory.compile_prog_next_mono
    \\ rveq \\ fs []
    \\ simp [bvl_to_bviProofTheory.mult_nss_in_ns_2]
    \\ simp [bvl_to_bviProofTheory.in_ns_def,
             backend_commonTheory.bvl_to_bvi_namespaces_def]
  )
  (* step: ns-2 next-name evolves by bvi_tailrec, ns-3 by bvi_tmc *)
  \\ qpat_x_assum `is_state_oracle (bvi_tailrec_compile_prog _) _` assume_tac
  \\ drule is_state_oracle_k
  \\ disch_then (qspecl_then [`n`] assume_tac)
  \\ fs [backendPropsTheory.FST_state_co]
  \\ qpat_x_assum `is_state_oracle (bvi_tmc_compile_prog _) _` assume_tac
  \\ drule is_state_oracle_k
  \\ disch_then (qspecl_then [`n`] assume_tac)
  \\ fs [backendPropsTheory.FST_state_co]
  \\ qmatch_goalsub_abbrev_tac `bvi_tailrec_compile_prog c.do_tailrec tst tpr`
  \\ Cases_on `bvi_tailrec_compile_prog c.do_tailrec tst tpr`
  \\ qmatch_goalsub_abbrev_tac `bvi_tmc_compile_prog c.do_tmc cst cpr`
  \\ Cases_on `bvi_tmc_compile_prog c.do_tmc cst cpr`
  \\ imp_res_tac bvi_tailrecProofTheory.compile_prog_next_mono
  \\ imp_res_tac bvi_tmcProofTheory.compile_prog_next_mono
  \\ fs [PAIR_FST_SND_EQ, backendPropsTheory.FST_state_co]
  \\ rveq \\ fs []
  \\ fs [bvl_to_bviProofTheory.in_ns_def]
  \\ metis_tac [arithmeticTheory.ADD_COMM, arithmeticTheory.MOD_TIMES,
        EVAL ``0 < bvl_to_bvi_namespaces``]
QED

Theorem compile_no_stubs_wrap_pure_co:
  (λn. (let (c,p,b) = coracle n in
    (c, stack_to_lab$compile_no_stubs aw rn j offs sp p)))
    =
  (pure_co (stack_to_lab$compile_no_stubs aw rn j offs sp o FST) o coracle)
Proof
  rw [FUN_EQ_THM, pure_co_def]
  \\ rpt (pairarg_tac \\ fs [])
QED

Theorem full_make_init_semantics2 = full_make_init_semantics
  |> REWRITE_RULE [compile_no_stubs_wrap_pure_co]

Theorem data_num_stubs_LE_tailrec_compile:
  data_num_stubs <= nn2 /\ EVERY ($<= data_num_stubs) (MAP FST (orac n)) ==>
  EVERY ($<= data_num_stubs)
    (MAP FST (state_co_progs (bvi_tailrec_compile_prog do_it) nn2 orac n))
Proof
  disch_tac
  \\ fs [state_co_progs_def]
  \\ qmatch_goalsub_abbrev_tac `bvi_tailrec_compile_prog do_it st_n prog_n`
  \\ Cases_on `bvi_tailrec_compile_prog do_it st_n prog_n`
  \\ rw [EVERY_MEM]
  \\ drule (GEN_ALL bvi_tailrecProofTheory.compile_prog_MEM)
  \\ disch_then drule
  \\ rw []
  >- (
   fs [EVERY_MEM]
  )
  \\ qsuff_tac `data_num_stubs <= st_n` \\ fs []
  \\ unabbrev_all_tac
  \\ Q.SPEC_TAC (`n`, `n`)
  \\ Induct \\ fs [state_orac_states_def]
  \\ qmatch_goalsub_abbrev_tac `bvi_tailrec_compile_prog do_it st_n prog_n`
  \\ Cases_on `bvi_tailrec_compile_prog do_it st_n prog_n`
  \\ drule bvi_tailrecProofTheory.compile_prog_next_mono
  \\ rw []
QED

Theorem data_num_stubs_LE_bvl_bvi_compile:
  EVERY ($<= data_num_stubs)
    (MAP FST (state_co_progs bvl_to_bvi_compile_inc nn1 orac n))
Proof
  fs [state_co_progs_def]
  \\ qmatch_goalsub_abbrev_tac `bvl_to_bvi_compile_inc st_n prog_n`
  \\ Cases_on `bvl_to_bvi_compile_inc st_n prog_n`
  \\ rw [EVERY_MEM]
  \\ drule (GEN_ALL bvl_to_bviProofTheory.compile_inc_next_range)
  \\ disch_then drule
  \\ `data_num_stubs <= bvl_num_stubs` by EVAL_TAC
  \\ CASE_TAC
  \\ rw []
QED

Theorem configs_nn2_MULT_namespaces:
  ?k. (cake_configs (:'a) asm_conf c' syntax n).bvl_conf.next_name2
    = c'.bvl_conf.next_name2 + (k * bvl_to_bvi_namespaces)
Proof
  Induct_on `n` \\ fs [cake_configs_def, state_orac_states_def]
  >- (qexists_tac `0` \\ simp [])
  \\ simp [compile_inc_progs_def, bvl_to_bviTheory.bvl_to_bvi_compile_inc_all_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ drule bvi_tailrecProofTheory.compile_prog_next_mono
  \\ rw []
  \\ rveq \\ fs []
  \\ metis_tac [arithmeticTheory.RIGHT_ADD_DISTRIB]
QED

Theorem configs_nn2_MOD_namespaces:
  (cake_configs (:'a) asm_conf c' syntax n).bvl_conf.next_name2
        MOD bvl_to_bvi_namespaces
    = c'.bvl_conf.next_name2 MOD bvl_to_bvi_namespaces
Proof
  mp_tac configs_nn2_MULT_namespaces
  \\ rw []
  \\ simp [EVAL ``0 < bvl_to_bvi_namespaces``]
QED

Theorem configs_nn3_MULT_namespaces:
  ?k. (cake_configs (:'a) asm_conf c' syntax n).bvl_conf.next_name3
    = c'.bvl_conf.next_name3 + (k * bvl_to_bvi_namespaces)
Proof
  Induct_on `n` \\ fs [cake_configs_def, state_orac_states_def]
  >- (qexists_tac `0` \\ simp [])
  \\ simp [compile_inc_progs_def, bvl_to_bviTheory.bvl_to_bvi_compile_inc_all_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ drule bvi_tmcProofTheory.compile_prog_next_mono
  \\ rw []
  \\ rveq \\ fs []
  \\ metis_tac [arithmeticTheory.RIGHT_ADD_DISTRIB]
QED

Theorem configs_nn3_MOD_namespaces:
  (cake_configs (:'a) asm_conf c' syntax n).bvl_conf.next_name3
        MOD bvl_to_bvi_namespaces
    = c'.bvl_conf.next_name3 MOD bvl_to_bvi_namespaces
Proof
  mp_tac configs_nn3_MULT_namespaces
  \\ rw []
  \\ simp [EVAL ``0 < bvl_to_bvi_namespaces``]
QED

Theorem configs_nn2_MOD_namespaces_ok:
  compile asm_conf c prog = SOME (b,bm:num list,c') /\ backend_config_ok asm_conf c ==>
  c'.bvl_conf.next_name2 MOD bvl_to_bvi_namespaces = 2
Proof
  fs [backendTheory.compile_def, compile_tap_def, bvl_to_bviTheory.compile_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ rw []
  \\ drule_then assume_tac attach_bitmaps_SOME
  \\ rveq \\ fs []
  \\ drule bvi_tailrecProofTheory.compile_prog_next_mono
  \\ rw [] \\ simp [EVAL ``0 < bvl_to_bvi_namespaces``]
  \\ EVAL_TAC
QED

Theorem configs_nn3_MOD_namespaces_ok:
  compile asm_conf c prog = SOME (b,bm:num list,c') /\ backend_config_ok asm_conf c ==>
  c'.bvl_conf.next_name3 MOD bvl_to_bvi_namespaces = 3
Proof
  fs [backendTheory.compile_def, compile_tap_def, bvl_to_bviTheory.compile_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ rw []
  \\ drule_then assume_tac attach_bitmaps_SOME
  \\ rveq \\ fs []
  \\ drule bvi_tmcProofTheory.compile_prog_next_mono
  \\ rw [] \\ simp [EVAL ``0 < bvl_to_bvi_namespaces``]
  \\ EVAL_TAC
QED

Theorem bvl_to_bvi_compile_inc_all_num_stubs_LE:
  bvl_to_bvi_compile_inc_all c bvl = (c', bvi) ==>
  bvl_num_stubs <= c.next_name2 /\ bvl_num_stubs <= c.next_name3 ==>
  EVERY ($<= bvl_num_stubs) (MAP FST bvi)
Proof
  rw [EVERY_MEM, bvl_to_bviTheory.bvl_to_bvi_compile_inc_all_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ rveq \\ fs []
  (* bvi_inline runs last and preserves names, so the final program's names
     are bvi_tmc's output: a name is either in the bvi_tailrec output, or a
     fresh ns-3 name (>= next_name3 >= num_stubs) *)
  \\ imp_res_tac bvi_inlineProofTheory.compile_inc_MAP_FST
  \\ fs []
  \\ drule (GEN_ALL bvi_tmcProofTheory.compile_prog_MEM)
  \\ disch_then drule
  \\ strip_tac
  >- (
    drule (GEN_ALL bvi_tailrecProofTheory.compile_prog_MEM)
    \\ disch_then drule
    \\ rw [] \\ fs []
    \\ drule (GEN_ALL bvl_to_bviProofTheory.compile_inc_next_range)
    \\ disch_then drule
    \\ rw [])
  \\ fs []
QED

Theorem bvl_num_stubs_LE_bvi_prog:
  compile asm_conf c prog = SOME (b,bm:num list,c') ==>
  EVERY ($<= bvl_num_stubs)
    (MAP FST (SND (cake_orac (:'a) asm_conf c' syntax f (\ps. ps.bvi_prog) n)))
Proof
  rw [cake_orac_def]
  \\ simp [compile_inc_progs_def, keep_progs_T]
  \\ rpt (pairarg_tac \\ fs [])
  \\ rveq \\ fs []
  \\ drule (GEN_ALL bvl_to_bvi_compile_inc_all_num_stubs_LE)
  \\ disch_then irule
  \\ `bvl_num_stubs <= c'.bvl_conf.next_name2 /\
      bvl_num_stubs <= c'.bvl_conf.next_name3` by (
    fs [backendTheory.compile_def, compile_tap_def, bvl_to_bviTheory.compile_def]
    \\ rpt (pairarg_tac \\ fs [])
    \\ drule_then assume_tac attach_bitmaps_SOME
    \\ rveq \\ fs []
    \\ imp_res_tac bvi_tailrecProofTheory.compile_prog_next_mono
    \\ imp_res_tac bvi_tmcProofTheory.compile_prog_next_mono
    \\ rw [])
  \\ conj_tac
  >- (mp_tac configs_nn2_MULT_namespaces \\ rw [] \\ fs [])
  \\ mp_tac configs_nn3_MULT_namespaces \\ rw [] \\ fs []
QED

Theorem stack_to_lab_orac_eq_std_sym = stack_to_lab_orac_eq
  |> SIMP_RULE std_ss []
  |> SPEC_ALL |> UNDISCH_ALL |> GSYM |> DISCH_ALL

Definition state_co_fun_def:
  state_co_fun f_inc x =
    let ((cfg1, cfg2), p) = x in
    let (_, p') = f_inc cfg1 p in
    (cfg2, p')
End

Theorem state_co_eq_comp:
  state_co f_inc orac = state_co_fun f_inc o orac
Proof
  fs [state_co_def, state_co_fun_def, FUN_EQ_THM]
QED

Theorem is_state_oracle_cake_orac_comp:
  (!i ps'.
    let (c'', ps) = compile_inc_progs T asm_conf (cake_configs (:'a) asm_conf c' syntax i) (syntax i) in
    let ((f_c, _), f_p) = f (g (cake_configs (:'a) asm_conf c' syntax i), h ps) in
    let ((f_c', _), _) = f (g c'', ps') in
    f_c' = FST (f_inc f_c f_p))
  ==>
  is_state_oracle f_inc (f o cake_orac (:'a) asm_conf c' syntax g h)
Proof
  rw [is_state_oracle_def]
  \\ simp [cake_orac_SUC]
  \\ first_x_assum (qspecl_then [`n`] mp_tac)
  \\ simp [cake_orac_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ qmatch_goalsub_abbrev_tac `f (g c_x, h p_x)`
  \\ disch_then (qspecl_then [`h p_x`] mp_tac)
  \\ pairarg_tac \\ fs []
QED

Theorem is_state_oracle_cake_orac = is_state_oracle_cake_orac_comp
  |> Q.GEN `f` |> Q.ISPEC `I : (('x # 'y) # 'z -> ('x # 'y) # 'z)`
  |> REWRITE_RULE [combinTheory.I_o_ID]

Theorem cake_orac_clos_is_state:
  is_state_oracle clos_to_bvl_compile_inc
    (cake_orac (:'a) asm_conf c' syntax (\c. (c.clos_conf, ())) (\ps. ps.clos_prog))
Proof
  match_mp_tac is_state_oracle_cake_orac
  \\ rw []
  \\ fs [compile_inc_progs_defs]
  \\ rpt (pairarg_tac \\ fs [])
  \\ rveq \\ fs []
QED

Theorem cake_orac_source_is_state:
  is_state_oracle
    (\c (env_id, decs). inc_compile env_id c (source_to_source$inc_compile (source_eval_init$inc_compile_decs decs)))
    (cake_orac (:'a) asm_conf c' syntax config_tuple1 (\ps. (ps.env_id, ps.source_prog)))
Proof
  match_mp_tac is_state_oracle_cake_orac
  \\ rw []
  \\ fs [compile_inc_progs_def, config_tuple1_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ rveq \\ fs []
QED

Theorem SND_flat_to_clos_inc_compile[local] =
    REWRITE_CONV [flat_to_closTheory.inc_compile_decs_def]
        ``SND (flat_to_clos_inc_compile p)``

Theorem is_state_oracle_cake_orac_to_comp:
  is_state_oracle f_inc (cake_orac (:'a) asm_conf c' syntax st_f ps_f) ==>
  compile asm_conf c prog = SOME (b,bm:num list,c') ==>
  (!c'' ps c''' g_p'.
    ^cake_orac_config_inv_f c'' = ^cake_orac_config_inv_f c ==>
    (* f step *)
    let (f_c', _) = f_inc (FST (st_f c'')) (ps_f ps) in
    (* g step *)
    let ((g_c, _), g_p) = adj (g c'', h ps) in
    let (g_c', _) = g_inc g_c g_p in
    (* for some c''', if f step agrees, g step should agree *)
    f_c' = FST (st_f c''') ==> g_c' = FST (FST (adj (g c''', g_p')))) ==>
  is_state_oracle g_inc (adj o cake_orac (:'a) asm_conf c' syntax g h)
Proof
  rw [is_state_oracle_def]
  \\ first_x_assum (qspecl_then [`n`] mp_tac)
  \\ simp [cake_orac_def]
  \\ first_x_assum (qspecl_then [`(cake_configs (:'a) asm_conf c' syntax n)`] mp_tac)
  \\ rpt (pairarg_tac \\ fs [])
  \\ drule_then (fn t => simp [t]) cake_orac_config_eqs
  \\ fs [UNCURRY]
  \\ metis_tac []
QED

Theorem BAG_ALL_DISTINCT_BAG_IMAGE_SUC[local,simp]:
  BAG_ALL_DISTINCT s ⇒  BAG_ALL_DISTINCT (BAG_IMAGE SUC s)
Proof
  fs [BAG_ALL_DISTINCT] \\ rw []
  \\ rw [BAG_IMAGE_DEF,BAG_FILTER_DEF]
  \\ fs [BAG_IMAGE_DEF,BAG_FILTER_DEF]
  \\ rewrite_tac [DECIDE “n ≤ 1 ⇔ n = 0 ∨ n = SUC 0”]
  \\ asm_simp_tac bool_ss [BCARD_0]
  \\ asm_simp_tac bool_ss [BCARD_SUC]
  \\ fs [FUN_EQ_THM]
  \\ Cases_on ‘e’ \\ fs [EMPTY_BAG]
  \\ ‘s n ≤ 1’ by fs []
  \\ Cases_on ‘s n = 0’ \\ fs []
  \\ disj2_tac
  \\ qexists_tac ‘{||}’ \\ fs []
  \\ qexists_tac ‘n’
  \\ rw [BAG_INSERT,EMPTY_BAG]
QED

Theorem BAG_ALL_DISTINCT_BAG_IMAGE_SUC'[local,simp]:
  BAG_ALL_DISTINCT s ⇒  BAG_ALL_DISTINCT ({|0|} ⊎ BAG_IMAGE SUC s)
Proof
  fs [bagTheory.BAG_ALL_DISTINCT_BAG_UNION,BAG_ALL_DISTINCT_BAG_IMAGE_SUC]
  \\ fs [BAG_DISJOINT]
QED

Theorem cake_orac_clos_syntax_oracle_ok:
  compile asm_conf (c : config) prog = SOME (b, bm:num list, c') /\
  compile c2 clos_prog = (clos_c', clos_prog') /\
  (?st. c'.clos_conf = clos_c' with start := st) /\
  c2 = c.clos_conf /\ clos_prog = SND (to_clos c prog) /\
  1 <= c.clos_conf.max_app /\ c.clos_conf.max_app ≤ max_app_limit /\
  c.source_conf = prim_src_config ==>
  clos_to_bvlProof$syntax_oracle_ok c.clos_conf clos_c' clos_prog
     (cake_orac (:'a) asm_conf c' syntax (SND ∘ config_tuple1) (λps.ps.clos_prog))
Proof
  rw []
  \\ simp [to_clos_def, to_flat_def, flatPropsTheory.elist_globals_REVERSE]
  \\ rpt (pairarg_tac \\ fs [])
  \\ rveq \\ fs []
  \\ simp [syntax_oracle_ok_def, to_clos_def]
  \\ simp [backendPropsTheory.FST_state_co, cake_orac_0,
      config_tuple1_def, FST_inc_compile_syntactic_props,
      compile_prog_syntactic_props]
  \\ simp [clos_knownProofTheory.syntax_ok_def]
  \\ simp [GSYM simple_orac_eqs]
  \\ csimp [FST_inc_compile_syntactic_props]
  \\ simp [PULL_FORALL] \\ rpt gen_tac
  \\ conseq [FST_inc_compile_esgc_free, compile_prog_esgc_free,
    oracle_monotonic_globals_flat_to_clos]
  \\ DEP_REWRITE_TAC [FST_inc_compile_set_globals, compile_prog_set_globals]
  \\ csimp []
  \\ fs [PAIR_FST_SND_EQ |> Q.ISPEC `source_to_flat$compile c p`, SND_state_co]
  \\ rveq
  \\ simp [UNCURRY, compile_no_Mat, inc_compile_no_Mat, inc_compile_esgc_free,
        EVERY_MAP |> REWRITE_RULE [GSYM o_DEF] |> GSYM,
        inc_compile_globals_BAG_ALL_DISTINCT,
        compile_globals_BAG_ALL_DISTINCT,
        source_to_flatProofTheory.compile_esgc_free,
        SND_flat_to_clos_inc_compile, compile_prog_syntactic_props]
  \\ simp [Q.prove (`prim_src_config.mod_env.v = msEmpty`, EVAL_TAC)]
  \\ qpat_assum `compile _ c _ = SOME _`
    (assume_tac o REWRITE_RULE [compile_eq_from_source])
  \\ fs [from_source_def, from_flat_def,
        to_clos_def, to_flat_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ rveq \\ fs []
  \\ drule_then (fn t => conseq [t])
       (Q.GEN ‘f’ monotonic_globals_state_co_compile
        |> Q.ISPEC ‘source_to_source$inc_compile o
                    source_eval_init$inc_compile_decs’
        |> SIMP_RULE std_ss [combinTheory.o_THM])
  \\ simp [cake_orac_0, config_tuple1_def]
  \\ rename [`compile prim_src_config _ = (source_conf',_)`]
  \\ `source_conf' = c'.source_conf` by (
    EVERY (map imp_res_tac from_EXS)
    \\ fs [] \\ rfs []
    \\ rveq \\ fs []
  )
  \\ simp [simple_orac_eqs, cake_orac_source_is_state]
  \\ Q.ISPECL_THEN [`c'`] assume_tac (Q.GEN `c'` cake_orac_clos_is_state)
  (* should just be is_state_oracle assumptions by now *)
  \\ rw []
  \\ REWRITE_TAC [state_co_eq_comp, o_ASSOC, known_co_eq_state_co_inc]
  \\ drule_then (drule_then irule) (GEN_ALL is_state_oracle_cake_orac_to_comp)
  \\ fs [state_co_fun_def, pure_co_def, config_tuple1_def,
        clos_to_bvlTheory.clos_to_bvl_compile_inc_def]
  \\ rpt (gen_tac ORELSE disch_tac ORELSE (pairarg_tac \\ fs []))
  \\ fs [clos_to_bvlTheory.config_component_equality]
  \\ rveq \\ fs []
  \\ rveq \\ fs []
  >- (
    fs [SPEC T clos_callTheory.cond_call_compile_inc_def]
    \\ rveq \\ fs []
    \\ fs [PAIR_FST_SND_EQ]
  )
  >- (
    fs [IS_SOME_EXISTS]
    \\ rfs [clos_knownTheory.known_static_conf_def,
            clos_knownTheory.known_compile_inc_def, kcompile_inc_uncurry]
    \\ fs [known_reset_to_static_conf]
    \\ fs [clos_knownTheory.known_static_conf_def, clos_knownTheory.reset_inline_factor_def,
clos_knownTheory.option_val_approx_spt_def, clos_knownTheory.option_upd_val_spt_def]
    \\ fs [Q.ISPEC `SOME z` boolTheory.EQ_SYM_EQ]
  )
QED

Theorem cake_orac_bvl_ALL_DISTINCT:
  compile asm_conf c prog = SOME (b,bm:num list,c') ==>
  ALL_DISTINCT (MAP FST (SND (cake_orac (:'a) asm_conf c' syntax f (λps. ps.bvl_prog) n)))
Proof
  rw []
  \\ qsuff_tac `ALL_DISTINCT (MAP FST (SND (cake_orac (:'a) asm_conf c' syntax config_tuple2
        (λps. ps.bvl_prog) n)))`
  >- (simp [cake_orac_def, UNCURRY])
  \\ drule clos_to_bvl_orac_eq
  \\ simp []
  \\ disch_then (fn t => simp [GSYM t])
  \\ simp [SND_state_co]
  \\ irule compile_inc_phases_all_distinct
  \\ simp [clos_to_bvlProofTheory.SND_cond_mti_compile_inc]
  \\ rw [cake_orac_def, UNCURRY]
  \\ simp [compile_inc_progs_defs, UNCURRY, SND_flat_to_clos_inc_compile]
QED

Theorem bvl_to_bvi_compile_inc_all_DISTINCT:
  bvl_to_bvi_compile_inc_all c p = (c', p') /\
  ALL_DISTINCT (MAP FST p) /\ c.next_name2 MOD bvl_to_bvi_namespaces = 2 /\
  c.next_name3 MOD bvl_to_bvi_namespaces = 3 ==>
  ALL_DISTINCT (MAP FST p')
Proof
  mp_tac (GEN_ALL ALL_DISTINCT_MAP_FST_SND_full_co
    |> Q.SPECL [`n`,
         `K ((c.inlines, c.next_name1, c.next_name2, c.next_name3,
              c.bvi_inlines, cfg), p)`, `c`])
  \\ simp [bvl_to_bviTheory.bvl_to_bvi_compile_inc_all_def, full_co_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ simp [state_co_def]
  \\ rw []
  \\ simp []
QED

Theorem cake_orac_stack_ALL_DISTINCT:
  compile asm_conf c prog = SOME (b,bm:num list,c') ==>
  ALL_DISTINCT (MAP FST (FST (SND (cake_orac (:'a) asm_conf c' syntax
    (SND ∘ SND ∘ SND ∘ SND ∘ SND ∘ SND ∘ config_tuple2)
    (λps. (ps.stack_prog,(MAP n2w ps.cur_bm:'a word list))) n))))
Proof
  rw []
  \\ drule_then (qspecl_then [`syntax`,`n`] mp_tac) cake_orac_bvl_ALL_DISTINCT
  \\ simp [cake_orac_def, compile_inc_progs_defs]
  \\ rpt (pairarg_tac \\ fs [])
  \\ rveq \\ rw []
  \\ imp_res_tac word_to_stackProofTheory.MAP_FST_compile_word_to_stack
  \\ fs []
  \\ simp [MAP_MAP_o, o_DEF]
  \\ simp[word_to_wordTheory.full_compile_single_def, UNCURRY]
  \\ simp [ETA_THM]
  \\ drule_then irule bvl_to_bvi_compile_inc_all_DISTINCT
  \\ simp [configs_nn2_MOD_namespaces, configs_nn3_MOD_namespaces]
  \\ fs [backendTheory.compile_def, compile_tap_def, bvl_to_bviTheory.compile_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ drule attach_bitmaps_SOME
  \\ drule bvi_tailrecProofTheory.compile_prog_next_mono
  \\ imp_res_tac bvi_tmcProofTheory.compile_prog_next_mono
  \\ rw []
  \\ simp []
  \\ EVAL_TAC
  \\ simp []
QED

Theorem MAP_full_compile_single_to_compile:
  Abbrev (pp = MAP (\p. full_compile_single bits asm_c.two_reg_arith reg_count
      reg_alg asm_c (p, NONE)) pp0) /\
  reg_count = (asm_c.reg_count - (LENGTH asm_c.avoid_regs + 5)) /\
  bits = isa_bits asm_c ==>
  ∃wc ign. word_to_word$compile wc asm_c pp0 = (ign, pp)
Proof
  rw [word_to_wordTheory.compile_def]
  \\ qexists_tac`<| col_oracle := []; reg_alg := reg_alg |>`
  \\ simp[]
  \\ simp[word_to_wordTheory.next_n_oracle_def]
  \\ simp[Abbr`pp`]
  \\ rw[]
  \\ simp[LIST_EQ_REWRITE, EL_MAP, EL_ZIP, EL_REPLICATE]
QED

Theorem compile_to_word_conventions2:
  compile wc ac (p:(num # num # wordLang$prog # metadata) list) = (_,ps) ∧
  EVERY (λ(_,_,prg,_). wordConvs$no_share_inst prg ∨ ac.ISA ≠ Ag32) p ==>
  MAP FST ps = MAP FST p ∧
  LIST_REL wordConvs$labels_rel
    (MAP (wordConvs$extract_labels ∘ FST ∘ SND ∘ SND) p)
    (MAP (wordConvs$extract_labels ∘ FST ∘ SND ∘ SND) ps) ∧
  EVERY (λ(n,m,prog,md).
    wordConvs$flat_exp_conventions prog ∧
    wordConvs$post_alloc_conventions (isa_bits ac)
      (ac.reg_count - (5 + LENGTH ac.avoid_regs)) prog ∧
    (isa_bits ac = dimindex (:'a) ∧
     EVERY (λ(n,m,prog,md).
              wordConvs$every_inst (wordConvs$inst_ok_less ac) prog)
           p ∧ addr_offset_ok ac 0 ∧ hw_offset_ok ac 0 ∧
     byte_offset_ok ac 0 ⇒
               wordConvs$full_inst_ok_less ac prog) ∧
              (ac.two_reg_arith ⇒
               wordConvs$every_inst wordConvs$two_reg_inst prog) ∧
              (wordConvs$no_share_inst prog ∨ ac.ISA ≠ Ag32)) ps
Proof
  rw []
  \\ mp_tac word_to_wordProofTheory.compile_to_word_conventions
  \\ simp [] \\ rw[]
QED

Theorem sec_labels_ok_FST_code_labels_Section_num:
  EVERY sec_labels_ok code ==>
  IMAGE FST (get_code_labels code) = set (MAP Section_num code)
Proof
  simp[labPropsTheory.IMAGE_FST_get_code_labels]
QED

Theorem stack_labels_ok_FST_code_labels_Section_num:
  stack_to_labProof$labels_ok code ==>
  IMAGE FST (get_code_labels code) = set (MAP Section_num code)
Proof
  metis_tac [sec_labels_ok_FST_code_labels_Section_num, labels_ok_imp]
QED

Theorem lab_labels_ok_oracle:
  compile asm_conf c prog = SOME (b,bm:num list,c') /\
  cake_orac (:'a) asm_conf c' syntax (SND ∘ SND ∘ SND ∘ SND ∘ SND ∘ SND ∘ config_tuple2)
    (λps. ps.lab_prog) i = (cfg,code) ==>
  stack_to_labProof$labels_ok code
Proof
  simp [cake_orac_def, compile_inc_progs_defs]
  \\ rpt (pairarg_tac \\ fs [])
  \\ rw [] \\ rveq \\ fs []
  \\ simp[stack_to_labTheory.compile_no_stubs_def, good_code_def]
  \\ irule prog_to_section_labels_ok
  \\ drule_then (qspecl_then [`syntax`,`i`] mp_tac) cake_orac_stack_ALL_DISTINCT
  \\ simp[MAP_MAP_o, o_DEF]
  \\ simp [cake_orac_def, compile_inc_progs_defs, Q.ISPEC `FST` ETA_THM]
  \\ rw []
  \\ simp[stack_namesTheory.compile_def, MAP_MAP_o, EVERY_MAP]
  \\ simp[LAMBDA_PROD]
  \\ simp[stack_allocTheory.prog_comp_def]
  \\ simp[stack_removeTheory.prog_comp_def]
  \\ simp[stack_namesTheory.prog_comp_def]
  \\ simp[Once EVERY_MEM, FORALL_PROD]
  \\ qx_genl_tac[`l1`,`l2`,`md`] \\ strip_tac
  \\ simp[GSYM stack_namesProofTheory.stack_names_lab_pres]
  \\ simp[GSYM stack_removeProofTheory.stack_remove_lab_pres]
  \\ qspecl_then[`l1`,`next_lab l2 2`,`l2`]mp_tac stack_allocProofTheory.stack_alloc_lab_pres
  \\ simp[UNCURRY]
  \\ reverse impl_tac >- rw []
  \\ drule compile_word_to_stack_lab_pres
  \\ CONV_TAC(PATH_CONV"lrr"(SIMP_CONV(srw_ss())[Once EVERY_MEM]))
  \\ simp[FORALL_PROD]
  \\ disch_then irule \\ simp[]
  \\ fs [pure_co_def, PAIR_MAP_EQ_EQ]
  \\ rveq \\ fs []
  \\ qmatch_goalsub_abbrev_tac`EVERY _ fcs_pp`
  \\ drule_then assume_tac (GEN_ALL MAP_full_compile_single_to_compile)
  \\ rfs []
  \\ drule compile_to_word_conventions2
  \\ impl_tac
  >- (irule_at Any EVERY_MONOTONIC>>
      qexists ‘λx. wordConvs$no_share_inst (FST $ SND $ SND x)’>>
      simp[FORALL_PROD]>>
      fs[EVERY_MAP,LAMBDA_PROD]>>
      simp[data_to_wordTheory.compile_part_def]>>
      simp[EVERY_MEM]>>rw[]>>
      pairarg_tac>>fs[]>>
      irule comp_no_share_inst>>metis_tac[PAIR])
  \\ rw [] \\ TRY (asm_exists_tac \\ fs [])
  \\ qhdtm_x_assum`EVERY`mp_tac
  \\ simp[Once EVERY_MEM] \\ strip_tac
  \\ simp[Once EVERY_MEM]
  \\ ntac 2 strip_tac
  \\ first_x_assum drule
  \\ pairarg_tac \\ fs[]
  \\ strip_tac
  \\ qhdtm_x_assum`LIST_REL`mp_tac
  \\ simp[EVERY2_MAP,wordConvsTheory.labels_rel_def]
  \\ simp[LIST_REL_EL_EQN]
  \\ strip_tac
  \\ qpat_x_assum`MEM _ fcs_pp`mp_tac
  \\ simp[MEM_EL]
  \\ disch_then(qx_choose_then`j`strip_assume_tac)
  \\ first_x_assum(qspec_then`j`mp_tac)
  \\ simp[] \\ strip_tac
  \\ qpat_x_assum`_ = EL j pp`(assume_tac o SYM) \\ fs[]
  \\ fs[Abbr`fcs_pp`] \\ rfs[EL_MAP]
  \\ qmatch_asmsub_abbrev_tac`compile_part c4_data_conf pp4`
  \\ PairCases_on`pp4`
  \\ pop_assum(assume_tac o SYM o SIMP_RULE std_ss [markerTheory.Abbrev_def])
  \\ fs[data_to_wordTheory.compile_part_def]
  \\ qspecl_then[`c4_data_conf`,`pp40`,`2`,`[]`,`pp42`]mp_tac data_to_word_syntaxProofTheory.data_to_word_lab_pres_lem
  \\ simp[]
  \\ pairarg_tac \\ fs[]
  \\ simp[EVERY_MEM]
  \\ rw[]
  \\ imp_res_tac SUBSET_IMP
  \\ pairarg_tac \\ fs[]
  \\ qpat_x_assum`MAP FST pp = _`mp_tac
  \\ simp[LIST_EQ_REWRITE, EL_MAP]
  \\ disch_then(qspec_then`j`mp_tac)
  \\ simp[data_to_wordTheory.compile_part_def]
  \\ first_x_assum drule
  \\ rw []
QED

Theorem compile_lab_domain_labels:
  compile_lab asm_conf c prog = SOME (b, c') ==>
  domain c'.labels = IMAGE FST (get_code_labels prog) ∪ domain c.labels
Proof
  simp [lab_to_targetTheory.compile_lab_def, lab_to_targetTheory.assemble_def, UNCURRY]
  \\ EVERY_CASE_TAC
  \\ rw []
  \\ drule remove_labels_domain_labs
  \\ rw []
QED

Theorem accum_lab_conf_labels:
  compile asm_conf c prog = SOME (b,bm:num list,c') ==>
  domain (cake_configs (:'a) asm_conf c' syntax i).lab_conf.labels ⊆
  domain c'.lab_conf.labels ∪ BIGUNION (set (MAP (set ∘ MAP Section_num ∘
    SND ∘ cake_orac (:'a) asm_conf c' syntax (SND ∘ SND ∘ SND ∘ SND ∘ SND ∘ SND ∘ config_tuple2)
    (λps. ps.lab_prog)) (COUNT_LIST i)))
Proof
  disch_tac \\ Induct_on `i`
  \\ simp [cake_configs_def, state_orac_states_def, COUNT_LIST_SNOC]
  \\ simp [MAP_SNOC, LIST_TO_SET_SNOC, GSYM cake_configs_def]
  \\ simp [compile_inc_progs_defs]
  \\ rpt (pairarg_tac \\ fs [])
  \\ every_case_tac
  >- (
    simp []
    \\ drule_then irule SUBSET_TRANS
    \\ simp [SUBSET_DEF]
  )
  \\ simp []
  \\ drule_then (fn t => fs [t]) cake_orac_config_eqs
  \\ fs[lab_to_targetTheory.compile_def]
  \\ drule_then (qspecl_then [`syntax`,`i`] mp_tac)
       (Q.GENL [`cfg`, `code`] lab_labels_ok_oracle)
  \\ simp [PAIR_FST_SND_EQ]
  \\ disch_tac
  \\ drule_then assume_tac $ GEN_ALL compile_lab_domain_labels
  \\ simp [] \\ gvs[]
  \\ rw []
  \\ TRY (drule_then irule SUBSET_TRANS \\ simp [SUBSET_DEF])
  \\ drule stack_labels_ok_FST_code_labels_Section_num
  \\ simp [cake_orac_def, config_tuple2_def, compile_inc_progs_defs]
  \\ drule_then (fn t => simp [t]) cake_orac_config_eqs
  \\ TRY (drule_then irule SUBSET_TRANS \\ simp [SUBSET_DEF])
  \\ rpt disch_tac \\ fs[]
  \\ TRY (drule_then irule SUBSET_TRANS \\ simp [SUBSET_DEF])
  \\ simp [SUBSET_DEF]
QED

Theorem MAP_Section_num_stack_to_lab_SUBSET:
  set (MAP FST prog) ⊆ labs /\ count (SUC gc_stub_location) ⊆ labs ==>
  set (MAP Section_num (compile aw scc dc max_heap sp offset prog)) ⊆ labs
Proof
  simp [stack_to_labTheory.compile_def, MAP_prog_to_section_Section_num]
  \\ simp [stack_removeTheory.compile_def,
       stack_rawcallTheory.compile_def,
       stack_allocTheory.compile_def, MAP_MAP_o, o_DEF, Q.ISPEC `FST` ETA_THM]
  \\ fs [UNCURRY,Q.ISPEC `FST` ETA_THM]
  \\ EVAL_TAC \\ simp []
QED

Theorem to_data_labels_ok:
  compile asm_conf c prog = SOME (b,bm:num list,c') /\ backend_config_ok asm_conf c
  ==>
  let (_, p) = to_data c prog in
  EVERY (λn. data_num_stubs <= n) (MAP FST p) /\ ALL_DISTINCT (MAP FST p)
Proof
  rw [to_data_def, to_bvi_def, to_bvl_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ rveq \\ fs []
  \\ drule_then irule bvl_to_bviProofTheory.compile_distinct_names
  \\ drule_then (fn t => simp [t]) compile_all_distinct_locs
  \\ fs [to_clos_def, to_flat_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ rveq \\ fs []
  \\ fs [backend_config_ok_def]
  \\ qexists_tac `0` \\ simp []
QED

(* Structural checks do not need to evaluate symbolic integer payloads. *)
val EVAL = computeLib.RESTR_EVAL_CONV
  [``int_bitwise$int_or``, ``int_bitwise$int_and``, ``int_bitwise$int_xor``];
val EVAL_TAC = CONV_TAC EVAL;

Theorem data_to_word_stubs_above_store_consts_stub:
  EVERY (λn. n > store_consts_stub_location) (MAP FST (data_to_word$stubs dc))
Proof
  EVAL_TAC
QED

(* Match the result type as well as the arguments: asm_config no longer
   determines the word type of data_to_word$compile. *)
fun specl_compile_args_of_then th ttac (g as (_,w)) =
  let
    val is_compile = same_const ``data_to_word$compile`` o fst o strip_comb
    val t = find_term is_compile w
    val (f,vs) = strip_comb t
    val (tf,_) = strip_comb (find_term is_compile (concl th))
    val th = INST_TYPE (match_type (type_of tf) (type_of f)) th
  in
    ttac (SPECL vs th) g
  end;

Theorem to_word_labels_ok:
  compile asm_conf c prog = SOME (b,bm:num list,c') /\ backend_config_ok asm_conf c
  ==>
  let (_, p : (num # num # wordLang$prog # metadata) list) = to_word asm_conf c prog in
  ALL_DISTINCT (MAP FST p) /\
  EVERY (λn. n > store_consts_stub_location) (MAP FST p) /\
  EVERY (λ(n,m,p,md).
    let labs = wordConvs$extract_labels p in
    EVERY (λ(l1,l2). l1 = n ∧ l2 ≠ 0 ∧ l2 ≠ 1) labs ∧ ALL_DISTINCT labs) p
Proof
  rw [to_word_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ rveq \\ fs []
  \\ qpat_x_assum `compile _.data_conf _ _ _ = _` mp_tac
  \\ (data_to_word_compile_lab_pres
     |> Q.GENL[`data_conf`,`word_conf`,`asm_conf`,`prog`]
     |> C specl_compile_args_of_then mp_tac)
  \\ rpt disch_tac \\ fs []
  \\ drule to_data_labels_ok
  \\ simp [data_to_wordTheory.stubs_md_def,MAP_MAP_o,o_DEF,UNCURRY,
           ETA_AX,data_to_word_stubs_above_store_consts_stub]
  \\ simp [ALL_DISTINCT_APPEND, EVERY_MEM, ALL_DISTINCT_MAP_FST_stubs]
  \\ ‘store_consts_stub_location < data_num_stubs’ by EVAL_TAC
  \\ rpt strip_tac \\ imp_res_tac MAP_FST_stubs_bound
  \\ fs [arithmeticTheory.GREATER_DEF] \\ res_tac \\ decide_tac
QED

Theorem to_bvi_perf_calls:
  ∀c c' prog p.
    (to_bvi c prog = (c',p))
    ⇒ c.stack_conf.perf_calls = c'.stack_conf.perf_calls
Proof
  rw [to_bvi_def, to_bvl_def, to_clos_def, to_flat_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ rveq \\ fs []
QED

Theorem to_data_perf_calls:
  ∀c c' prog p.
    (to_data c prog = (c',p))
    ⇒ c.stack_conf.perf_calls = c'.stack_conf.perf_calls
Proof
  rw [to_data_def]
  \\ pairarg_tac \\ fs []
  \\ rveq
  \\ drule to_bvi_perf_calls \\ fs []
QED

Theorem to_word_perf_calls:
  ∀c c' prog p.
    (to_word asm_conf c prog = (c',p))
    ⇒ c.stack_conf.perf_calls = c'.stack_conf.perf_calls
Proof
  rw [to_word_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ rveq \\ fs []
  \\ drule to_data_perf_calls \\ fs []
QED

Theorem to_lab_labels_ok:
  compile asm_conf c prog = SOME (b,bm:num list,c') /\ backend_config_ok asm_conf c
  ==>
  stack_to_labProof$labels_ok (SND (SND (to_lab asm_conf c prog : num list # config # labLang$prog)))
Proof
  simp [to_lab_def, to_stack_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ rw []
  \\ irule stack_to_lab_compile_lab_pres
  \\ drule to_word_labels_ok
  \\ simp []
  \\ rename [`to_word asm_conf c prog = (word_c, word_p)`]
  \\ qspecl_then [`word_p`, `asm_conf`] mp_tac
    (GEN_ALL word_to_stack_compile_lab_pres)
  \\ simp []
  \\ rpt disch_tac
  \\ fs []
  \\ imp_res_tac to_word_perf_calls
  \\ fs [backend_config_ok_def]
  \\ gvs []
  \\ EVAL_TAC
  \\ fs [EVERY_MEM, GSYM IMP_DISJ_THM]
  \\ rw [] \\ res_tac \\ fs [EVAL ``store_consts_stub_location``]
  \\ rpt strip_tac \\ res_tac \\ fs []
QED

Theorem oracle_monotonic_slice:
  !g. (!z. oracle_monotonic (\x. f x ∩ PREIMAGE g {z}) (≠)
    (init_s ∩ PREIMAGE g {z}) orac)
  ==>
  oracle_monotonic f (≠) init_s orac
Proof
  rw []
  \\ simp [oracle_monotonic_def]
  \\ CCONTR_TAC \\ fs []
  >- (
    first_x_assum (qspec_then `g y` assume_tac)
    \\ drule oracle_monotonic_step
    \\ simp [pred_setTheory.IN_PREIMAGE]
    \\ metis_tac []
  )
  \\ first_x_assum (qspec_then `g y` assume_tac)
  \\ drule oracle_monotonic_init
  \\ simp [pred_setTheory.IN_PREIMAGE]
  \\ metis_tac []
QED

Theorem oracle_monotonic_rel_mono:
  !R R'. (!x y. R x y ==> R' x y) /\ oracle_monotonic f R init_s orac ==>
  oracle_monotonic f R' init_s orac
Proof
  simp [oracle_monotonic_def] \\ metis_tac []
QED

Theorem oracle_monotonic_state_with_inv:
  !P n_f. P (FST (FST (orac 0))) /\
  (!x. x ∈ St ==> x < n_f (FST (FST (orac 0)))) /\
  (! i st prog st' prog' st_ex. f_inc st prog = (st', prog') /\ P st /\
        orac i = ((st, st_ex), prog) ==>
    P st' /\ n_f st <= n_f st' /\
    (!cfg x. x ∈ f (cfg, prog') ==> n_f st <= x /\ x < n_f st')) /\
  is_state_oracle f_inc orac ==>
  oracle_monotonic f (<) (St : num set) (state_co f_inc orac)
Proof
  rw []
  \\ `!i. P (FST (FST (orac i))) /\
        (!j. j <= i ==> n_f (FST (FST (orac j))) <= n_f (FST (FST (orac i))))`
  by (
    Induct \\ fs [is_state_oracle_def]
    \\ fs [PAIR_FST_SND_EQ, LE]
    \\ rw [] \\ fs []
    \\ metis_tac [LESS_EQ_TRANS]
  )
  \\ fs [oracle_monotonic_def, is_state_oracle_def, state_co_def, UNCURRY]
  \\ fs [PAIR_FST_SND_EQ]
  \\ rw []
  \\ metis_tac [state_orac_states_def, LESS_LESS_EQ_TRANS,
        arithmeticTheory.LESS_OR, LESS_EQ_TRANS,
        arithmeticTheory.ZERO_LESS_EQ]
QED

Theorem oracle_monotonic_bounded_state:
  !n_f.
  (!x. x ∈ St ==> x < n_f (orac 0)) /\
  (!i. n_f (orac i) <= n_f (orac (SUC i)) /\
        (!x. x ∈ f (orac i) ==> n_f (orac i) <= x /\ x < n_f (orac (SUC i))))
  ==>
  oracle_monotonic f (<) (St : num set) orac
Proof
  rw []
  \\ `!i. (!j. j <= i ==> n_f (orac j) <= n_f (orac i))`
  by (
    Induct \\ fs []
    \\ simp [LE]
    \\ rw [] \\ simp []
    \\ metis_tac [LESS_EQ_TRANS]
  )
  \\ simp [oracle_monotonic_def]
  \\ metis_tac [LESS_LESS_EQ_TRANS,
        arithmeticTheory.LESS_OR, LESS_EQ_TRANS,
        arithmeticTheory.ZERO_LESS_EQ]
QED

Theorem compile_prog_avoids_nss_2:
   compile_prog start f prog = (loc,code,new_state) /\
   MEM k (MAP FST code) /\ k MOD bvl_to_bvi_namespaces = 2 ==>
   k < bvl_num_stubs
Proof
  fs [bvl_to_bviTheory.compile_prog_def] \\ pairarg_tac \\ fs []
  \\ drule_then assume_tac bvl_to_bviProofTheory.compile_list_code_labels_domain
  \\ rw [] \\ fs []
  \\ rfs [EVAL ``0 < bvl_to_bvi_namespaces``]
  \\ TRY (qpat_x_assum `MEM _ _` mp_tac)
  \\ qpat_x_assum `_ = 2` mp_tac
  \\ EVAL_TAC \\ rw []
QED

Theorem tailrec_compile_prog_MEM_not_nss_2:
  ∀ys xs n1 n e do_it.
  bvi_tailrec_compile_prog do_it n xs = (n1,ys) ∧ MEM e (MAP FST ys) ∧
  n MOD bvl_to_bvi_namespaces = 2 /\ e MOD bvl_to_bvi_namespaces ≠ 2 ⇒
  MEM e (MAP FST xs)
Proof
  rw []
  \\ drule_then drule (GEN_ALL bvi_tailrecProofTheory.compile_prog_MEM)
  \\ rw []
  \\ fs [EVAL ``0 < bvl_to_bvi_namespaces``]
QED

Theorem tmc_compile_prog_MEM_not_nss_3:
  ∀ys xs n1 n e do_it.
  bvi_tmc_compile_prog do_it n xs = (n1,ys) ∧ MEM e (MAP FST ys) ∧
  n MOD bvl_to_bvi_namespaces = 3 /\ e MOD bvl_to_bvi_namespaces ≠ 3 ⇒
  MEM e (MAP FST xs)
Proof
  rw []
  \\ drule_then drule (GEN_ALL bvi_tmcProofTheory.compile_prog_MEM)
  \\ rw []
  \\ fs [EVAL ``0 < bvl_to_bvi_namespaces``]
QED

Theorem is_state_oracle_tailrec_cake_orac:
  compile asm_conf c prog = SOME (b,bm:num list,c') ==>
  is_state_oracle (bvi_tailrec_compile_prog c.bvl_conf.do_tailrec)
    (state_co bvl_to_bvi_compile_inc (state_co
      (bvl_inline_compile_inc c.bvl_conf.inline_size_limit
        c.bvl_conf.split_main_at_seq c.bvl_conf.exp_cut)
      (cake_orac (:'a) asm_conf c' syntax config_tuple2 (λps. ps.bvl_prog))))
Proof
  rw []
  \\ REWRITE_TAC [state_co_eq_comp, o_ASSOC]
  \\ irule is_state_oracle_cake_orac_comp
  \\ rw []
  \\ simp [compile_inc_progs_defs, state_co_fun_def,
           bvl_to_bviTheory.bvl_to_bvi_compile_inc_all_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ rveq \\ fs []
  \\ fs [config_tuple2_def]
  \\ rveq \\ fs []
  \\ drule_then (fn t => fs (CONJUNCTS t)) cake_orac_config_eqs
  \\ rveq \\ fs []
  \\ rveq \\ fs []
QED

Theorem is_state_oracle_tmc_cake_orac:
  compile asm_conf c prog = SOME (b,bm:num list,c') ==>
  is_state_oracle (bvi_tmc_compile_prog c.bvl_conf.do_tmc)
    (state_co (bvi_tailrec_compile_prog c.bvl_conf.do_tailrec)
      (state_co bvl_to_bvi_compile_inc (state_co
      (bvl_inline_compile_inc c.bvl_conf.inline_size_limit
        c.bvl_conf.split_main_at_seq c.bvl_conf.exp_cut)
      (cake_orac (:'a) asm_conf c' syntax config_tuple2 (λps. ps.bvl_prog)))))
Proof
  rw []
  \\ REWRITE_TAC [state_co_eq_comp, o_ASSOC]
  \\ irule is_state_oracle_cake_orac_comp
  \\ rw []
  \\ simp [compile_inc_progs_defs, state_co_fun_def,
           bvl_to_bviTheory.bvl_to_bvi_compile_inc_all_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ rveq \\ fs []
  \\ fs [config_tuple2_def]
  \\ rveq \\ fs []
  \\ drule_then (fn t => fs (CONJUNCTS t)) cake_orac_config_eqs
  \\ rveq \\ fs []
  \\ rveq \\ fs []
  \\ rfs [] \\ fs []
QED

Theorem inline_compile_inc_names:
   bvl_inline$compile_inc l b i spt prog = (inlines,prog3) ==>
   MAP FST prog3 = MAP FST prog
Proof
  fs [bvl_inlineTheory.compile_prog_def,bvl_inlineTheory.compile_inc_def]
  \\ pairarg_tac \\ fs []
  \\ fs [bvl_inlineTheory.tick_compile_prog_def]
  \\ imp_res_tac bvl_inlineProofTheory.tick_inline_all_names \\ rw []
  \\ rw[] \\ fs[]
QED

Theorem bvi_inline_state_co_MAP_FST[simp]:
  MAP FST (SND (state_co bvi_inline_compile_inc co n)) =
  MAP FST (SND (co n))
Proof
  simp [state_co_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ imp_res_tac bvi_inlineProofTheory.compile_inc_MAP_FST
  \\ fs []
QED

Theorem oracle_monotonic_bvi_inline[simp]:
  oracle_monotonic (set o MAP FST o SND) R init
    (state_co bvi_inline_compile_inc co) =
  oracle_monotonic (set o MAP FST o SND) R init co
Proof
  simp [oracle_monotonic_def]
QED

(* bvi_inline is name preserving, so the namespace-sliced projection used
   by monotonic_labels_bvl_to_bvi cannot see it either. *)
Theorem oracle_monotonic_bvi_inline_inter[simp]:
  oracle_monotonic (λx. set (MAP FST (SND x)) ∩ s) R init
    (state_co bvi_inline_compile_inc co) =
  oracle_monotonic (λx. set (MAP FST (SND x)) ∩ s) R init co
Proof
  simp [oracle_monotonic_def]
QED

Theorem oracle_monotonic_subset_inject:
  !g. (!x y. R (g x) (g y) ==> R' x y) ∧
  IMAGE g init_set' ⊆ init_set ∧ (∀n. IMAGE g (f' (co' n)) ⊆ f (co n)) ==>
  oracle_monotonic f R init_set co ==>
  oracle_monotonic f' R' init_set' co'
Proof
  fs [oracle_monotonic_def, SUBSET_DEF]
  \\ metis_tac []
QED

Theorem oracle_monotonic_handle_init_component:
  !D. (!i x y. x ∈ D /\ y ∈ f (co i) ==> R x y) /\
  oracle_monotonic f R (init_set DIFF D) co ==>
  oracle_monotonic f R init_set co
Proof
  fs [oracle_monotonic_def]
  \\ metis_tac []
QED

Theorem oracle_monotonic_cake_orac_to_I:
  oracle_monotonic (\ (cfg, p). f (cfg_f cfg, p_f p)) R init_st
    (cake_orac (:'a) asm_conf c' syntax I I) ==>
  oracle_monotonic f R init_st (cake_orac (:'a) asm_conf c' syntax cfg_f p_f)
Proof
  match_mp_tac oracle_monotonic_subset
  \\ simp [cake_orac_def, UNCURRY]
QED

Theorem cake_orac_monotonic_bounded_state:
  !n_f.
  (!x. x ∈ St ==> x < n_f c') /\
  (!i c2 ps. let c1 = cake_configs (:'a) asm_conf c' syntax i in
    compile_inc_progs T asm_conf c1 (syntax i) = (c2, ps) ==>
    n_f c1 <= n_f c2 /\
    (!x. x ∈ f (cfg_f c1, p_f ps) ==> n_f c1 <= x /\ x < n_f c2))
  ==>
  oracle_monotonic f (<) (St : num set) (cake_orac (:'a) asm_conf c' syntax cfg_f p_f)
Proof
  rw []
  \\ irule oracle_monotonic_cake_orac_to_I
  \\ Q.ISPEC_THEN `n_f o FST` irule oracle_monotonic_bounded_state
  \\ qexists_tac `n_f`
  \\ simp [cake_orac_def, cake_configs_def, state_orac_states_def]
  \\ simp [GSYM cake_configs_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ gen_tac
  \\ rpt (pairarg_tac \\ fs [])
  \\ metis_tac []
QED

Theorem monotonic_DISJOINT_labels_lab:
  compile asm_conf c prog = SOME (b,bm:num list,c') /\
  oracle_monotonic (set ∘ MAP Section_num ∘ SND) (≠)
    (domain c'.lab_conf.labels)
    (cake_orac (:'a) asm_conf c' syntax (SND ∘ SND ∘ SND ∘ SND ∘ SND ∘ SND ∘ config_tuple2)
                (λps. ps.lab_prog))
  ==>
  DISJOINT (domain (cake_configs (:'a) asm_conf c' syntax i).lab_conf.labels)
    (set (MAP Section_num (SND (cake_orac (:'a) asm_conf c' syntax
      (SND ∘ SND ∘ SND ∘ SND ∘ SND ∘ SND ∘ config_tuple2) (λps. ps.lab_prog) i))))
Proof
  rw []
  \\ drule_then (qspecl_then [`syntax`,`i`] mp_tac) accum_lab_conf_labels
  \\ disch_tac
  \\ REWRITE_TAC [Once DISJOINT_SYM]
  \\ drule_then irule (REWRITE_RULE [Once CONJ_COMM] DISJOINT_SUBSET)
  \\ CCONTR_TAC
  \\ fs [IN_DISJOINT]
  >- (
    drule oracle_monotonic_init
    \\ disch_then drule
    \\ simp [PULL_EXISTS]
    \\ asm_exists_tac
    \\ simp []
  )
  \\ fs [MEM_MAP, MEM_COUNT_LIST]
  \\ drule oracle_monotonic_step
  \\ disch_then drule
  \\ rfs []
  \\ rveq \\ fs [MEM_MAP, PULL_EXISTS]
  \\ metis_tac []
QED

Theorem monotonic_labels_stack_to_lab:
  compile asm_conf c prog = SOME (b,bm:num list,c') /\ backend_config_ok asm_conf c
  ==>
  oracle_monotonic (set o MAP FST o FST o SND) (≠)
    (set (MAP FST (SND (SND (to_stack asm_conf c prog : num list # config # (num # stackLang$prog # metadata) list)))) ∪ count (SUC gc_stub_location))
    (cake_orac (:'a) asm_conf c' syntax (SND ∘ SND ∘ SND ∘ SND ∘ SND ∘ SND ∘ config_tuple2)
        (λps. (ps.stack_prog,(MAP n2w ps.cur_bm:'a word list))))
 ==>
  oracle_monotonic (set ∘ MAP Section_num ∘ SND) (≠)
    (domain c'.lab_conf.labels)
    (cake_orac (:'a) asm_conf c' syntax (SND ∘ SND ∘ SND ∘ SND ∘ SND ∘ SND ∘ config_tuple2)
        (λps. ps.lab_prog))
Proof
  disch_tac
  \\ match_mp_tac oracle_monotonic_subset
  \\ conj_tac >- (
    fs []
    \\ drule_then drule to_lab_labels_ok
    \\ fs [backendTheory.compile_def, compile_tap_def]
    \\ rpt (pairarg_tac \\ fs [])
    \\ drule_then strip_assume_tac attach_bitmaps_SOME
    \\ simp [to_stack_def, to_word_def, to_data_def, to_bvi_def, to_bvl_def,
        to_clos_def, to_flat_def, to_lab_def]
    \\ fs[lab_to_targetTheory.compile_def]
    \\ rpt (pairarg_tac \\ fs [])
    \\ drule compile_lab_domain_labels
    \\ `domain c.lab_conf.labels = {}` by fs [backend_config_ok_def]
    \\ fs []
    \\ rw []
    \\ simp [stack_labels_ok_FST_code_labels_Section_num]
    \\ irule MAP_Section_num_stack_to_lab_SUBSET
    \\ simp []
  )
  \\ simp [cake_orac_def, compile_inc_progs_defs, Q.ISPEC `FST` ETA_THM]
  \\ rw []
  \\ rpt (pairarg_tac \\ fs [])
  \\ rveq \\ fs []
  \\ simp [stack_to_labTheory.compile_no_stubs_def, MAP_prog_to_section_Section_num,
    MAP_MAP_o, o_DEF, Q.ISPEC `FST` ETA_THM]
QED

Theorem monotonic_labels_bvi_down_to_stack:
  compile asm_conf c prog = SOME (b,bm:num list,c') /\ backend_config_ok asm_conf c
  ==>
  oracle_monotonic (set o MAP FST o SND) (≠)
    (set (MAP FST (SND (to_bvi c prog))) ∪ count (SUC data_num_stubs))
    (cake_orac (:'a) asm_conf c' syntax (SND o SND o SND o SND o SND o config_tuple2) (\ps. ps.bvi_prog))
  ==>
  oracle_monotonic (set o MAP FST o FST o SND) (≠)
    (set (MAP FST (SND (SND (to_stack asm_conf c prog : num list # config # (num # stackLang$prog # metadata) list)))) ∪ count (SUC gc_stub_location))
    (cake_orac (:'a) asm_conf c' syntax (SND ∘ SND ∘ SND ∘ SND ∘ SND ∘ SND ∘ config_tuple2)
        (λps. (ps.stack_prog,(MAP n2w ps.cur_bm:'a word list))))
Proof
  disch_tac
  \\ match_mp_tac oracle_monotonic_subset
  \\ fs []
  \\ conj_tac >- (
    drule to_word_labels_ok
    \\ simp [to_stack_def, to_word_def, to_data_def]
    \\ disch_tac
    \\ rpt (pairarg_tac \\ fs [])
    \\ rveq \\ fs []
    \\ rename [`compile asm_conf _ word_p = _`]
    \\ qspecl_then [`word_p`, `asm_conf`] mp_tac
        (GEN_ALL word_to_stack_compile_lab_pres)
    \\ simp [EVAL ``raise_stub_location < SUC data_num_stubs``]
    \\ simp [EVAL ``store_consts_stub_location < SUC data_num_stubs``]
    \\ disch_tac
    \\ qpat_x_assum `compile _.data_conf _ _ _ = _` mp_tac
    \\ (data_to_word_compile_lab_pres
       |> Q.GENL[`data_conf`,`word_conf`,`asm_conf`,`prog`]
       |> C specl_compile_args_of_then mp_tac)
    \\ simp []
    \\ rpt disch_tac
    \\ fs []
    \\ simp [SUBSET_DEF]
    \\ imp_res_tac to_bvi_perf_calls
    \\ fs [backend_config_ok_def]
    \\ gvs []
    \\ rpt (pop_assum kall_tac)
    \\ simp [data_to_wordTheory.stubs_md_def,MAP_MAP_o,o_DEF,UNCURRY,ETA_AX]
    \\ metis_tac [MAP_FST_stubs_bound, prim_recTheory.LESS_THM,
        EVAL ``gc_stub_location < data_num_stubs``, LESS_TRANS,
        EVAL ``raise_stub_location < data_num_stubs``,
        EVAL ``store_consts_stub_location < data_num_stubs``]
  )
  \\ rw [cake_orac_def, compile_inc_progs_defs]
  \\ rpt (pairarg_tac \\ fs [])
  \\ rveq \\ fs []
  \\ drule_then assume_tac MAP_FST_compile_word_to_stack
  \\ fs [REWRITE_RULE [o_DEF] MAP_MAP_o,
        word_to_wordTheory.full_compile_single_def, UNCURRY,
        Q.ISPEC `FST` ETA_THM]
QED

Theorem monotonic_labels_bvl_to_bvi:
  compile asm_conf c prog = SOME (b,bm:num list,c') /\ backend_config_ok asm_conf c
  ==>
  oracle_monotonic (set o MAP FST o SND) (≠)
    (set (MAP FST (SND (to_bvl c prog))))
    (cake_orac (:'a) asm_conf c' syntax config_tuple2 (\ps. ps.bvl_prog))
  ==>
  oracle_monotonic (set o MAP FST o SND) (≠)
    (set (MAP FST (SND (to_bvi c prog))) ∪ count (SUC data_num_stubs))
    (cake_orac (:'a) asm_conf c' syntax (SND o SND o SND o SND o SND o config_tuple2) (\ps. ps.bvi_prog))
Proof
  rw []
  \\ irule (Q.ISPEC `\i. i MOD bvl_to_bvi_namespaces` oracle_monotonic_slice)
  \\ rw []
  \\ reverse (Cases_on `z < bvl_to_bvi_namespaces`)
  >- (
    simp [oracle_monotonic_def, IN_PREIMAGE]
    \\ metis_tac [MOD_LESS, EVAL ``0 < bvl_to_bvi_namespaces``]
  )
  \\ Cases_on `z = 0`
  >- (
    (* labels in modulus group 0 are passed through from bvl *)
    irule (Q.ISPEC `count bvl_num_stubs`
        oracle_monotonic_handle_init_component)
    \\ conj_tac >- (
      simp [IN_PREIMAGE]
      \\ rw [cake_orac_def, compile_inc_progs_defs, bvl_to_bviTheory.bvl_to_bvi_compile_inc_all_def]
      \\ rpt (pairarg_tac \\ fs [])
      \\ rveq \\ fs []
      \\ imp_res_tac bvi_inlineProofTheory.compile_inc_MAP_FST
      \\ fs []
      \\ CCONTR_TAC \\ fs []
      \\ drule_then drule tmc_compile_prog_MEM_not_nss_3
      \\ drule_then drule configs_nn3_MOD_namespaces_ok
      \\ rw [configs_nn3_MOD_namespaces]
      \\ CCONTR_TAC \\ fs []
      \\ drule_then drule tailrec_compile_prog_MEM_not_nss_2
      \\ drule_then drule configs_nn2_MOD_namespaces_ok
      \\ rw [configs_nn2_MOD_namespaces]
      \\ CCONTR_TAC \\ fs []
      \\ drule_then drule
            (GEN_ALL bvl_to_bviProofTheory.compile_inc_next_range)
      \\ qpat_x_assum `_ < bvl_num_stubs` mp_tac
      \\ EVAL_TAC \\ simp []
    )
    \\ first_x_assum (fn t => mp_tac t
      \\ match_mp_tac (Q.ISPEC
          `\n. (n - bvl_num_stubs) DIV bvl_to_bvi_namespaces`
          oracle_monotonic_subset_inject))
    \\ simp []
    \\ conj_tac >- (
      simp [to_bvi_def, bvl_to_bviTheory.compile_def,
            bvi_inlineTheory.compile_prog_def]
      \\ rpt (pairarg_tac \\ fs [])
      \\ rveq \\ fs []
      \\ imp_res_tac bvi_inlineProofTheory.compile_inc_MAP_FST
      \\ fs []
      \\ simp [SUBSET_DEF, PULL_EXISTS, IN_PREIMAGE]
      \\ gen_tac
      \\ Cases_on `n < SUC data_num_stubs`
      >- ( pop_assum mp_tac \\ EVAL_TAC \\ simp [] )
      \\ rw []
      \\ drule_then drule tmc_compile_prog_MEM_not_nss_3
      \\ simp [EVAL ``(bvl_num_stubs + 3) MOD bvl_to_bvi_namespaces``]
      \\ disch_tac
      \\ drule_then drule tailrec_compile_prog_MEM_not_nss_2
      \\ simp [EVAL ``(bvl_num_stubs + 2) MOD bvl_to_bvi_namespaces``]
      \\ disch_tac
      \\ drule_then (qspecl_then [`ARB`,`ARB`] mp_tac)
           bvl_to_bviProofTheory.compile_prog_code_labels_domain
      \\ imp_res_tac bvl_inlineProofTheory.compile_prog_names
      \\ disch_tac \\ fs []
      >- fs [EVAL ``0 < bvl_to_bvi_namespaces``, arithmeticTheory.MULT_DIV]
      >- (gvs [] \\ qpat_x_assum `_ MOD _ = 0` mp_tac \\ EVAL_TAC \\ simp [])
      \\ qpat_x_assum `~(_ < bvl_num_stubs)` mp_tac
      \\ qpat_x_assum `MEM _ (MAP FST (stubs _ _))` mp_tac
      \\ EVAL_TAC \\ rw [] \\ simp []
    )
    \\ rw [cake_orac_def, compile_inc_progs_defs, bvl_to_bviTheory.bvl_to_bvi_compile_inc_all_def]
    \\ rpt (pairarg_tac \\ fs [])
    \\ rveq \\ fs []
    \\ imp_res_tac bvi_inlineProofTheory.compile_inc_MAP_FST
    \\ fs []
    \\ simp [SUBSET_DEF, PULL_EXISTS, IN_PREIMAGE]
    \\ drule_then drule configs_nn3_MOD_namespaces_ok
    \\ drule_then drule configs_nn2_MOD_namespaces_ok
    \\ rw []
    \\ drule_then drule tmc_compile_prog_MEM_not_nss_3
    \\ rw [configs_nn3_MOD_namespaces]
    \\ drule_then drule tailrec_compile_prog_MEM_not_nss_2
    \\ rw [configs_nn2_MOD_namespaces]
    \\ drule_then drule
          (GEN_ALL bvl_to_bviProofTheory.compile_inc_next_range)
    \\ imp_res_tac inline_compile_inc_names
    \\ simp []
  )
  \\ Cases_on `z = 1`
  >- (
    (* labels in modulus group 1 are allocated by bvl_to_bvi *)
    irule (Q.ISPEC `((<) : num -> num -> bool)` oracle_monotonic_rel_mono)
    \\ simp []
    \\ irule (Q.ISPEC `\cfg. bvl_num_stubs
                + (cfg.bvl_conf.next_name1 * bvl_to_bvi_namespaces)`
            cake_orac_monotonic_bounded_state)
    \\ simp [IN_PREIMAGE]
    \\ conj_tac
    >- (
      simp [compile_inc_progs_defs, bvl_to_bviTheory.bvl_to_bvi_compile_inc_all_def]
      \\ rpt gen_tac \\ disch_tac
      \\ rpt (pairarg_tac \\ fs [])
      \\ rveq \\ fs []
      \\ imp_res_tac bvi_inlineProofTheory.compile_inc_MAP_FST
      \\ fs []
      \\ imp_res_tac bvl_to_bviProofTheory.compile_inc_next
      \\ simp []
      \\ gen_tac \\ disch_tac \\ fs []
      \\ drule_then drule configs_nn3_MOD_namespaces_ok
      \\ drule_then drule tmc_compile_prog_MEM_not_nss_3
      \\ simp [configs_nn3_MOD_namespaces]
      \\ rpt disch_tac \\ fs []
      \\ drule_then drule configs_nn2_MOD_namespaces_ok
      \\ drule_then drule tailrec_compile_prog_MEM_not_nss_2
      \\ simp [configs_nn2_MOD_namespaces]
      \\ rpt disch_tac \\ fs []
      \\ drule_then drule
            (GEN_ALL bvl_to_bviProofTheory.compile_inc_next_range)
      \\ simp []
    )
    \\ rw []
    >- (
      fs [backendTheory.compile_def, compile_tap_def,
          to_bvi_def, to_bvl_def, to_clos_def, to_flat_def,
          bvl_to_bviTheory.compile_def, bvi_inlineTheory.compile_prog_def]
      \\ rpt (pairarg_tac \\ fs [])
      \\ drule_then assume_tac attach_bitmaps_SOME
      \\ ntac 6 (rveq \\ fs [])
      \\ gvs []
      (* bvi_inline runs last and preserves names *)
      \\ imp_res_tac bvi_inlineProofTheory.compile_inc_MAP_FST
      \\ fs []
      \\ drule_then drule tmc_compile_prog_MEM_not_nss_3
      \\ simp [EVAL ``(bvl_num_stubs + 3) MOD bvl_to_bvi_namespaces``]
      \\ rw []
      \\ drule_then drule tailrec_compile_prog_MEM_not_nss_2
      \\ simp [EVAL ``(bvl_num_stubs + 2) MOD bvl_to_bvi_namespaces``]
      \\ rw []
      \\ drule_then (qspecl_then [`ARB`,`ARB`] mp_tac)
           bvl_to_bviProofTheory.compile_prog_code_labels_domain
      \\ disch_tac \\ fs []
      \\ fs [EVAL ``0 < bvl_to_bvi_namespaces``,
             EVAL ``bvl_num_stubs MOD bvl_to_bvi_namespaces``]
      >- (EVAL_TAC \\ rw [] \\ simp [])
      \\ qpat_x_assum `MEM _ (MAP FST (stubs _ _))` mp_tac
      \\ EVAL_TAC \\ rw [] \\ simp []
    )
    \\ qpat_x_assum `_ < SUC _` mp_tac \\ EVAL_TAC \\ simp []
  )
  \\ Cases_on `z = 2`
  >- (
    (* labels in modulus group 2 are allocated by bvi_tailrec; they pass
       through the outer bvi_tmc layer untouched *)
    irule (Q.ISPEC `((<) : num -> num -> bool)` oracle_monotonic_rel_mono)
    \\ simp []
    \\ drule_then (mp_tac o GSYM) bvl_to_bvi_orac_eq
    \\ simp [full_co_def]
    \\ disch_then kall_tac
    \\ qmatch_goalsub_abbrev_tac `state_co (bvi_tmc_compile_prog _) inner`
    \\ sg `oracle_monotonic
          (\x. set (MAP FST (SND x)) INTER
               PREIMAGE (\i. i MOD bvl_to_bvi_namespaces) {2}) $<
          ((set (MAP FST (SND (to_bvi c prog))) UNION
            count (SUC data_num_stubs)) INTER
           PREIMAGE (\i. i MOD bvl_to_bvi_namespaces) {2}) inner`
    >- (
      qunabbrev_tac `inner`
      \\ irule (Q.ISPEC `\n. n MOD bvl_to_bvi_namespaces = 2`
              oracle_monotonic_state_with_inv
          |> Q.SPEC `\n. n`)
      \\ drule_then (fn t => simp [t]) is_state_oracle_tailrec_cake_orac
      \\ conj_tac
      >- (
        rpt gen_tac \\ disch_tac
        \\ fs [pred_setTheory.IN_PREIMAGE]
        \\ drule bvi_tailrecProofTheory.compile_prog_next_mono
        \\ disch_tac \\ fs [EVAL ``0 < bvl_to_bvi_namespaces``]
        \\ gen_tac \\ disch_tac \\ fs []
        \\ drule_then drule (GEN_ALL bvi_tailrecProofTheory.compile_prog_MEM)
        \\ strip_tac \\ fs []
        \\ fs [state_co_def]
        \\ rpt (pairarg_tac \\ fs [])
        \\ rveq \\ fs []
        \\ drule_then drule
              (GEN_ALL bvl_to_bviProofTheory.compile_inc_next_range)
        \\ simp []
      )
      \\ simp [FST_state_co, pred_setTheory.IN_PREIMAGE, cake_orac_0,
              config_tuple2_def]
      \\ fs [backendTheory.compile_def, compile_tap_def,
            to_bvi_def, to_bvl_def, to_clos_def, to_flat_def,
            bvl_to_bviTheory.compile_def, bvi_inlineTheory.compile_prog_def]
      \\ rpt (pairarg_tac \\ fs [])
      \\ drule_then assume_tac attach_bitmaps_SOME
      \\ ntac 6 (rveq \\ fs [])
      (* bvi_inline runs last and preserves names *)
      \\ imp_res_tac bvi_inlineProofTheory.compile_inc_MAP_FST
      \\ fs []
      \\ drule bvi_tailrecProofTheory.compile_prog_next_mono
      \\ disch_tac \\ fs []
      \\ simp [EVAL ``0 < bvl_to_bvi_namespaces``,
          EVAL ``(bvl_num_stubs + 2) MOD bvl_to_bvi_namespaces``]
      \\ assume_tac (EVAL ``SUC data_num_stubs <= bvl_num_stubs``)
      \\ fs [] \\ rw [] \\ simp []
      \\ drule_then drule tmc_compile_prog_MEM_not_nss_3
      \\ simp [EVAL ``(bvl_num_stubs + 3) MOD bvl_to_bvi_namespaces``]
      \\ disch_tac \\ fs []
      \\ drule_then drule (GEN_ALL bvi_tailrecProofTheory.compile_prog_MEM)
      \\ disch_tac \\ fs []
      \\ drule_then drule (GEN_ALL compile_prog_avoids_nss_2)
      \\ simp []
    )
    \\ pop_assum mp_tac
    \\ match_mp_tac (GEN_ALL backendPropsTheory.oracle_monotonic_subset)
    \\ simp []
    \\ gen_tac
    \\ fs [Abbr `inner`, state_co_def]
    \\ rpt (pairarg_tac \\ fs [])
    \\ rveq \\ fs []
    \\ rw [SUBSET_DEF, IN_PREIMAGE]
    \\ qpat_x_assum `cake_orac (:'a) _ _ _ _ _ _ = _` mp_tac
    \\ simp [cake_orac_def, config_tuple2_def]
    \\ strip_tac \\ rveq \\ fs []
    \\ rpt (pairarg_tac \\ fs [])
    \\ rveq \\ fs []
    \\ drule_then drule tmc_compile_prog_MEM_not_nss_3
    \\ drule_then drule configs_nn3_MOD_namespaces_ok
    \\ rw [configs_nn3_MOD_namespaces]
  )
  \\ Cases_on `z = 3`
  >- (
    (* labels in modulus group 3 are allocated by bvi_tmc *)
    irule (Q.ISPEC `((<) : num -> num -> bool)` oracle_monotonic_rel_mono)
    \\ simp []
    \\ drule_then (mp_tac o GSYM) bvl_to_bvi_orac_eq
    \\ simp [full_co_def]
    \\ disch_then kall_tac
    \\ irule (Q.ISPEC `\n. n MOD bvl_to_bvi_namespaces = 3`
            oracle_monotonic_state_with_inv
        |> Q.SPEC `\n. n`)
    \\ drule_then (fn t => simp [t]) is_state_oracle_tmc_cake_orac
    \\ conj_tac
    >- (
      rpt gen_tac \\ disch_tac
      \\ fs [pred_setTheory.IN_PREIMAGE]
      \\ drule bvi_tmcProofTheory.compile_prog_next_mono
      \\ disch_tac \\ fs [EVAL ``0 < bvl_to_bvi_namespaces``]
      \\ gen_tac \\ disch_tac \\ fs []
      \\ drule_then drule (GEN_ALL bvi_tmcProofTheory.compile_prog_MEM)
      \\ strip_tac \\ fs []
      \\ fs [state_co_def]
      \\ rpt (pairarg_tac \\ fs [])
      \\ rveq \\ fs []
      \\ qpat_x_assum `cake_orac (:'a) _ _ _ _ _ _ = _` mp_tac
      \\ simp [cake_orac_def, config_tuple2_def]
      \\ strip_tac \\ rveq \\ fs []
      \\ rpt (pairarg_tac \\ fs [])
      \\ rveq \\ fs []
      \\ drule_then drule tailrec_compile_prog_MEM_not_nss_2
      \\ drule_then drule configs_nn2_MOD_namespaces_ok
      \\ rw [configs_nn2_MOD_namespaces]
      >- (
        CCONTR_TAC \\ fs []
        \\ drule_then drule
              (GEN_ALL bvl_to_bviProofTheory.compile_inc_next_range)
        \\ simp []
      )
      \\ drule_then drule
            (GEN_ALL bvl_to_bviProofTheory.compile_inc_next_range)
      \\ fs []
    )
    \\ simp [FST_state_co, pred_setTheory.IN_PREIMAGE, cake_orac_0,
            config_tuple2_def]
    \\ fs [backendTheory.compile_def, compile_tap_def,
          to_bvi_def, to_bvl_def, to_clos_def, to_flat_def,
          bvl_to_bviTheory.compile_def, bvi_inlineTheory.compile_prog_def]
    \\ rpt (pairarg_tac \\ fs [])
    \\ drule_then assume_tac attach_bitmaps_SOME
    \\ ntac 6 (rveq \\ fs [])
    \\ imp_res_tac bvi_inlineProofTheory.compile_inc_MAP_FST
    \\ fs []
    \\ drule bvi_tmcProofTheory.compile_prog_next_mono
    \\ disch_tac \\ fs []
    \\ simp [EVAL ``0 < bvl_to_bvi_namespaces``,
        EVAL ``(bvl_num_stubs + 3) MOD bvl_to_bvi_namespaces``]
    \\ assume_tac (EVAL ``SUC data_num_stubs <= bvl_num_stubs``)
    \\ fs [] \\ rw [] \\ simp []
    \\ drule_then drule (GEN_ALL bvi_tmcProofTheory.compile_prog_MEM)
    \\ disch_tac \\ fs []
    \\ drule_then drule tailrec_compile_prog_MEM_not_nss_2
    \\ simp [EVAL ``(bvl_num_stubs + 2) MOD bvl_to_bvi_namespaces``]
    \\ disch_tac \\ fs []
    \\ drule_then (qspecl_then [`ARB`,`ARB`] mp_tac)
           bvl_to_bviProofTheory.compile_prog_code_labels_domain
    \\ disch_tac \\ fs []
    \\ fs [EVAL ``0 < bvl_to_bvi_namespaces``,
           EVAL ``bvl_num_stubs MOD bvl_to_bvi_namespaces``]
    >- (gvs [] \\ qpat_x_assum `_ MOD _ = 3` mp_tac \\ EVAL_TAC \\ simp [])
    \\ qpat_x_assum `MEM _ (MAP FST (stubs _ _))` mp_tac
    \\ EVAL_TAC \\ rw [] \\ simp []
  )
  \\ qpat_x_assum `z < _`
    (mp_tac o CONV_RULE EVAL o REWRITE_RULE [GSYM IN_COUNT])
  \\ simp []
QED

Theorem syntax_oracle_ok_start:
  clos_to_bvlProof$syntax_oracle_ok c (c' with start updated_by f) es co =
  clos_to_bvlProof$syntax_oracle_ok c c' es co
Proof
  simp [clos_to_bvlProofTheory.syntax_oracle_ok_def]
QED

Theorem monotonic_labels_bvl:
  compile asm_conf c prog = SOME (b,bm:num list,c') /\ backend_config_ok asm_conf c
  ==>
  oracle_monotonic (set o MAP FST o SND) (≠)
    (set (MAP FST (SND (to_bvl c prog))))
    (cake_orac (:'a) asm_conf c' syntax config_tuple2 (\ps. ps.bvl_prog))
Proof
  rw []
  \\ qpat_assum `_ = SOME _`
    (assume_tac o REWRITE_RULE [backendTheory.compile_def])
  \\ fs [compile_tap_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ drule attach_bitmaps_SOME
  \\ rw []
  \\ drule_then drule (GEN_ALL cake_orac_clos_syntax_oracle_ok)
  \\ simp [to_clos_def, to_flat_def]
  \\ disch_then (qspec_then `syntax` mp_tac)
  \\ impl_tac >- (
    fs [backend_config_ok_def] \\ metis_tac []
  )
  \\ disch_tac
  \\ irule (Q.ISPEC `((<) : num -> num -> bool)` oracle_monotonic_rel_mono)
  \\ simp []
  \\ drule_then drule (GEN_ALL
    (Q.INST_TYPE [`:'a` |-> `:'x`] syntax_oracle_ok_bvl_FST_monotonic))
  \\ drule_then (fn t => simp [t]) clos_to_bvl_orac_eq
  \\ match_mp_tac backendPropsTheory.oracle_monotonic_subset
  \\ simp [cake_orac_0, config_tuple1_def]
  \\ simp [to_bvl_def, to_clos_def, to_flat_def]
  \\ fs [clos_to_bvlTheory.compile_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ rveq \\ fs []
  \\ drule clos_to_bvlProofTheory.compile_common_MAP_FST_compile_prog
  \\ imp_res_tac clos_to_bvlProofTheory.compile_common_max_app
  \\ simp [clos_to_bvlProofTheory.set_MAP_code_sort]
  \\ rw []
  >- (
    rw [SUBSET_DEF, miscTheory.toAList_domain,MAP_MAP_o,o_DEF,UNCURRY,ETA_AX]
    \\ drule clos_to_bvlProofTheory.domain_init_code_lt_num_stubs
    \\ simp []
  )
  \\ simp [clos_to_bvlTheory.num_stubs_def]
QED

Theorem good_code_lab_oracle:
  compile asm_conf c prog = SOME (b,bm:num list,c') /\
  (* validity of the code produced in the oracle at step i
    - the tricky bit is cfg.labels, which gathers past and current labels
    - older labels must always be there
    - newer labels should never overlap older ones
  *)
  cake_orac (:'a) asm_conf c' syntax (SND ∘ SND ∘ SND ∘ SND ∘ SND ∘ SND ∘ config_tuple2)
    (λps. ps.lab_prog) i = (cfg,code) /\
  isa_bits asm_conf = dimindex (:'a) /\
  backend_config_ok asm_conf c /\
  asm_conf = mc.target.config /\
  lab_to_targetProof$mc_conf_ok (mc:('a,'b,'c) machine_config)
  ==>
  lab_to_targetProof$good_code asm_conf cfg.labels code
Proof
  simp [cake_orac_def, compile_inc_progs_defs]
  \\ rpt (pairarg_tac \\ fs [])
  \\ rw [] \\ rveq \\ fs []
  \\ simp[stack_to_labTheory.compile_no_stubs_def, good_code_def]
  \\ qmatch_goalsub_abbrev_tac`MAP prog_to_section ppg`
  \\ `stack_to_labProof$labels_ok (MAP prog_to_section ppg)`
  by suspend "labels"
  \\ drule labels_ok_imp
  \\ simp[]
  \\ strip_tac
  \\ conj_tac >- suspend "encoding"
  \\ conj_tac >- suspend "disjoint"
  \\ ‘(cake_configs (:'a) mc.target.config c' syntax i).stack_conf.perf_calls = F’
     by (drule cake_orac_config_eqs \\ fs [backend_config_ok_def])
  \\ gvs []
  \\ drule (word_to_stack_good_handler_labels_incr
    |> REWRITE_RULE [AND_IMP_INTRO, Once CONJ_COMM] |> GEN_ALL)
  \\ impl_tac >-
    simp [wordConvsProofTheory.word_good_handlers_word_to_word_incr,
      data_to_word_good_handlers_incr]
  \\ disch_tac
  \\ drule_then drule (stack_to_lab_stack_good_handler_labels_incr
    |> REWRITE_RULE [Once CONJ_COMM] |> GEN_ALL)
  \\ simp [GSYM PULL_EXISTS]
  \\ reverse impl_tac >- simp [SUBSET_DEF]
  \\ simp [stack_to_labTheory.compile_no_stubs_def, Abbr `ppg`] \\ metis_tac []
QED

Resume good_code_lab_oracle[labels]:
    drule_then (match_mp_tac o Q.SPECL [`syntax`,`i`]) (Q.GEN `cfg` lab_labels_ok_oracle)
    \\ simp [cake_orac_def, compile_inc_progs_defs, stack_to_labTheory.compile_no_stubs_def]
QED

Resume good_code_lab_oracle[encoding]:
    fs [backend_config_ok_def]
    \\ irule prog_to_section_asm_insts_ok
    \\ simp[Abbr`ppg`]
    \\ irule stack_namesProofTheory.stack_names_stack_asm_ok
    \\ drule cake_orac_config_eqs
    \\ strip_tac
    \\ simp[Once EVERY_MAP]
    \\ simp[LAMBDA_PROD]
    \\ simp[stack_removeTheory.prog_comp_def]
    \\ simp[Once EVERY_MEM, FORALL_PROD]
    \\ rpt gen_tac \\ strip_tac
    \\ irule stack_removeProofTheory.stack_remove_comp_stack_asm_name
    \\ simp[]
    \\ rfs [stack_removeProofTheory.arch_size]
    \\ conj_tac >- fs[mc_conf_ok_def]
    \\ rpt (conj_tac >- ( fs[] \\ EVAL_TAC \\ fs[] ))
    \\ pop_assum mp_tac
    \\ simp[Once MEM_MAP, EXISTS_PROD]
    \\ simp[stack_allocTheory.prog_comp_def]
    \\ simp[FST_EQ_EQUIV]
    \\ strip_tac
    \\ qhdtm_x_assum`comp`mp_tac
    \\ specl_args_of_then``stack_alloc$comp`` stack_allocProofTheory.stack_alloc_comp_stack_asm_name
          (Q.ISPEC_THEN`mc.target.config`mp_tac o Q.GEN`c`)
    \\ ntac 2 strip_tac \\ fs[]
    \\ rfs []
    \\ first_x_assum match_mp_tac
    \\ qmatch_asmsub_abbrev_tac`compile_word_to_stack ac F kkk pp qq`
    \\ Cases_on`compile_word_to_stack ac F kkk pp qq`
    \\ fs[Abbr`ac`]
    \\ drule compile_word_to_stack_convs
    \\ impl_tac
    >- suspend "word_convs"
    \\ simp[EVERY_MEM, FORALL_PROD] \\ fs[]
    \\ disch_then drule
    \\ simp[]
QED

Resume good_code_lab_oracle[disjoint]:
    drule_then (qspecl_then [`syntax`,`i`] mp_tac) monotonic_DISJOINT_labels_lab
    \\ impl_tac >- (
      drule_then irule monotonic_labels_stack_to_lab
      \\ simp []
      \\ drule_then irule monotonic_labels_bvi_down_to_stack
      \\ simp []
      \\ drule_then irule monotonic_labels_bvl_to_bvi
      \\ simp []
      \\ drule_then irule monotonic_labels_bvl
      \\ simp []
    )
    \\ simp[config_tuple2_def]
    \\ disch_tac
    \\ drule_then irule DISJOINT_SUBSET
    \\ simp [Abbr `ppg`]
    \\ simp [cake_orac_def, compile_inc_progs_defs, stack_to_labTheory.compile_no_stubs_def]
    \\ qmatch_goalsub_abbrev_tac`MAP prog_to_section ps`
    \\ simp [labPropsTheory.get_code_labels_def]
    \\ simp [SUBSET_DEF, MEM_MAP, PULL_EXISTS]
    \\ simp [stack_to_labTheory.prog_to_section_def, UNCURRY, PULL_EXISTS,
       labPropsTheory.sec_get_code_labels_def, EXISTS_PROD, FORALL_PROD]
    \\ metis_tac []
QED

Resume good_code_lab_oracle[word_convs]:
      simp []
      \\ reverse conj_tac
      >- ( fs[Abbr`kkk`] \\ drule_then (simp o single) cake_orac_config_eqs )
      \\ qmatch_asmsub_abbrev_tac`Abbrev (pp = MAP _ pp0)`
      \\ drule_then assume_tac (GEN_ALL MAP_full_compile_single_to_compile)
      \\ drule_then (rfs o single) cake_orac_config_eqs
      \\ drule compile_to_word_conventions2
      \\ impl_tac
      >- (fs[Abbr‘pp0’]>>
          irule_at Any EVERY_MONOTONIC>>
          qexists ‘λx. wordConvs$no_share_inst (FST $ SND $ SND x)’>>
          simp[FORALL_PROD]>>
          fs[EVERY_MAP,LAMBDA_PROD]>>
          simp[data_to_wordTheory.compile_part_def]>>
          simp[EVERY_MEM]>>rw[]>>
          pairarg_tac>>fs[]>>
          irule comp_no_share_inst>>metis_tac[PAIR])
      \\ simp[]
      \\ simp[EVERY_MEM, UNCURRY, Abbr`kkk`]
      \\ rw[]
      \\ first_x_assum drule
      (* kills a bad split *)
      \\ simp[CONJ_ASSOC]
      \\ rename1`_ ∧ P ⇒ _`
      \\ rw[]
      \\ first_x_assum irule
      \\ simp[Abbr`pp0`, FORALL_PROD]
      \\ simp[MEM_MAP, EXISTS_PROD]
      \\ simp[data_to_wordTheory.compile_part_def]
      \\ simp[PULL_EXISTS]
      \\ rw[]
      \\ irule data_to_word_syntaxProofTheory.comp_no_inst
      \\ simp []
      \\ EVAL_TAC
      \\ fs[backend_config_ok_def, asmTheory.int_offset_ok_def,
            data_to_wordTheory.conf_ok_def]
      \\ pairarg_tac \\ fs[]
      \\ pairarg_tac \\ fs[]
      \\ fsrw_tac[DNF_ss][]
      \\ conj_tac \\ first_x_assum irule
      \\ fs[mc_conf_ok_def]
      \\ fs[]
QED

Finalise good_code_lab_oracle;

Theorem oracle_stack_good_code:
  compile asm_conf c prog = SOME (b,bm:num list,c') /\
  reg_count_sub = (asm_conf.reg_count
    - (LENGTH asm_conf.avoid_regs + 3)) /\
  isa_bits asm_conf = dimindex (:'a) /\
  backend_config_ok asm_conf c /\ lab_to_targetProof$mc_conf_ok (mc:('a,'b,'c) machine_config) /\
  asm_conf = mc.target.config ==>
  stack_to_labProof$good_code reg_count_sub
    (FST (SND (cake_orac (:'a) asm_conf c' syntax f (\ps. (ps.stack_prog, (MAP n2w ps.cur_bm:'a word list))) n)))
Proof
  strip_tac
  \\ drule_then (qspecl_then [`syntax`,`n`] mp_tac) cake_orac_stack_ALL_DISTINCT
  \\ fs [cake_orac_def, compile_inc_progs_defs]
  \\ rpt (pairarg_tac \\ fs [])
  \\ rw [] \\ rveq \\ fs []
  \\ simp [stack_to_labProofTheory.good_code_def]
  \\ imp_res_tac word_to_stackProofTheory.MAP_FST_compile_word_to_stack
  \\ simp [Q.SPEC`P o FST`(INST_TYPE[alpha|->``:'a # 'b # 'c``]EVERY_CONJ)
              |> Q.SPEC`Q o FST o SND` |> SIMP_RULE (srw_ss()) [LAMBDA_PROD]]
  \\ simp [GSYM ALL_EL_MAP, GSYM CONJ_ASSOC]
  \\ simp [MAP_MAP_o, o_DEF, word_to_wordTheory.full_compile_single_def, UNCURRY]
  \\ simp [ETA_THM]
  \\ conj_tac >- (
    drule_then (qspecl_then [`syntax`,`n`] mp_tac) bvl_num_stubs_LE_bvi_prog
    \\ simp [cake_orac_def, compile_inc_progs_defs]
    \\ match_mp_tac listTheory.EVERY_MONOTONIC
    \\ EVAL_TAC
    \\ simp []
  )
  \\ ‘(cake_configs (:'a) mc.target.config c' syntax n).stack_conf.perf_calls = F’
     by (drule cake_orac_config_eqs \\ fs [backend_config_ok_def])
  \\ gvs []
  \\ qmatch_asmsub_abbrev_tac`compile_word_to_stack ac F kkk pp`
  \\ drule (GEN_ALL compile_word_to_stack_convs)
  \\ simp[]
  \\ qmatch_asmsub_abbrev_tac`Abbrev (pp = MAP _ pp0)`
  \\ drule_then assume_tac (GEN_ALL MAP_full_compile_single_to_compile)
  \\ rfs []
  \\ drule compile_to_word_conventions2
  \\ impl_tac
  >- (fs[Abbr‘pp0’]>>
      irule_at Any EVERY_MONOTONIC>>
      qexists ‘λx. wordConvs$no_share_inst (FST $ SND $ SND x)’>>
      simp[FORALL_PROD]>>
      fs[EVERY_MAP,LAMBDA_PROD]>>
      simp[data_to_wordTheory.compile_part_def]>>
      simp[EVERY_MEM]>>rw[]>>
      pairarg_tac>>fs[]>>
      irule comp_no_share_inst>>metis_tac[PAIR])
  \\ gvs[Abbr`ac`]
  \\ drule cake_orac_config_eqs
  \\ strip_tac
  \\ simp[]
  \\ strip_tac
  \\ impl_tac
  >- (
    simp[EVERY_MAP, LAMBDA_PROD]
    \\ fs[Abbr`kkk`]
    \\ fs [backend_config_ok_def, lab_to_targetProofTheory.mc_conf_ok_def]
    \\ fs[EVERY_MEM] \\ rw[]
    \\ first_x_assum drule
    \\ pairarg_tac
    (* kills a bad split *)
    \\ simp[CONJ_ASSOC]
    \\ rename1`_ ∧ P ⇒ _`
    \\ rw[]
    \\ first_x_assum irule
    \\ simp[Abbr`pp0`, FORALL_PROD]
    \\ simp[MEM_MAP, EXISTS_PROD]
    \\ simp[data_to_wordTheory.compile_part_def]
    \\ simp[PULL_EXISTS]
    \\ rw[]
    \\ irule data_to_word_syntaxProofTheory.comp_no_inst
    \\ simp []
    \\ drule_then (fn t => simp [t]) cake_orac_config_eqs
    \\ fs[backend_config_ok_def, asmTheory.int_offset_ok_def, ensure_fp_conf_ok_def,
          data_to_wordTheory.conf_ok_def]
    \\ rpt (pairarg_tac \\ fs[])
    \\ fsrw_tac[DNF_ss][]
    \\ conj_tac \\ first_x_assum irule
    \\ fs[mc_conf_ok_def]
    \\ fs[])
  \\ simp[]
  \\ strip_tac
  \\ simp[EVERY_MAP]
  \\ rw [] \\ TRY (
    first_x_assum (fn t => mp_tac t \\ match_mp_tac MONO_EVERY)
    \\ simp [UNCURRY]
    \\ simp [Abbr `kkk`]
    \\ drule_then (fn t => simp [t]) cake_orac_config_eqs
    \\ rw []
    \\ drule_then irule word_to_stackProofTheory.reg_bound_mono
    \\ fs [backend_config_ok_def]
  )
  \\ drule compile_word_to_stack_lab_pres
  \\ simp[Q.SPEC`P o FST`(INST_TYPE[alpha|->``:'a # 'b # 'c``]EVERY_CONJ)
          |> Q.SPEC`Q o FST o SND` |> SIMP_RULE (srw_ss()) [LAMBDA_PROD]]
  \\ simp[o_DEF]
  \\ reverse impl_tac
  >- (
    fs[EVERY_MEM, FORALL_PROD]
    \\ rfs[Abbr`kkk`]
    \\ metis_tac[] )
  \\ qhdtm_x_assum`LIST_REL`mp_tac
  \\ simp[EVERY2_MAP,wordConvsTheory.labels_rel_def]
  \\ simp[LIST_REL_EL_EQN]
  \\ strip_tac
  \\ simp[Once EVERY_MEM]
  \\ simp[MEM_EL]
  \\ gen_tac
  \\ disch_then(qx_choose_then`i`strip_assume_tac)
  \\ first_x_assum(qspec_then`i`mp_tac)
  \\ pairarg_tac \\ fs[]
  \\ strip_tac
  \\ qpat_x_assum`_ = EL i _`(assume_tac o SYM) \\ fs[]
  \\ fs[Abbr`pp0`] \\ rfs[EL_MAP]
  \\ qmatch_asmsub_abbrev_tac`compile_part c4_data_conf pp4`
  \\ PairCases_on`pp4`
  \\ pop_assum(assume_tac o SYM o SIMP_RULE std_ss [markerTheory.Abbrev_def])
  \\ fs[data_to_wordTheory.compile_part_def]
  \\ qspecl_then[`c4_data_conf`,`pp40`,`2`,`[]`,`pp42`]mp_tac data_to_word_syntaxProofTheory.data_to_word_lab_pres_lem
  \\ simp[]
  \\ pairarg_tac \\ fs[]
  \\ simp[EVERY_MEM]
  \\ strip_tac
  \\ fs[SUBSET_DEF]
  \\ simp[GSYM FORALL_AND_THM, GSYM IMP_CONJ_THM]
  \\ gen_tac \\ strip_tac
  \\ first_x_assum drule
  \\ strip_tac
  \\ first_x_assum drule
  \\ pairarg_tac \\ rw[]
  \\ qpat_x_assum`MAP FST pp = _`mp_tac
  \\ simp[LIST_EQ_REWRITE, EL_MAP]
  \\ disch_then(qspec_then`i`mp_tac)
  \\ simp[]
QED

Theorem to_lab_good_code_lemma:
  compile aw c.stack_conf c.data_conf lim1 lim2 offs stack_prog = code /\
  compile (asm_conf3:asm_config) F (word_prog:(num # num # wordLang$prog # metadata) list) = (bm, wc, fs, stack_prog) /\
  compile data_conf word_conf asm_conf2 data_prog = (col, word_prog) /\
  stack_to_labProof$labels_ok code /\
  asm_insts_ok conf code
  ==>
  lab_to_targetProof$good_code conf LN code
Proof
  (* start of 'good_code' proof for initial compilation *)
  rw []
  \\ qmatch_asmsub_abbrev_tac `stack_to_labProof$labels_ok lab_prog`
  \\ drule labels_ok_imp \\ strip_tac
  \\ gs [lab_to_targetProofTheory.good_code_def]
  \\ qpat_x_assum`Abbrev(lab_prog = _)` mp_tac
  \\ simp[markerTheory.Abbrev_def]
  \\ disch_then (assume_tac o SYM)
  \\ drule stack_to_lab_stack_good_handler_labels
  \\ simp []
  \\ disch_then match_mp_tac
  \\ drule data_to_word_syntaxProofTheory.data_to_word_good_handlers
  \\ disch_tac
  \\ drule_then drule word_to_stack_good_handler_labels
  \\ simp []
QED

Theorem data_to_word_orac_eq_std = data_to_word_orac_eq
  |> SPEC_ALL |> Q.GEN `f4` |> Q.ISPEC `(SND ∘ SND ∘ SND ∘ SND ∘ SND ∘ config_tuple2)` |> GEN_ALL

Theorem data_to_word_orac_eq_sym_std = data_to_word_orac_eq_std
  |> SIMP_RULE bool_ss []
  |> SPEC_ALL |> UNDISCH_ALL |> GSYM |> DISCH_ALL |> GEN_ALL

(*
max_print_depth := 20
*)

Definition compute_stack_frame_sizes_def:
  compute_stack_frame_sizes c word_prog =
    let reg_count = c.reg_count - LENGTH c.avoid_regs - 5 in
      mapi (λn (arg_count,prog,md).
              let stack_arg_count = arg_count - reg_count ;
                  stack_var_count = MAX (max_var (isa_bits c) prog DIV 2 + 1 - reg_count) stack_arg_count ;
              in if stack_var_count = 0 then 0 else stack_var_count + 1)
        (fromAList (word_prog))
End

Theorem compute_stack_frame_sizes_thm:
  compute_stack_frame_sizes c word_prog =
    let k = c.reg_count - LENGTH c.avoid_regs - 5 in
      mapi (λn (arg_count,prog,md).
        FST (SND (compile_prog c F prog arg_count k (Nil,0)))) (fromAList word_prog)
Proof
  fs [compute_stack_frame_sizes_def]
  \\ rpt (AP_TERM_TAC ORELSE AP_THM_TAC)
  \\ qmatch_goalsub_abbrev_tac `compile_prog _ _ _ _ k`
  \\ fs [FUN_EQ_THM,FORALL_PROD]
  \\ rpt gen_tac
  \\ once_rewrite_tac [word_to_stackTheory.compile_prog_def]
  \\ rewrite_tac [LET_THM]
  \\ CONV_TAC (DEPTH_CONV BETA_CONV)
  \\ pairarg_tac \\ asm_rewrite_tac [FST,SND]
  \\ simp []
QED

Definition is_64_bits_def:
  is_64_bits (:'a) <=> (dimindex (:'a) = 64)
End

Definition is_safe_for_space_def:
  is_safe_for_space (:'a) ffi po asm_conf c prog stack_heap_limit =
    let data_prog = SND (to_data c prog) in
    let word_prog : (num # num # wordLang$prog # metadata) list =
      SND (to_word (asm_conf:asm_config) c prog) in
      dataSem$data_lang_safe_for_space ffi po (fromAList data_prog)
        (dataSem$compute_limits c.data_conf.len_size (is_64_bits (:'a)) c.data_conf.has_fp_ops c.data_conf.has_fp_tern stack_heap_limit)
        (compute_stack_frame_sizes asm_conf word_prog) InitGlobals_location /\
      c.data_conf.gc_kind <> None /\
      ~c.data_conf.malloc_heap
End

Theorem compile_word_conf_eq:
  ∀c prog code data conf w_conf stack_prog.
    (backend$compile asm_conf c prog = SOME (code,data:num list,conf)) ∧
    (to_stack asm_conf c prog = (bm:num list, w_conf,stack_prog))
    ⇒ conf.word_conf.stack_frame_size = w_conf.word_conf.stack_frame_size
Proof
  srw_tac[][FUN_EQ_THM,backendTheory.compile_def,compile_tap_def,
     to_target_def,
     to_lab_def,
     to_stack_def,
     to_word_def,
     to_data_def,
     to_bvi_def,
     to_bvl_def,
     to_clos_def,
     to_flat_def]
  \\ unabbrev_all_tac
  \\ rpt (CHANGED_TAC (srw_tac[][] >> full_simp_tac(srw_ss())[] >> srw_tac[][] >> rev_full_simp_tac(srw_ss())[]))
  \\ rpt (pairarg_tac \\ fs []) \\ rveq \\ rfs []
  \\ fs [backendTheory.compile_def,compile_tap_def
        ,compute_stack_frame_sizes_thm
        ,to_word_def,to_data_def]
  \\ rpt (pairarg_tac \\ fs []) \\ rveq \\ fs [] \\ rveq \\ rfs [] \\ rveq
  \\ qmatch_asmsub_abbrev_tac `attach_bitmaps _ _ c0`
  \\ Cases_on `c0` \\ fs [attach_bitmaps_def]
  \\ PairCases_on `x` \\ fs [attach_bitmaps_def]
  \\ UNABBREV_ALL_TAC \\ rfs [] \\ rveq \\ fs []
QED

Theorem to_word_lab_conf:
  ∀c c' prog p.
    (to_word asm_conf c prog = (c',p))
    ⇒ c.lab_conf = c'.lab_conf
Proof
  srw_tac[][FUN_EQ_THM,backendTheory.compile_def,compile_tap_def,
     to_word_def,
     to_data_def,
     to_bvi_def,
     to_bvl_def,
     to_clos_def,
     to_flat_def]
  \\ rpt (CHANGED_TAC (srw_tac[][] >> full_simp_tac(srw_ss())[] >> srw_tac[][] >> rev_full_simp_tac(srw_ss())[]))
  \\ rpt (pairarg_tac \\ fs []) \\ rveq \\ rfs []
  \\ fs [backendTheory.compile_def,compile_tap_def
        ,compute_stack_frame_sizes_thm
        ,to_word_def,to_data_def]
  \\ rpt (pairarg_tac \\ fs []) \\ rveq \\ fs [] \\ rveq \\ rfs [] \\ rveq
QED

(* TODO: MOVE *)
Theorem PERM_toAList_fromAList:
  ∀p. ALL_DISTINCT (MAP FST p) ⇒ PERM (toAList (fromAList p)) p
Proof
  rw []
  \\ ho_match_mp_tac PERM_ALL_DISTINCT
  \\ conj_tac
  >- (qspec_then `FST` ho_match_mp_tac ALL_DISTINCT_MAP
     \\ rw [ALL_DISTINCT_MAP_FST_toAList])
  \\ conj_tac
  >- (drule ALL_DISTINCT_MAP \\ fs [])
  \\ rw [] \\ PairCases_on `x`
  \\ rw [MEM_toAList,lookup_fromAList]
  \\ drule MEM_ALOOKUP \\ rw []
QED

Theorem compile_word_to_stack_sfs_aux:
∀ac perf k p bm progs' fs' bitmaps.
  compile_word_to_stack ac perf k p (bm:num app_list # num) =
    (progs',fs',bitmaps) ∧ perf = F ⇒
   fromAList
     (MAP
        (λkv.
             (FST kv,
              (λ(arg_count,prog,md).
                   FST (SND (compile_prog ac perf prog arg_count k (Nil:num app_list,0)))) (SND kv))) p)
   = fromAList (MAP (λ((i,_,_),n). (i,n)) (ZIP (progs',fs')))
Proof
  ho_match_mp_tac compile_word_to_stack_ind
  \\ rw [fromAList_def,compile_word_to_stack_def] \\ fs [fromAList_def]
  \\ rpt (pairarg_tac \\ fs []) \\ rveq \\ fs []
  \\ rw [fromAList_def] \\ rveq \\ rfs []
  \\ Cases_on `compile_prog ac F p n k (Nil:num app_list,0)`
  \\ PairCases_on `r` \\ rfs [] \\ rveq \\ fs []
  \\  `f = r0` suffices_by fs []
  \\ fs [compile_prog_def]
  \\ qmatch_asmsub_abbrev_tac `_ p0 = (q,_,_)`
  \\ qmatch_asmsub_abbrev_tac `_ p1 = (prog,_,_)`
  \\ pairarg_tac \\ rveq \\ rfs [] \\ rveq
  \\ pairarg_tac \\ rveq \\ rfs [] \\ rveq
QED

Theorem IMP_is_safe_for_space:
  backend_config_ok (asm_conf:asm_config) c ⇒
  compile asm_conf c prog = SOME (code,data:num list,conf) ⇒
  to_data c prog = (bvi_conf,data_prog) ⇒
  c.data_conf.gc_kind <> None ⇒
  ~c.data_conf.malloc_heap ⇒
  dataSem$data_lang_safe_for_space ffi po (fromAList data_prog)
    (dataSem$compute_limits c.data_conf.len_size (is_64_bits (:'a)) c.data_conf.has_fp_ops c.data_conf.has_fp_tern stack_heap_limit)
    conf.word_conf.stack_frame_size InitGlobals_location
  ⇒ is_safe_for_space (:'a) ffi po asm_conf c prog stack_heap_limit
Proof
  rw [word_to_stackTheory.compile_def,word_to_stackTheory.compile_prog_def
     ,is_safe_for_space_def]
  \\ qmatch_goalsub_abbrev_tac `dataSem$data_lang_safe_for_space _ _ _ _ sfs0`
  \\ qmatch_asmsub_abbrev_tac `dataSem$data_lang_safe_for_space _ _ _ _ sfs1`
  \\ `sfs0 = sfs1` suffices_by fs []
  \\ UNABBREV_ALL_TAC
  \\ fs [compute_stack_frame_sizes_thm]
  \\ Cases_on `to_stack asm_conf c prog` \\ PairCases_on `r`
  \\ drule_then drule compile_word_conf_eq
  \\ rw []
  \\ fs [to_stack_def,word_to_stackTheory.compile_def]
  \\ rpt (pairarg_tac \\ fs []) \\ rveq \\ fs []
  \\ fs [compile_word_to_stack_def]
  \\ rw [fromAList_def]
  \\ drule_then drule to_word_labels_ok
  \\ rw [] \\ ntac 2 (pop_assum kall_tac)
  \\ fs [mapi_Alist]
  \\ drule_then assume_tac PERM_toAList_fromAList
  \\ qmatch_goalsub_abbrev_tac `fromAList (MAP f0 _)`
  \\ drule_then (qspec_then `f0` assume_tac) PERM_MAP
  \\ drule PERM_IMP_fromAList_EQ_fromAList
  \\ impl_tac
  >- (qspecl_then [`MAP FST (MAP f0 (toAList (fromAList p)))`,
                  `MAP FST (MAP f0 p)`] mp_tac ALL_DISTINCT_PERM
     \\ impl_tac >- rw [PERM_MAP]
     \\ rw [MAP_MAP_o]
     \\ `FST o f0 = FST` suffices_by fs []
     \\ rw [FUN_EQ_THM]
     \\ Cases_on `x`
     \\ UNABBREV_ALL_TAC
     \\ rw [])
  \\ rw [Abbr`f0`]
  \\ ntac 2 (pop_assum kall_tac)
  \\ qpat_x_assum `compile_word_to_stack _ _ _ _ _ = _` mp_tac
  \\ qmatch_goalsub_abbrev_tac `compile_word_to_stack _ _ k0`
  \\ qmatch_goalsub_abbrev_tac `compile_prog _ _ _ _ k1 `
  \\ drule to_word_lab_conf
  \\ drule to_word_perf_calls
  \\ strip_tac
  \\ `k0 = k1` suffices_by
     (rw []
      \\ ho_match_mp_tac compile_word_to_stack_sfs_aux
      \\ gvs [backend_config_ok_def]
      \\ asm_exists_tac \\ fs [])
  \\ UNABBREV_ALL_TAC
  \\ rw []
QED

Definition read_limits_def:
  read_limits (asm_conf:asm_config) (c:config) mc ms =
    stack_removeProof$get_stack_heap_limit
      (2 * max_heap_limit (dimindex (:α)) c.data_conf - 1)
      (mc.target.get_reg ms (find_name c.stack_conf.reg_names 2) :'a word,
       mc.target.get_reg ms (find_name c.stack_conf.reg_names 3) :'a word,
       mc.target.get_reg ms (find_name c.stack_conf.reg_names 4) :'a word)
End

Theorem FST_SND_EQ[local]:
  (FST x = y /\ SND x = z <=> x = (y,z)) /\
  (SND x = z /\ FST x = y <=> x = (y,z))
Proof
  Cases_on `x` \\ fs [] \\ metis_tac []
QED

Theorem PERMUTE_IMP_LINV[local]:
  f PERMUTES UNIV ⇒ ∀x y. (y = LINV f UNIV x ⇔ x = f y)
Proof
  rw [] \\ eq_tac \\ rw []
  \\ imp_res_tac pred_setTheory.BIJ_LINV_INV \\ fs [BIJ_DEF]
  \\ imp_res_tac pred_setTheory.LINV_DEF \\ fs []
QED

Theorem state_co_inc_compile_has_flat_comp:
  compile asm_conf c prog = SOME (b,bm:num list,c') ==>
  state_co (\c (env_id,decs:ast$dec list). inc_compile env_id c (f decs)) (cake_orac (:'a) asm_conf c' src config_tuple1 g) =
  pure_co (source_to_flat$compile_flat c.source_conf.pattern_cfg) o
  state_co (\c (env_id,decs). inc_compile_prog env_id c (f decs)) (cake_orac (:'a) asm_conf c' src config_tuple1 g)
Proof
  simp [FUN_EQ_THM, state_co_def, pure_co_def, UNCURRY]
  \\ simp [source_to_flatTheory.inc_compile_def, source_to_flatTheory.compile_flat_def, UNCURRY]
  \\ rw []
  \\ AP_THM_TAC
  \\ simp [source_to_flatTheory.inc_compile_prog_def, UNCURRY]
  \\ simp [cake_orac_def, UNCURRY, config_tuple1_def]
  \\ drule_then (simp o single) cake_orac_config_eqs
QED

Theorem inc_compile_prog_oracle_no_exit[local]:
  EVERY flatProps$no_exit (flat_ticks$remove_ticks_decs (SND
    (state_co (λc (env_id,decs). source_to_flat$inc_compile_prog env_id c (f decs))
       orac n)))
Proof
  simp [SND_state_co, UNCURRY,
        flat_ticksProofTheory.remove_ticks_decs_no_exit,
        source_to_flatProofTheory.inc_compile_prog_no_exit]
QED

(* the source eval state for a compiler instance: Eval may be initialised
   with the initial compiler state and a closure that implements the
   compiler *)
Definition mk_src_eval_state_def:
  mk_src_eval_state ci (:'ffi) =
    <| decode_decs := v_fun_abs ci.decs_dom ci.decs_v ;
       env_id_counter := (0,0,1) ;
       init_ok := (λst cl. st = ci.config_v ci.init_state ∧
                     evalSem$compiler_closure (mk_compiler_fun_from_ci ci)
                       (v_fun_abs ci.decs_dom ci.decs_v)
                       (ci.config_v ci.init_state) cl (:'ffi)) ;
       initialised := F ;
       closure := Conv NONE [] ;
       history := [] |> : source_eval_state
End

Definition add_eval_state_def:
  add_eval_state NONE (s0:'ffi semanticPrimitives$state) = s0 /\
  add_eval_state (SOME ci) (s0:'ffi semanticPrimitives$state) =
    s0 with <| eval_state := SOME (mk_src_eval_state ci (:'ffi)) |>
End

Theorem add_eval_state_ffi:
  (add_eval_state opt_ev s0).ffi = s0.ffi
Proof
  Cases_on `opt_ev` \\ simp [add_eval_state_def]
QED

Theorem add_eval_state_ptr_eq_oracle:
  (add_eval_state opt_ev s0).ptr_eq_oracle = s0.ptr_eq_oracle
Proof
  Cases_on `opt_ev` \\ simp [add_eval_state_def]
QED

Definition opt_eval_config_wf_def:
  opt_eval_config_wf (:'a) asm_conf c' (SOME ci) = (
    ci.compiler_fun = compile_inc_progs_for_eval asm_conf /\
    INJ ci.config_v UNIV UNIV /\ ci.init_state = c' /\
    (!cfg. data_v (ci.config_v cfg))) /\
  opt_eval_config_wf (:'a) asm_conf c' NONE = T
End

(* the source state and the evalSem state that the compiler proofs
   start from correspond *)
Theorem to_evalSem_ok_add_eval_state:
  opt_eval_config_wf (:'a) asm_conf c' ev ∧ s0.eval_state = NONE ⇒
  source_eval_semProof$to_evalSem_ok (OPTION_MAP mk_init_eval_state ev)
    (add_eval_state ev (s0:'ffi semanticPrimitives$state))
Proof
  Cases_on ‘ev’
  \\ rw [add_eval_state_def, opt_eval_config_wf_def,
         source_eval_semProofTheory.to_evalSem_ok_def,
         source_eval_semProofTheory.eval_state_ok_def,
         mk_src_eval_state_def,
         source_eval_oracleProofTheory.mk_init_eval_state_def]
  \\ gvs [source_eval_oracleProofTheory.mk_compiler_fun_from_ci_def,
          optionTheory.OPTION_BIND_EQUALS_OPTION, pairTheory.EXISTS_PROD]
QED

Definition backend_from_data_tuple_cc_def:
  backend_from_data_tuple_cc (:'a) asm_conf (c : config) cfg =
    OPTION_MAP (bytes_to_mlstring ## MAP (upper_n2w (arch_wordsize asm_conf.ISA)) ## I) o
      (λprogs.
        (λ(bm0,cfg) progs.
          (λ(progs,fs,bm).
            OPTION_MAP
              (λ(bytes,cfg).
                (bytes,append (FST bm),(SND bm,cfg)))
              (compile asm_conf cfg
                (MAP prog_to_section
                  (MAP
                    (prog_comp c.stack_conf.reg_names)
                    (MAP
                      (prog_comp (arch_wordsize asm_conf.ISA) c.stack_conf.jump
                        asm_conf.addr_offset
                        (asm_conf.reg_count - (LENGTH asm_conf.avoid_regs + 3)))
                      (MAP prog_comp progs))))))
           (compile_word_to_stack asm_conf F
            ((asm_conf.reg_count - (LENGTH asm_conf.avoid_regs + 3))-2) progs (Nil, bm0)))
              cfg (MAP (λp. full_compile_single (isa_bits asm_conf) asm_conf.two_reg_arith (asm_conf.reg_count - (LENGTH asm_conf.avoid_regs + 5))
              c.word_to_word_conf.reg_alg
              asm_conf (p,NONE)) progs)) o
              MAP (compile_part (ensure_fp_conf_ok asm_conf c.data_conf))
End

Definition backend_from_flat_tuple_cc_def:
  backend_from_flat_tuple_cc (:'a) asm_conf (c : config) =
    backendProps$pure_cc flat_to_clos$inc_compile_decs
      (clos_to_bvlProof$compile_common_inc c.clos_conf
         (backendProps$pure_cc (clos_to_bvl$compile_inc c.clos_conf.max_app)
           (bvl_to_bviProof$full_cc c.bvl_conf (backendProps$pure_cc bvi_to_data_compile_prog
             (backend_from_data_tuple_cc (:'a) asm_conf c)))))
End

Theorem known_cc_eq_state_cc_inc:
  clos_knownProof$known_cc kc cc =
  state_cc (known_compile_inc (known_static_conf kc)) cc
Proof
  Cases_on `kc`
  \\ simp [clos_knownProofTheory.known_cc_def,
           clos_knownTheory.known_compile_inc_def, clos_knownTheory.known_static_conf_def]
  \\ simp [pure_cc_def, state_cc_def, UNCURRY, clos_knownTheory.known_compile_inc_def]
  \\ rw [FUN_EQ_THM, FORALL_PROD]
  \\ simp [clos_to_bvlProofTheory.kcompile_inc_uncurry, clos_knownTheory.reset_inline_factor_def]
  \\ simp [known_reset_spt |> Q.SPEC `kc with inline_factor updated_by g`
        |> SIMP_RULE (srw_ss ()) []]
QED

Theorem known_compile_inc_retreive_spt:
  known_compile_inc (known_static_conf kcfg1)
    (clos_known$option_val_approx_spt kcfg2) p = (spt, p') /\
  IS_SOME kcfg2 = IS_SOME kcfg1 ==>
  clos_known$option_val_approx_spt (option_upd_val_spt spt kcfg2) = spt
Proof
  simp [clos_knownTheory.option_val_approx_spt_def, clos_knownTheory.option_upd_val_spt_def]
  \\ CASE_TAC
  \\ rw []
  \\ fs [clos_knownTheory.known_static_conf_def, clos_knownTheory.known_compile_inc_def]
  \\ rw [clos_knownTheory.option_upd_val_spt_def]
QED

Theorem bytes_to_mlstring_ws_to_chars:
  bytes_to_mlstring ws = implode (ws_to_chars ws)
Proof
  rw [backend_commonTheory.bytes_to_mlstring_def,
      semanticPrimitivesTheory.ws_to_chars_def]
QED

Theorem backend_from_flat_tuple_cc_eq_compile_inc_progs:
  ((^cake_orac_config_inv_f) c') = ((^cake_orac_config_inv_f) c) /\
  src_cfg = c'.source_conf /\
  c.stack_conf.perf_calls = F ∧
  c.source_conf.pattern_cfg = prim_src_config.pattern_cfg ==>
  backend_from_flat_tuple_cc (:'a) asm_conf c (SND (config_tuple1 c'))
    (source_to_flat$compile_flat prim_src_config.pattern_cfg
      (SND (inc_compile_prog env_id src_cfg (source_to_source$inc_compile (source_eval_init$inc_compile_decs decs))))) =
  let (c'', ps) = compile_inc_progs T asm_conf c' (env_id, decs) in
    OPTION_MAP (\(bs, ws). (bs,
        MAP (upper_n2w (arch_wordsize asm_conf.ISA)) (ws:num list),
        SND (config_tuple1 c''))) ps.target_prog
Proof
  disch_tac
  \\ simp [compile_inc_progs_def, pure_cc_def, state_cc_def,
    clos_to_bvlTheory.clos_to_bvl_compile_inc_def,
    clos_to_bvlProofTheory.compile_common_inc_def,
    known_cc_eq_state_cc_inc, bvl_to_bviProofTheory.full_cc_def,
    bvl_to_bviTheory.bvl_to_bvi_compile_inc_all_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ fs [config_tuple1_def, config_tuple2_def]
  \\ rveq \\ fs []
  \\ imp_res_tac source_compile_pattern_cfg
  \\ rfs []
  \\ fs [source_to_flatTheory.inc_compile_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ rveq \\ fs []
  \\ CASE_TAC
  \\ fs [stack_to_labTheory.compile_no_stubs_def, stack_namesTheory.compile_def]
  \\ simp [backend_from_flat_tuple_cc_def, pure_cc_def, state_cc_def,
    backend_from_data_tuple_cc_def,
    clos_to_bvlProofTheory.compile_common_inc_def, known_cc_eq_state_cc_inc,
    bvl_to_bviProofTheory.full_cc_def, stack_to_labTheory.compile_no_stubs_def, stack_namesTheory.compile_def]
  \\ simp [pairTheory.PAIR_MAP]
  \\ simp [UNCURRY]
  \\ imp_res_tac known_compile_inc_retreive_spt
  \\ simp []
  \\ every_case_tac
  \\ simp [DROP_APPEND, bytes_to_mlstring_ws_to_chars]
QED

Theorem compile_inc_progs_src_env[local]:
  (SND (compile_inc_progs T asm_conf c env_decs)).env_id = FST env_decs /\
  (SND (compile_inc_progs T asm_conf c env_decs)).source_prog = SND env_decs
Proof
  simp [compile_inc_progs_def, UNCURRY]
QED

Theorem cake_orac_cfg_f_eq_I:
  !f g. cake_orac (:'a) asm_conf c syntax f g = (f ## I) o cake_orac (:'a) asm_conf c syntax I g
Proof
  simp [FUN_EQ_THM, cake_orac_def, UNCURRY]
QED

Overload "mk_flat_install_conf" = “flatProps$mk_flat_install_conf”;

val mk_flat_install_conf_def = flatPropsTheory.mk_flat_install_conf_def;

Theorem config_wf_abs_conc:
  opt_eval_config_wf (:'a) asm_conf c' (SOME ci) ==>
  v_fun_abs cfgs ci.config_v (ci.config_v cfg) = (if cfg IN cfgs then SOME cfg else NONE)
Proof
  simp [opt_eval_config_wf_def, source_eval_oracleProofTheory.v_rel_abs, INJ_IFF]
  \\ DEEP_INTRO_TAC some_intro
  \\ fs []
  \\ CCONTR_TAC
  \\ gs []
QED

Theorem cake_orac_extended_wf[local]:
  compile asm_conf (c : config) prog = SOME (b,bm:num list,c') /\
  opt_eval_config_wf (:'a) asm_conf c' (SOME ci) ==>
  orac_extended_wf (mk_compiler_fun_from_ci ci)
    ((\(cfg,id,ds). (id, ci.config_v cfg, ds)) ∘
    cake_orac (:'a) asm_conf c' syntax I (λps. (ps.env_id,ps.source_prog)))
Proof
  simp [Once cake_orac_eq_I]
  \\ rw [source_eval_oracleProofTheory.orac_extended_wf_def, cake_orac_SUC2]
  \\ rpt (pairarg_tac \\ fs [])
  \\ fs [source_eval_oracleProofTheory.mk_compiler_fun_from_ci_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ rveq \\ fs []
  \\ imp_res_tac config_wf_abs_conc
  \\ rfs [opt_eval_config_wf_def]
  \\ fs [compile_inc_progs_for_eval_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ rveq \\ fs []
QED

(* the compiler instance as seen after source_to_source: the declarations
   given to Eval are compiled by source_eval_init and source_to_source
   before they are evaluated *)
Definition eval_ci_def:
  eval_ci ci = ci with decs_compile :=
    source_to_source$inc_compile o source_eval_init$inc_compile_decs
End

Theorem mk_compiler_fun_from_ci_eval_ci[local,simp]:
  mk_compiler_fun_from_ci (eval_ci ci) = mk_compiler_fun_from_ci ci
Proof
  simp [FUN_EQ_THM, FORALL_PROD, eval_ci_def,
        source_eval_oracleProofTheory.mk_compiler_fun_from_ci_def]
QED

Theorem eval_ci_simps[local,simp]:
  (eval_ci ci).config_v = ci.config_v ∧
  (eval_ci ci).init_state = ci.init_state ∧
  (eval_ci ci).decs_v = ci.decs_v ∧
  (eval_ci ci).decs_dom = ci.decs_dom ∧
  (eval_ci ci).config_dom = ci.config_dom ∧
  (eval_ci ci).compiler_fun = ci.compiler_fun ∧
  (eval_ci ci).decs_compile =
    source_to_source$inc_compile o source_eval_init$inc_compile_decs
Proof
  simp [eval_ci_def]
QED

Theorem opt_eval_config_wf_eval_ci[local,simp]:
  opt_eval_config_wf (:'a) asm_conf c' (SOME (eval_ci ci)) =
  opt_eval_config_wf (:'a) asm_conf c' (SOME ci)
Proof
  simp [opt_eval_config_wf_def]
QED

(* the compiler of the EvalDecs state, minus the source_eval_init and
   source_to_source steps *)
Definition eval_C_def:
  eval_C ci = (λ(a,b,q). mk_compiler_fun_from_ci ci
                           (a,b,@ds. source_to_source$inc_compile
                                       (source_eval_init$inc_compile_decs ds) = q))
End

(* the compiler of the EvalDecs state, minus the source_eval_init step *)
Definition eval_C_init_def:
  eval_C_init ci = (λ(a,b,ds). eval_C ci (a,b,source_to_source$inc_compile ds))
End

Theorem eval_C_factor[local]:
  opt_eval_config_wf (:'a) asm_conf c' (SOME ci) ==>
  eval_C ci (a,b,source_to_source$inc_compile (source_eval_init$inc_compile_decs ds)) =
  mk_compiler_fun_from_ci ci (a,b,ds)
Proof
  rw [eval_C_def]
  \\ SELECT_ELIM_TAC
  \\ conj_tac >- metis_tac []
  \\ rw []
  \\ fs [opt_eval_config_wf_def, source_eval_oracleProofTheory.mk_compiler_fun_from_ci_def,
         compile_inc_progs_for_eval_eq]
QED

Theorem add_eval_state_init_factor[local]:
  opt_eval_config_wf (:'a) asm_conf c' ev ⇒
  source_eval_initProof$init_factor_st (eval_C_init (THE ev))
    (source_eval_semProof$to_evalSem (OPTION_MAP mk_init_eval_state ev)
       ((s0:'ffi semanticPrimitives$state) with ptr_eq_oracle := po))
Proof
  Cases_on ‘ev’
  \\ rw [source_eval_initProofTheory.init_factor_st_def,
         source_adjust_decsProofTheory.decs_factor_def,
         source_eval_oracleProofTheory.mk_init_eval_state_def, eval_C_init_def]
  \\ drule eval_C_factor
  \\ simp []
QED

(* after source_eval_init, the compiler of the EvalDecs state is
   eval_C_init, which factors through source_to_source *)
Theorem adjust_init_decs_factor[local]:
  source_eval_initProof$init_factor_st C s ⇒
  source_adjust_decsProof$decs_factor_st source_to_source$inc_compile (eval_C ci)
    (s with eval_state updated_by
       OPTION_MAP (source_eval_initProof$init_es (eval_C_init ci)))
Proof
  rw [source_eval_initProofTheory.init_factor_st_def,
      source_adjust_decsProofTheory.decs_factor_st_def]
  \\ Cases_on ‘s.eval_state’
  \\ gvs [source_adjust_decsProofTheory.decs_factor_es_def]
  \\ rename1 ‘s.eval_state = SOME e’
  \\ Cases_on ‘e’
  \\ gvs [source_adjust_decsProofTheory.decs_factor_es_def,
          source_eval_initProofTheory.init_es_def,
          source_adjust_decsProofTheory.adjust_decs_def,
          source_adjust_decsProofTheory.decs_factor_def, eval_C_init_def]
QED

Theorem init_eval_decs_ok_eval_C[local]:
  opt_eval_config_wf (:'a) asm_conf c' (SOME ci) ==>
  init_eval_decs_ok (eval_ci ci)
    (source_adjust_decsProof$adjust_decs source_to_source$inc_compile
       (eval_C ci)
       (source_adjust_decsProof$adjust_decs source_eval_init$inc_compile_decs
          (eval_C_init ci) (mk_init_eval_state ci)))
Proof
  rw [source_eval_oracleProofTheory.init_eval_decs_ok_def,
      source_adjust_decsProofTheory.adjust_decs_def,
      source_eval_oracleProofTheory.mk_init_eval_state_def]
  \\ drule eval_C_factor
  \\ simp [FUN_EQ_THM, OPTION_MAP_COMPOSE]
QED

Theorem get_oracle_eval_state[local]:
  get_oracle ci (s with eval_state := es) env prog = get_oracle ci s env prog ∧
  get_oracle ci (s with eval_state updated_by f) env prog =
  get_oracle ci s env prog
Proof
  simp [source_eval_oracleProofTheory.get_oracle_def]
QED

Theorem to_evalSem_ptr_eq_oracle[local]:
  source_eval_semProof$to_evalSem r (s with ptr_eq_oracle := po) =
  source_eval_semProof$to_evalSem r s with ptr_eq_oracle := po
Proof
  simp []
QED

Theorem cake_orac_eq_get_oracle[local]:
  ¬ evalSem$semantics_determ s env prog Fail /\
  opt_eval_config_wf (:'a) (asm_conf:asm_config) (c':config) (SOME ci) /\
  nsAll (K concrete_v) env.v /\ s.refs = [] /\
  s.eval_state = SOME (EvalDecs eds) /\ init_eval_decs_ok ci eds /\
  (!i r. get_oracle ci s env prog i = SOME r ==> syntax i = (I ## SND) r) /\
  s' = s
  ==>
  !i r x. get_oracle ci s' env prog i = SOME r /\
  cake_orac (:'a) asm_conf c' syntax I (\ps. (ps.env_id,ps.source_prog)) i = x ==>
  (case r of (id, cfg_v, ds) => ?cfg. cfg_v = ci.config_v cfg ∧
    x = (cfg, id, ds))
Proof
  strip_tac
  \\ drule config_wf_abs_conc
  \\ strip_tac
  \\ drule_all (source_eval_oracleProofTheory.get_oracle_props |> INST_TYPE [beta|->``:config``])
  \\ strip_tac
  \\ Induct
  >- (
    simp [FORALL_PROD]
    \\ rpt (gen_tac ORELSE disch_tac)
    \\ fs [cake_orac_0, compile_inc_progs_src_env, opt_eval_config_wf_def]
    \\ rpt (first_x_assum drule)
    \\ rw []
  )
  >- (
    simp [FORALL_PROD]
    \\ rpt (gen_tac ORELSE disch_tac)
    \\ fs []
    \\ last_x_assum (fn t => qspec_then `i` mp_tac t \\ qspec_then `SUC i` mp_tac t)
    \\ rpt (first_x_assum drule)
    \\ simp [EXISTS_PROD]
    \\ rpt disch_tac
    \\ fs [cake_orac_SUC]
    \\ fs [cake_orac_def, source_eval_oracleProofTheory.mk_compiler_fun_from_ci_def]
    \\ imp_res_tac config_wf_abs_conc
    \\ rfs [opt_eval_config_wf_def, compile_inc_progs_for_eval_def]
    \\ rpt (pairarg_tac \\ fs [])
    \\ fs [compile_inc_progs_src_env]
    \\ gvs []
    \\ irule_at Any EQ_REFL
  )
QED

Theorem step_invs_cake_orac[local]:
  st.oracle = f o cake_orac (:'a) asm_conf c' syn I I ==>
  (! x k env_id st decs. x = cake_orac (:'a) asm_conf c' syn I I k ==>
    f x = (env_id, st, decs) ==>
    decs = (SND x).source_prog /\
    env_id = (SND x).env_id /\
    (?d_st. decf st = SOME d_st /\ FST d_st = (FST x).source_conf)) ==>
  source_to_flatProof$src_orac_step_invs (SOME decf)
    (source_to_source$inc_compile o source_eval_init$inc_compile_decs)
    (SOME (EvalOracle st))
Proof
  rw []
  \\ simp [source_to_flatProofTheory.src_orac_step_invs_def]
  \\ rw []
  >- (
    res_tac
    \\ simp [PAIR_FST_SND_EQ]
  )
  \\ Cases_on `SND (f (cake_orac (:'a) asm_conf c' syn I I (SUC k)))`
  \\ Cases_on `f (cake_orac (:'a) asm_conf c' syn I I (SUC k))`
  \\ gvs []
  \\ res_tac
  \\ simp [cake_orac_SUC2]
  \\ rpt (pairarg_tac \\ fs [])
  \\ gvs []
  \\ simp [compile_inc_progs_def]
  \\ simp [source_to_flatTheory.inc_compile_def, source_to_flatTheory.inc_compile_prog_def]
  \\ rpt (pairarg_tac \\ fs [])
QED

(* evalSem is total and deterministic, so a behaviour of the compiled
   program is a behaviour of the input program *)
Theorem source_eval_init_semantics_determ_intro[local]:
  source_eval_initProof$init_factor_st C s /\ env.v = nsEmpty /\
  s.refs = [] /\
  ~ evalSem$semantics_determ s env prog Fail /\
  (~ evalSem$semantics_determ
       (s with eval_state updated_by
          OPTION_MAP (source_eval_initProof$init_es C))
       env (source_eval_init$compile_decs prog) Fail ==>
   evalSem$semantics_determ
       (s with eval_state updated_by
          OPTION_MAP (source_eval_initProof$init_es C))
       env (source_eval_init$compile_decs prog) res) ==>
  evalSem$semantics_determ s env prog res
Proof
  rpt strip_tac
  \\ qspecl_then [‘s’,‘env’,‘prog’] strip_assume_tac
       evalSemPropsTheory.semantics_determ_total
  \\ rename1 ‘evalSem$semantics_determ s env prog b’
  \\ ‘b ≠ Fail’ by metis_tac []
  \\ drule_all source_eval_initProofTheory.compile_semantics
  \\ metis_tac [evalSemPropsTheory.semantics_determ_deterministic]
QED

Theorem source_to_source_semantics_determ_intro[local]:
  env.v = nsEmpty /\
  source_adjust_decsProof$decs_factor_st source_to_source$inc_compile C s /\
  ~ evalSem$semantics_determ s env prog Fail /\
  (~ evalSem$semantics_determ
       (s with eval_state updated_by
          OPTION_MAP (source_adjust_decsProof$adjust_es
                        source_to_source$inc_compile C))
       env (source_to_source$compile prog) Fail ==>
   evalSem$semantics_determ
       (s with eval_state updated_by
          OPTION_MAP (source_adjust_decsProof$adjust_es
                        source_to_source$inc_compile C))
       env (source_to_source$compile prog) res) ==>
  evalSem$semantics_determ s env prog res
Proof
  rpt strip_tac
  \\ qspecl_then [‘s’,‘env’,‘prog’] strip_assume_tac
       evalSemPropsTheory.semantics_determ_total
  \\ rename1 ‘evalSem$semantics_determ s env prog b’
  \\ ‘b ≠ Fail’ by metis_tac []
  \\ drule_all source_to_sourceProofTheory.compile_semantics
  \\ metis_tac [evalSemPropsTheory.semantics_determ_deterministic]
QED

Theorem eval_oracle_semantics_determ_intro[local]:
  !ci. ~ evalSem$semantics_determ s1 env decs Fail /\
  precond_eval_state orac ci s1 env decs /\ s1.refs = [] /\
  nsAll (K concrete_v) env.v /\
  (~ evalSem$semantics_determ (s1 with eval_state := put_oracle ci orac)
       env decs Fail ==>
    evalSem$semantics_determ (s1 with eval_state := put_oracle ci orac)
      env decs res) ==>
  evalSem$semantics_determ s1 env decs res
Proof
  metis_tac [evalSemPropsTheory.semantics_determ_deterministic,
             evalSemPropsTheory.semantics_determ_total,
             source_eval_oracleProofTheory.oracle_semantics_prog]
QED

Theorem flat_compile_semantics_alt[local]:
  source_to_flatProof$precondition interp s env cfg ec prog ∧
  ¬ evalSem$semantics_determ s env prog Fail ∧
  s.ffi = ffi ∧ s.ptr_eq_oracle = po ⇒
  evalSem$semantics_determ s env prog
    (flatSem$semantics ec ffi po (SND (source_to_flat$compile cfg prog)))
Proof
  metis_tac [source_to_flatProofTheory.compile_semantics]
QED

(* the oracle inserted by put_oracle carries the syntax it was built from:
   the record it is inserted into has an empty oracle, so the shift is zero,
   and compile_inc_progs copies the env_id and source_prog through *)
Theorem put_oracle_syntax[local]:
  (I ## SND) o
    (source_eval_oracleProof$orac_s (source_eval_oracleProof$put_oracle ci
       ((\ (cfg,id,ds). (id, cv cfg, ds)) o
        cake_orac (:'a) asm_conf c' syntax I (\ps. (ps.env_id,ps.source_prog))))).oracle =
  syntax
Proof
  simp [source_eval_oracleProofTheory.put_oracle_def,
        source_eval_oracleProofTheory.insert_gen_oracle_def,
        source_eval_oracleProofTheory.orac_s_def]
  \\ rw [FUN_EQ_THM, miscTheory.shift_seq_def, cake_orac_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ drule compile_inc_progs_src_env_tup
  \\ gvs []
QED

Theorem nsDomMod_Bind_empty_modules[local]:
  !v. nsDomMod (Bind v []) = {[]}
Proof
  rw [namespaceTheory.nsDomMod_def, EXTENSION, GSPECIFICATION] >>
  eq_tac
  >- (
    rw [] >>
    pairarg_tac >>
    fs [] >>
    Cases_on `n` >>
    fs [namespaceTheory.nsLookupMod_def])
  >- rw [EXISTS_PROD, namespaceTheory.nsLookupMod_def]
QED

Theorem source_eval_to_flat_semantics:
  ~ evalSem$semantics_determ
      (source_eval_semProof$to_evalSem (OPTION_MAP mk_init_eval_state ev) (s0 with ptr_eq_oracle := po))
      env prog Fail /\
  compile asm_conf (c : config) prog = SOME (b,bm:num list,c') /\
  source_to_flat$compile prim_src_config
    (source_to_source$compile (source_eval_init$compile_decs prog)) = (src_c', p') /\
  THE (prim_sem_env (ffi:'ffi ffi_state)) = (s0, env) /\
  opt_eval_config_wf (:'a) asm_conf c' ev /\
  c.stack_conf.perf_calls = F ∧
  c.source_conf = prim_src_config ==>
  evalSem$semantics_determ
    (source_eval_semProof$to_evalSem (OPTION_MAP mk_init_eval_state ev) (s0 with ptr_eq_oracle := po))
    env prog (flatSem$semantics
    (mk_flat_install_conf
        (backend_from_flat_tuple_cc (:'a) asm_conf c)
        (cake_orac (:'a) asm_conf c'
            (source_eval_oracleProof$syn_of (eval_ci (THE ev))
                (source_eval_semProof$to_evalSem (OPTION_MAP mk_init_eval_state ev)
                   (s0 with ptr_eq_oracle := po))
                env (source_to_source$compile (source_eval_init$compile_decs prog)))
            (SND o config_tuple1) (\ps. ps.flat_prog)))
    s0.ffi po p')
Proof
  rw []
  \\ qabbrev_tac `t0 = source_eval_semProof$to_evalSem (OPTION_MAP mk_init_eval_state ev)
                         (s0 with ptr_eq_oracle := po)`
  \\ qabbrev_tac `orac =
        (\ (cfg, id, ds). (id, (THE ev).config_v cfg, ds))
            o
        cake_orac (:'a) asm_conf c'
            (\i. case get_oracle (eval_ci (THE ev)) t0 env
                        (source_to_source$compile (source_eval_init$compile_decs prog)) i of
                   SOME (id, (v : v), ds) => (id, ds)
                 | _ => ((0, 0), []))
            I (\ps. (ps.env_id,ps.source_prog))`
  \\ qabbrev_tac `es = put_oracle (eval_ci (THE ev)) orac`
  \\ `source_eval_oracleProof$syn_of (eval_ci (THE ev)) t0 env
        (source_to_source$compile (source_eval_init$compile_decs prog)) =
      (I ## SND) o ((source_eval_oracleProof$orac_s es).oracle)` by
       (simp [Abbr `es`, Abbr `orac`]
        \\ simp [put_oracle_syntax]
        \\ simp [FUN_EQ_THM, source_eval_oracleProofTheory.syn_of_def])
  \\ pop_assum (fn th => rewrite_tac [th])
  \\ fs [Q.ISPEC `compile prim_src_config _` PAIR_FST_SND_EQ]
  \\ rveq \\ fs []
  \\ qabbrev_tac ‘prog_co = state_co (λc (env_id,decs).
                         source_to_flat$inc_compile_prog env_id c (source_to_source$inc_compile (source_eval_init$inc_compile_decs decs)))
                (cake_orac (:'a) asm_conf c' ((I ## SND) ∘ (source_eval_oracleProof$orac_s es).oracle)
                    config_tuple1 (\ps. (ps.env_id, ps.source_prog)))’
  \\ reverse (qsuff_tac
    `flat_ticksProof$install_conf_rel
        (mk_flat_install_conf
            (pure_cc (source_to_flat$compile_flat prim_src_config.pattern_cfg)
                (backend_from_flat_tuple_cc (:'a) asm_conf c)) prog_co)
        (mk_flat_install_conf
            (pure_cc (MAP (flat_pattern$compile_dec prim_src_config.pattern_cfg))
                (backend_from_flat_tuple_cc (:'a) asm_conf c))
            (pure_co flat_ticks$remove_ticks_decs o prog_co)) ∧
     flat_patternProof$install_conf_rel
        prim_src_config.pattern_cfg
        (mk_flat_install_conf
            (pure_cc (MAP (flat_pattern$compile_dec prim_src_config.pattern_cfg))
                (backend_from_flat_tuple_cc (:'a) asm_conf c))
            (pure_co flat_ticks$remove_ticks_decs o prog_co))
        (mk_flat_install_conf (backend_from_flat_tuple_cc (:'a) asm_conf c)
            (cake_orac (:'a) asm_conf c' ((I ## SND) ∘ (source_eval_oracleProof$orac_s es).oracle)
                (SND ∘ config_tuple1) (λps. ps.flat_prog)))`
    )
  >- (
    simp [flat_ticksProofTheory.install_conf_rel_def,
          flat_patternProofTheory.install_conf_rel_def, mk_flat_install_conf_def]
    \\ conj_tac
    >- simp [FUN_EQ_THM, pure_cc_def, source_to_flatTheory.compile_flat_def]
    \\ conj_tac
    >- simp [Abbr ‘prog_co’, inc_compile_prog_oracle_no_exit]
    \\ fs [markerTheory.Abbrev_def]
    \\ drule state_co_inc_compile_has_flat_comp
    \\ simp [GSYM source_to_flat_orac_eq]
    \\ simp [FUN_EQ_THM, pure_co_def, source_to_flatTheory.compile_flat_def,
             PAIR_MAP]
  )
  \\ strip_tac
  \\ qunabbrev_tac ‘prog_co’
  \\ qabbrev_tac `the_ev = THE ev`
  \\ Cases_on `ev` \\ fs []
  >- (
    fs [add_eval_state_def]
    \\ `env.v = nsEmpty /\ s0.eval_state = NONE /\ s0.refs = []` by
          gvs [prim_sem_env_eq, namespaceTheory.nsEmpty_def]
    \\ ‘t0.refs = []’ by simp [Abbr ‘t0’]
    \\ irule source_eval_init_semantics_determ_intro
    \\ simp []
    \\ qexists_tac ‘ARB’
    \\ simp [Abbr ‘t0’, source_eval_initProofTheory.init_factor_st_def]
    \\ strip_tac
    \\ irule source_to_source_semantics_determ_intro
    \\ simp []
    \\ qexists_tac ‘ARB’
    \\ simp [source_adjust_decsProofTheory.decs_factor_st_def,
             source_adjust_decsProofTheory.decs_factor_es_def]
    \\ strip_tac
    \\ irule flat_compile_semantics_alt
    \\ simp []
    \\ qpat_x_assum `env.v = _` kall_tac
    \\ qexists_tac `NONE`
    \\ simp [source_to_flatProofTheory.precondition_def]
    \\ goal_assum (first_assum o mp_then Any mp_tac)
    \\ goal_assum (first_assum o mp_then Any mp_tac)
    \\ simp [source_to_flatProofTheory.precondition1_def]
    \\ fs [prim_sem_env_eq]
    \\ rveq \\ fs []
    \\ qexists_tac `I`
    \\ simp [source_to_flatProofTheory.init_global_env_inv_def,
          source_to_flatProofTheory.env_domain_eq_def,
          nsDomMod_Bind_empty_modules]
    \\ EVAL_TAC
    \\ rpt conj_tac
    \\ simp [SUBSET_DEF, GSPECIFICATION, EXISTS_PROD,
          namespaceTheory.nsLookupMod_def]
    \\ gen_tac
    \\ Cases_on `x`
    \\ fs [namespaceTheory.nsLookup_def, namespaceTheory.nsLookupMod_def]
    \\ rpt (IF_CASES_TAC \\ fs []))
  \\ `env.v = nsEmpty /\ s0.eval_state = NONE /\ s0.refs = []` by
        gvs [prim_sem_env_eq, namespaceTheory.nsEmpty_def]
  \\ ‘source_eval_initProof$init_factor_st (eval_C_init the_ev)
        (source_eval_semProof$to_evalSem (SOME (mk_init_eval_state the_ev))
           (s0 with ptr_eq_oracle := po))’
    by (qunabbrev_tac ‘the_ev’
        \\ drule add_eval_state_init_factor \\ simp [Abbr ‘t0’])
  \\ qunabbrev_tac ‘t0’
  \\ drule_then (qspec_then ‘the_ev’ assume_tac) adjust_init_decs_factor
  \\ irule source_eval_init_semantics_determ_intro
  \\ simp []
  \\ qexists_tac ‘eval_C_init the_ev’
  \\ simp []
  \\ strip_tac
  \\ irule source_to_source_semantics_determ_intro
  \\ simp []
  \\ qexists_tac ‘eval_C the_ev’
  \\ rw []
  \\ qspec_then `eval_ci the_ev` irule eval_oracle_semantics_determ_intro
  \\ simp [CONJ_ASSOC]
  \\ qexists_tac `orac`
  \\ qexists_tac `the_ev`
  \\ reverse conj_asm2_tac
  >- (
    drule_then assume_tac init_eval_decs_ok_eval_C
    \\ simp [source_eval_oracleProofTheory.precond_eval_state_def, add_eval_state_def,
             source_adjust_decsProofTheory.adjust_es_def,
             source_eval_initProofTheory.init_es_def]
    \\ fs [markerTheory.Abbrev_def]
    \\ drule_then (CHANGED_TAC o simp o single) cake_orac_extended_wf
    \\ simp [FORALL_PROD]
    \\ rw []
    \\ rpt (pairarg_tac \\ fs [])
    \\ qmatch_asmsub_abbrev_tac ‘get_oracle _ t1 _ _ _ = SOME _’
    \\ ‘opt_eval_config_wf (:'a) asm_conf c' (SOME (eval_ci the_ev))’ by simp []
    \\ drule_then drule cake_orac_eq_get_oracle
    \\ disch_then (first_assum o mp_then (Pat `cake_orac (:'a) _ _ _ _ _ _ = _`) mp_tac)
    \\ disch_then (first_assum o mp_then (Pat `get_oracle _ _ _ _ _ = _`) mp_tac)
    \\ fs [Abbr ‘t1’, get_oracle_eval_state, add_eval_state_def]
    \\ fs [FORALL_PROD, source_adjust_decsProofTheory.adjust_es_def,
             source_eval_initProofTheory.init_es_def]
  )
  \\ rw []
  \\ fs [markerTheory.Abbrev_def, source_eval_oracleProofTheory.put_oracle_def]
  \\ irule flat_compile_semantics_alt
  \\ rfs [add_eval_state_ffi]
  \\ qexists_tac `SOME (OPTION_MAP (config_tuple1 )
        o v_fun_abs UNIV the_ev.config_v)`
  \\ simp [source_to_flatProofTheory.precondition_def]
  \\ goal_assum (first_assum o mp_then Any mp_tac)
  \\ goal_assum (first_assum o mp_then Any mp_tac)
  \\ qexists_tac `source_to_source$inc_compile o source_eval_init$inc_compile_decs`
  \\ simp [source_to_flatProofTheory.precondition1_def]
  (* should be done with install_conf_rel now *)
  \\ qpat_x_assum `flat_patternProof$install_conf_rel _ _ _` kall_tac
  \\ qpat_x_assum `flat_ticksProof$install_conf_rel _ _` kall_tac
  \\ conj_tac
  >- (
    (* src_orac_step_invs *)
    fs [markerTheory.Abbrev_def, source_eval_oracleProofTheory.put_oracle_def]
    \\ gvs [source_eval_oracleProofTheory.insert_gen_oracle_def]
    \\ simp_tac bool_ss [Once cake_orac_eq_I]
    \\ irule step_invs_cake_orac
    \\ simp []
    \\ simp_tac bool_ss [combinTheory.o_ASSOC]
    \\ irule_at Any EQ_REFL
    \\ simp [cake_orac_def]
    \\ rpt ((gen_tac ORELSE pairarg_tac ORELSE disch_tac) \\ fs [])
    \\ gvs []
    \\ imp_res_tac config_wf_abs_conc
    \\ simp [config_tuple1_def]
  )
  \\ conj_tac
  >- (
    fs [markerTheory.Abbrev_def]
    \\ qmatch_goalsub_abbrev_tac `cake_orac (:'a) asm_conf _ syntax _ _ `
    \\ qmatch_goalsub_abbrev_tac `state_co _ (cake_orac (:'a) _ _ syntax2 _ _)`
    \\ reverse (qsuff_tac `syntax2 = syntax`)
    >- (
      fs [markerTheory.Abbrev_def]
      \\ simp [source_eval_oracleProofTheory.put_oracle_def,
            source_eval_oracleProofTheory.insert_gen_oracle_def, source_eval_oracleProofTheory.orac_s_def]
      \\ rw [FUN_EQ_THM, cake_orac_def]
      \\ rpt (pairarg_tac \\ fs [])
      \\ rveq \\ fs []
      \\ fs [Q.ISPEC `compile_inc_progs _ _ _ _` PAIR_FST_SND_EQ]
      \\ rveq \\ fs []
      \\ simp [compile_inc_progs_src_env]
    )
    \\ rw []
    \\ simp [source_to_flatProofTheory.orac_rel_def,
        source_eval_oracleProofTheory.put_oracle_def, source_eval_oracleProofTheory.insert_gen_oracle_def]
    \\ irule_at Any EQ_REFL
    \\ imp_res_tac config_wf_abs_conc
    \\ simp [mk_flat_install_conf_def]
    \\ rw [source_to_flatProofTheory.orac_rel_inner_def]
    >- (
      simp [state_co_def, UNCURRY]
      \\ fs [cake_orac_def]
      \\ rpt (pairarg_tac \\ fs [])
      \\ rveq \\ fs []
    )
    >- (
      fs [GSYM quantHeuristicsTheory.IS_SOME_EQ_NOT_NONE, IS_SOME_EXISTS]
      \\ rpt (pairarg_tac \\ fs [])
      \\ rveq \\ fs []
      \\ simp [pure_cc_def]
      \\ DEP_REWRITE_TAC [backend_from_flat_tuple_cc_eq_compile_inc_progs]
      \\ conj_tac
      >- (
        simp [config_tuple1_def]
        \\ fs [cake_orac_def, FUN_EQ_THM, UNCURRY]
        \\ drule cake_orac_config_eqs
        \\ rveq \\ fs []
      )
      \\ simp [UNCURRY, PULL_EXISTS]
      \\ fs [source_eval_oracleProofTheory.mk_compiler_fun_from_ci_def]
      \\ rfs [opt_eval_config_wf_def, compile_inc_progs_for_eval_def]
      \\ rpt (pairarg_tac \\ fs [])
      \\ rveq \\ fs []
    )
  )
  \\ conj_tac
  >- (
    simp [source_to_flatProofTheory.src_orac_next_cfg_def]
    \\ fs [markerTheory.Abbrev_def,
        source_eval_oracleProofTheory.put_oracle_def, source_eval_oracleProofTheory.insert_gen_oracle_def]
    \\ rveq \\ fs []
    \\ simp [source_to_flatProofTheory.src_orac_next_cfg_inner_def, cake_orac_0]
    \\ imp_res_tac config_wf_abs_conc
    \\ simp [config_tuple1_def]
    \\ fs [backendTheory.compile_def, compile_tap_def, source_to_flatTheory.compile_def]
    \\ rpt (pairarg_tac \\ fs [])
    \\ imp_res_tac attach_bitmaps_SOME
    \\ fs [Q.ISPEC `compile_prog _.source_conf _` PAIR_FST_SND_EQ]
    \\ rveq \\ fs []
  )
  \\ fs [markerTheory.Abbrev_def]
  \\ simp [source_eval_oracleProofTheory.put_oracle_def,
        source_eval_oracleProofTheory.insert_gen_oracle_def,
        source_to_flatProofTheory.init_eval_state_ok_def]
  \\ fs [prim_sem_env_eq]
  \\ rveq \\ fs []
  \\ simp [source_to_flatProofTheory.init_global_env_inv_def,
        source_to_flatProofTheory.env_domain_eq_def,
        nsDomMod_Bind_empty_modules]
  \\ EVAL_TAC
  \\ rpt conj_tac
  \\ simp [SUBSET_DEF, GSPECIFICATION, EXISTS_PROD, EXTENSION,
        namespaceTheory.nsLookupMod_def, namespaceTheory.nsLookup_def]
  \\ gen_tac
  \\ Cases_on `x`
  \\ fs [namespaceTheory.nsLookup_def, namespaceTheory.nsLookupMod_def]
  \\ rpt (IF_CASES_TAC \\ fs [])
QED

Theorem source_to_flat_semantics_no_eval:
  ~ semantics$semantics_determ (s0 with ptr_eq_oracle := po) env prog Fail /\
  compile asm_conf (c : config) prog = SOME (b,bm,c') /\
  source_to_flat$compile prim_src_config
    (source_to_source$compile (source_eval_init$compile_decs prog)) = (src_c', p') /\
  THE (prim_sem_env (ffi:'ffi ffi_state)) = (s0, env) /\
  c.stack_conf.perf_calls = F ∧
  c.source_conf = prim_src_config ==>
  semantics$semantics_determ (s0 with ptr_eq_oracle := po) env prog (flatSem$semantics
    (mk_flat_install_conf
        (backend_from_flat_tuple_cc (:'a) asm_conf c)
        (cake_orac (:'a) asm_conf c' syn (SND o config_tuple1) (\ps. ps.flat_prog)))
    s0.ffi po p')
Proof
  rw []
  \\ fs [Q.ISPEC `compile prim_src_config _` PAIR_FST_SND_EQ]
  \\ rveq \\ fs []
  \\ qabbrev_tac ‘prog_co = state_co (λc (env_id,decs).
                         source_to_flat$inc_compile_prog env_id c (source_to_source$inc_compile (source_eval_init$inc_compile_decs decs)))
                (cake_orac (:'a) asm_conf c' syn
                    config_tuple1 (\ps. (ps.env_id, ps.source_prog)))’
  \\ reverse (qsuff_tac
    `flat_ticksProof$install_conf_rel
        (mk_flat_install_conf
            (pure_cc (source_to_flat$compile_flat prim_src_config.pattern_cfg)
                (backend_from_flat_tuple_cc (:'a) asm_conf c)) prog_co)
        (mk_flat_install_conf
            (pure_cc (MAP (flat_pattern$compile_dec prim_src_config.pattern_cfg))
                (backend_from_flat_tuple_cc (:'a) asm_conf c))
            (pure_co flat_ticks$remove_ticks_decs o prog_co)) ∧
     flat_patternProof$install_conf_rel
        prim_src_config.pattern_cfg
        (mk_flat_install_conf
            (pure_cc (MAP (flat_pattern$compile_dec prim_src_config.pattern_cfg))
                (backend_from_flat_tuple_cc (:'a) asm_conf c))
            (pure_co flat_ticks$remove_ticks_decs o prog_co))
        (mk_flat_install_conf (backend_from_flat_tuple_cc (:'a) asm_conf c)
            (cake_orac (:'a) asm_conf c' syn
                (SND ∘ config_tuple1) (λps. ps.flat_prog)))`
    )
  >- (
    simp [flat_ticksProofTheory.install_conf_rel_def,
          flat_patternProofTheory.install_conf_rel_def, mk_flat_install_conf_def]
    \\ conj_tac
    >- simp [FUN_EQ_THM, pure_cc_def, source_to_flatTheory.compile_flat_def]
    \\ conj_tac
    >- simp [Abbr ‘prog_co’, inc_compile_prog_oracle_no_exit]
    \\ fs [markerTheory.Abbrev_def]
    \\ drule state_co_inc_compile_has_flat_comp
    \\ simp [GSYM source_to_flat_orac_eq]
    \\ simp [FUN_EQ_THM, pure_co_def, source_to_flatTheory.compile_flat_def,
             PAIR_MAP]
  )
  \\ strip_tac
  \\ qunabbrev_tac ‘prog_co’
  \\ `env.v = nsEmpty /\ s0.eval_state = NONE /\ s0.refs = []` by
        gvs [prim_sem_env_eq, namespaceTheory.nsEmpty_def]
  \\ fs [GSYM source_eval_semProofTheory.semantics_determ_to_evalSem_NONE]
  \\ irule source_eval_init_semantics_determ_intro
  \\ simp []
  \\ qexists_tac ‘ARB’
  \\ simp [source_eval_initProofTheory.init_factor_st_def]
  \\ strip_tac
  \\ irule source_to_source_semantics_determ_intro
  \\ simp []
  \\ qexists_tac ‘ARB’
  \\ simp [source_adjust_decsProofTheory.decs_factor_st_def,
           source_adjust_decsProofTheory.decs_factor_es_def]
  \\ strip_tac
  \\ irule flat_compile_semantics_alt
  \\ simp []
  \\ qpat_x_assum `env.v = _` kall_tac
  \\ qexists_tac `NONE`
  \\ simp [source_to_flatProofTheory.precondition_def]
  \\ goal_assum (first_assum o mp_then Any mp_tac)
  \\ goal_assum (first_assum o mp_then Any mp_tac)
  \\ simp [source_to_flatProofTheory.precondition1_def]
  \\ fs [prim_sem_env_eq]
  \\ rveq \\ fs []
  \\ qexists_tac `I`
  \\ simp [source_to_flatProofTheory.init_global_env_inv_def,
        source_to_flatProofTheory.env_domain_eq_def,
        nsDomMod_Bind_empty_modules]
  \\ EVAL_TAC
  \\ rpt conj_tac
  \\ simp [SUBSET_DEF, GSPECIFICATION, EXISTS_PROD,
        namespaceTheory.nsLookupMod_def]
  \\ gen_tac
  \\ Cases_on `x`
  \\ fs [namespaceTheory.nsLookup_def, namespaceTheory.nsLookupMod_def]
  \\ rpt (IF_CASES_TAC \\ fs [])
QED

Theorem flat_semantics:
  let co = cake_orac (:'a) asm_conf c' syn (SND o config_tuple1) (\ps. ps.flat_prog) in
  let f_inst = mk_flat_install_conf
        (pure_cc flat_to_clos$inc_compile_decs cc)
        co in
  flatSem$semantics f_inst ffi pe ds <> Fail /\
  0 < cconf.max_app /\ flatProps$no_Mat_decs ds ==>
  closSem$semantics ffi cconf.max_app FEMPTY
    (pure_co flat_to_clos$inc_compile_decs o co) cc pe (compile_prog ds) =
  flatSem$semantics f_inst ffi pe ds
Proof
  rw []
  \\ irule flat_to_closProofTheory.compile_semantics
  \\ simp [flat_to_closProofTheory.install_config_rel_def, mk_flat_install_conf_def]
  \\ simp [GSYM cake_orac_eqs, SND_state_co, UNCURRY]
  \\ simp [source_to_flatProofTheory.inc_compile_no_Mat]
QED

Theorem compile_lab_IMP_mmio_pcs_min_index:
  compile_lab asm_conf c sec_list = SOME (bytes,c') /\
  OPTION_ALL (EVERY $ \x. ∃s. x = ExtCall s) c.ffi_names ==>
  ?ffi_names. c'.ffi_names = SOME ffi_names /\
    ?x. mmio_pcs_min_index ffi_names = SOME x
Proof
  rw[lab_to_targetTheory.compile_lab_def, lab_to_targetTheory.assemble_def] >> rpt (pairarg_tac >> gvs[])
  >> gvs[AllCaseEqs()] >> rpt (pairarg_tac >> gvs[])
  >> drule get_shmem_info_MappedRead_or_MappedWrite >> strip_tac >> gvs[]
  >> irule_at Any mmio_pcs_min_index_APPEND_thm
  >> gvs[GSYM Sh_not_Ext]
  >> metis_tac[find_ffi_names_EVERY, EVERY_DEF]
QED

Theorem compile_lab_no_share_mem_IMP_mmio_pcs_min_index:
  compile_lab asm_conf c sec_list = SOME (bytes,c') /\
  no_share_mem_inst sec_list /\
  OPTION_ALL (EVERY $ \x. ∃s. x = ExtCall s) c.ffi_names ==>
  ?ffi_names. c'.ffi_names = SOME ffi_names /\
  mmio_pcs_min_index ffi_names = SOME $ LENGTH ffi_names
Proof
  rw[lab_to_targetTheory.compile_lab_def, lab_to_targetTheory.assemble_def] >> rpt (pairarg_tac >> gvs[])
  >> gvs[AllCaseEqs()] >> rpt (pairarg_tac >> gvs[])
  >> drule_all no_share_mem_IMP_get_shmem_info
  >> disch_then (qspec_then `c.pos` assume_tac) >> gvs[]
  >> irule $ SRULE[] $ Q.SPEC ‘[]’ $ GEN_ALL mmio_pcs_min_index_APPEND_thm
  >> metis_tac[find_ffi_names_EVERY, EVERY_DEF]
QED

Theorem flat_to_data_semantics:
  compile (asm_conf:asm_config) (c:config) prog = SOME (bytes,bitmaps,c') ∧
  THE (prim_sem_env (ffi:'ffi ffi_state)) = (s0,env) ∧
  source_to_flat$compile prim_src_config
    (source_to_source$compile (source_eval_init$compile_decs prog)) = (src_c',p') ∧
  ¬evalSem$semantics_determ s env prog Fail ∧
  evalSem$semantics_determ s env prog
    (flatSem$semantics
       (mk_flat_install_conf (backend_from_flat_tuple_cc (:'a) asm_conf c)
          (cake_orac (:'a) asm_conf c' syn (SND ∘ config_tuple1) (λps. ps.flat_prog)))
       s0.ffi po p') ∧
  backend_config_ok asm_conf c ⇒
  evalSem$semantics_determ s env prog =
  {dataSem$semantics ffi (fromAList (SND (to_data c prog)))
     (cake_orac (:'a) asm_conf c' syn (SND ∘ SND ∘ SND ∘ SND ∘ SND ∘ config_tuple2)
        (λps. ps.data_prog))
     (backend_from_data_tuple_cc (:'a) asm_conf c) po c.data_conf.arch_width dataProps$zero_limits LN
     InitGlobals_location}
Proof
  strip_tac
  \\ fs [backend_config_ok_def]
  \\ qpat_x_assum `compile _ _ _ = SOME _`
       (fn t => mp_tac t \\ srw_tac[][compile_eq_from_source,from_source_def] \\ assume_tac t)
  \\ fs []
  \\ rpt (pairarg_tac \\ fs [])
  \\ fs [primSemEnvTheory.prim_sem_env_eq]
  \\ qpat_x_assum `_ = s0` (assume_tac o Abbrev_intro o SYM)
  \\ qpat_x_assum `_ = env` (assume_tac o Abbrev_intro o SYM)
  \\ fs []
  \\ qhdtm_x_assum `from_flat` mp_tac
  \\ srw_tac[][from_flat_def]
  \\ pop_assum mp_tac \\ BasicProvers.LET_ELIM_TAC
  \\ qmatch_assum_abbrev_tac `evalSem$semantics_determ s env prog sem2`
  \\ `sem2 ≠ Fail` by metis_tac []
  \\ `evalSem$semantics_determ s env prog = {sem2}` by
    (simp [EXTENSION,IN_DEF]
     \\ metis_tac [evalSemPropsTheory.semantics_determ_deterministic])
  \\ qunabbrev_tac `sem2`
  \\ fs [backend_from_flat_tuple_cc_def]
  \\ drule_then drule (SIMP_RULE bool_ss [LET_DEF] flat_semantics)
  \\ impl_tac >- (
    fs [PAIR_FST_SND_EQ]
    \\ rw []
    \\ simp [compile_no_Mat]
  )
  \\ disch_then (strip_assume_tac o SYM)
  \\ qhdtm_x_assum `from_clos` mp_tac
  \\ srw_tac[][from_clos_def]
  \\ pop_assum mp_tac \\ BasicProvers.LET_ELIM_TAC
  \\ simp [flatSemTheory.initial_state_def]
  \\ qmatch_goalsub_abbrev_tac `closSem$semantics _ _ _ co3 cc3 _ e3`
  \\ qmatch_asmsub_abbrev_tac `clos_to_bvlProof$compile_common_inc cf (pure_cc (clos_to_bvl$compile_inc _) cc)`
  \\ Q.ISPECL_THEN [`co3`,`cc`,`e3`,`ffi`,`cf`,`po`] mp_tac
       (Q.GENL [`co`,`cc`,`es`,`ffi`,`c`,`pe`,`c'`,`prog`] clos_to_bvlProofTheory.compile_semantics)
  \\ simp []
  \\ qunabbrev_tac `co3`
  \\ qunabbrev_tac `cf`
  \\ DEP_REWRITE_TAC (map GEN_ALL (CONJUNCTS cake_orac_eqs))
  \\ rpt (conj_tac >- (asm_exists_tac \\ simp [] \\ NO_TAC))
  \\ impl_keep_tac >- (
    rpt (qsubpat_x_assum kall_tac `patSem$semantics []`)
    \\ conj_tac
    >- (
      fs [flatSemTheory.initial_state_def, Abbr `s0`, cake_orac_eqs]
    )
    \\ drule_then irule cake_orac_clos_syntax_oracle_ok
    \\ unabbrev_all_tac
    \\ simp [to_clos_def, to_flat_def]
    \\ EVERY (map imp_res_tac from_EXS)
    \\ rveq \\ fs []
    \\ simp [clos_to_bvlTheory.config_component_equality]
  )
  \\ disch_then (strip_assume_tac o SYM) \\ fs []
  \\ qhdtm_x_assum `from_bvl` mp_tac
  \\ simp [from_bvl_def]
  \\ pairarg_tac \\ fs [] \\ strip_tac
  \\ fs [from_bvi_def]
  \\ `s0.ffi = ffi` by simp [Abbr `s0`] \\ pop_assum SUBST_ALL_TAC \\ fs []
  \\ qmatch_goalsub_abbrev_tac `bvlSem$semantics _ _ co cc`
  \\ Q.ISPEC_THEN `co` (drule o GEN_ALL) (Q.GEN `co` bvl_to_bvi_compile_semantics2)
  \\ disch_then (qspec_then `ffi` mp_tac o
       CONV_RULE (RESORT_FORALL_CONV (sort_vars ["ffi0","co","cc","pe"])))
  \\ qunabbrev_tac `cc`
  \\ qmatch_goalsub_abbrev_tac `bvlSem$semantics _ _ co (full_cc _ cc) _`
  \\ disch_then (qspecl_then [`co`,`cc`,`po`] mp_tac)
  \\ qpat_x_assum `Abbrev (_ = c with <|source_conf := _; clos_conf := _|>)`
       (fn th => fs [REWRITE_RULE [markerTheory.Abbrev_def] th])
  \\ impl_tac >- (
    rpt (qsubpat_x_assum kall_tac `bvlSem$semantics`)
    \\ simp [Abbr `co`]
    \\ simp [cake_orac_0, config_tuple2_def]
    \\ simp [Once CONJ_COMM] \\ simp [Once $ GSYM CONJ_ASSOC]
    \\ CONJ_TAC >- (
      irule_at Any cake_orac_bvl_ALL_DISTINCT
      \\ first_x_assum $ irule_at Any
    )
    \\ unabbrev_all_tac
    \\ imp_res_tac clos_to_bvlProofTheory.compile_all_distinct_locs
    \\ drule_then (fn t => simp [t]) is_state_oracle_tailrec_cake_orac
    \\ drule_then (fn t => simp [t]) is_state_oracle_tmc_cake_orac
    \\ EVERY (map imp_res_tac from_EXS)
    \\ fs []
  )
  \\ simp [Abbr `co`]
  \\ drule_then (fn t => simp [t]) bvl_to_bvi_orac_eq
  \\ disch_then (qspec_then `c.data_conf.arch_width` (strip_assume_tac o SYM))
  \\ fs []
  \\ qunabbrev_tac `cc`
  \\ rpt (qsubpat_x_assum kall_tac `patSem$semantics`)
  \\ (bvi_to_dataProofTheory.compile_prog_semantics
      |> SIMP_RULE std_ss [GSYM backendPropsTheory.pure_cc_def |> SIMP_RULE std_ss [LET_THM]]
      |> REWRITE_RULE [GSYM pure_co_def] |> Q.GEN ‘lim’
      |> drule)
  \\ disch_then (qspecl_then [`ARB`,`dataProps$zero_limits`] mp_tac)
  \\ once_rewrite_tac [dataPropsTheory.semantics_zero_limits]
  \\ disch_then (strip_assume_tac o SYM) \\ fs []
  \\ qmatch_asmsub_rename_tac `bvl_to_bvi_compile _ _ _ = (start,_,_,_,_,_,_)`
  \\ qmatch_goalsub_rename_tac `fromAList (bvi_to_data_compile_prog bvi_code)`
  \\ `start = InitGlobals_location` by
    (fs [bvl_to_bviTheory.compile_def, bvl_to_bviTheory.compile_prog_def]
     \\ rpt (pairarg_tac \\ fs []))
  \\ `SND (to_data c prog) = bvi_to_data_compile_prog bvi_code` by
    fs [to_data_def, to_bvi_def, to_bvl_def, to_clos_def, to_flat_def]
  \\ simp [simple_orac_eqs]
QED

(* the syntax oracle reaches the initial word state only through its compile
   oracle: neither make_init reads the oracle of the state it is built from *)
Theorem word_init_compile_oracle[local]:
  word_to_stackProof$make_init ac kk
    (FST (stack_to_labProof$full_make_init aw sc dc mh sp off bm scode
            (lab_to_targetProof$make_init mconf ffi tst mm dmn sdmn ms lcode lcmp
               cbpos cbsp lo) srg dsp so))
    wcode wo pe =
  word_to_stackProof$make_init ac kk
    (FST (stack_to_labProof$full_make_init aw sc dc mh sp off bm scode
            (lab_to_targetProof$make_init mconf ffi tst mm dmn sdmn ms lcode lcmp
               cbpos cbsp lo') srg dsp so'))
    wcode wo' pe with compile_oracle := wo
Proof
  `lab_to_targetProof$make_init mconf ffi tst mm dmn sdmn ms lcode lcmp cbpos cbsp lo =
   lab_to_targetProof$make_init mconf ffi tst mm dmn sdmn ms lcode lcmp cbpos cbsp lo' with
     compile_oracle := lo` by
     MATCH_ACCEPT_TAC lab_to_targetProofTheory.make_init_compile_oracle
  \\ pop_assum (fn th => rewrite_tac [th])
  \\ rewrite_tac [stack_to_labProofTheory.full_make_init_lab_oracle]
  \\ irule word_to_stackProofTheory.make_init_oracle_cong
  \\ qexists_tac `so`
  \\ MATCH_ACCEPT_TAC stack_to_labProofTheory.full_make_init_compile_oracle
QED

Theorem lab_make_init_compile[local,simp]:
  (lab_to_targetProof$make_init a b c d e f g h i j k l).compile = i
Proof
  simp[lab_to_targetProofTheory.make_init_def]
QED

Theorem lab_make_init_ffi[local,simp]:
  (lab_to_targetProof$make_init a b c d e f g h i j k l).ffi = b
Proof
  simp[lab_to_targetProofTheory.make_init_def]
QED

Theorem IMP_init_state_ok_any[local]:
  4 < kkk /\
  (bitmaps:'a word list) = 4w::t ∧
  good_dimindex (:α) /\ isa_bits ac = dimindex (:'a) /\
  (∀n.
    (λ((bm0,cfg),progs).
     EVERY
       (wordConvs$post_alloc_conventions (isa_bits ac) kkk ∘ FST ∘ SND ∘ SND) progs ∧
     EVERY (wordConvs$flat_exp_conventions ∘ FST ∘ SND ∘ SND) progs ∧
     EVERY ((λy. raise_stub_location ≠ y) ∘ FST) progs ∧
     EVERY ((λy. store_consts_stub_location ≠ y) ∘ FST) progs ∧
     (n = 0 ⇒ bm0 = LENGTH bitmaps)) (word_oracle n)) ∧
  stack_oracle =
  (λn.
   (λ((bm0,cfg),progs).
      (λ(progs,fs,bm). (cfg,progs,MAP n2w (append (FST bm))))
        (compile_word_to_stack
           ac F kkk progs
           (Nil, bm0))) (word_oracle n)) ∧
    (stack_to_labProof$full_make_init aw scc dc max_heap stk stoff bitmaps p6 lab_st save_regs data_sp stack_oracle = (fmis,SOME xxx))
    ==>
    word_to_stackProof$init_state_ok ac kkk fmis word_oracle
Proof
  strip_tac \\ reverse (Cases_on `dc.malloc_heap`)
  >- (drule_all IMP_init_state_ok \\ simp [])
  \\ drule_all IMP_init_state_malloc_ok \\ simp []
QED

(* the main correctness theorem: the compiler is proved correct with
   respect to evalSem *)
Theorem compile_correct_evalSem:
  compile (asm_conf:asm_config) (c:config) prog = SOME (bytes,bitmaps,c') ⇒
   let (s0,env) = THE (prim_sem_env (ffi:'ffi ffi_state)) in
   let s = source_eval_semProof$to_evalSem (OPTION_MAP mk_init_eval_state ev) s0 in
   ¬evalSem$semantics s env prog Fail ∧
   backend_config_ok asm_conf c ∧ lab_to_targetProof$mc_conf_ok (mc:('a,'b,'c) machine_config) ∧ mc_init_ok asm_conf c mc ∧
   opt_eval_config_wf (:'a) asm_conf c' ev ∧
   installed bytes cbspace bitmaps data_sp c'.lab_conf.ffi_names (heap_regs c.stack_conf.reg_names) mc
      c'.lab_conf.shmem_extra ms ⇒
   ∃po.
     machine_sem (mc:(α,β,γ) machine_config) ffi ms ⊆
       extend_with_resource_limit'
         (is_safe_for_space (:'a) ffi po asm_conf c prog (read_limits asm_conf c mc ms))
         (evalSem$semantics_determ (s with ptr_eq_oracle := po) env prog)
Proof
  disch_then (fn t => mp_tac t >>
    srw_tac[][compile_eq_from_source,from_source_def,
        backend_config_ok_def,heap_regs_def,
        evalSemTheory.semantics_def] >>
    assume_tac t) >>
  `asm_conf = mc.target.config` by fs[mc_init_ok_def] >>
  `isa_bits mc.target.config = dimindex (:'a)` by fs[mc_init_ok_def] >>
  `c'.lab_conf.ffi_names = SOME mc.ffi_names` by fs[targetSemTheory.installed_def] >>
  fs [] >>
  rpt (pairarg_tac >> fs []) >>
  fs [Abbr `s`] >>
  qmatch_asmsub_rename_tac `source_to_flat$compile prim_src_config _ = (src_conf1,flat_code)` >>
  qabbrev_tac `Syn = λpo. source_eval_oracleProof$syn_of (eval_ci (THE ev))
        (source_eval_semProof$to_evalSem (OPTION_MAP mk_init_eval_state ev) (s0 with ptr_eq_oracle := po))
        env (source_to_source$compile (source_eval_init$compile_decs prog))` >>
  `∀po po' i. (∀j. j ≤ i ⇒ po j = po' j) ⇒ Syn po i = Syn po' i` by
    (simp [Abbr `Syn`]
     \\ rpt strip_tac
     \\ `source_eval_oracleProof$get_oracle (eval_ci (THE ev))
           (source_eval_semProof$to_evalSem (OPTION_MAP mk_init_eval_state ev) (s0 with ptr_eq_oracle := po))
           env (source_to_source$compile (source_eval_init$compile_decs prog)) i =
         source_eval_oracleProof$get_oracle (eval_ci (THE ev))
           (source_eval_semProof$to_evalSem (OPTION_MAP mk_init_eval_state ev) (s0 with ptr_eq_oracle := po'))
           env (source_to_source$compile (source_eval_init$compile_decs prog)) i` by
          (rewrite_tac [to_evalSem_ptr_eq_oracle]
           \\ irule source_eval_oracleProofTheory.get_oracle_ptr_eq_prefix \\ simp [])
     \\ simp [source_eval_oracleProofTheory.syn_of_def]) >>
  `∀po.
     evalSem$semantics_determ
       (source_eval_semProof$to_evalSem (OPTION_MAP mk_init_eval_state ev) (s0 with ptr_eq_oracle := po))
       env prog
       (flatSem$semantics
          (mk_flat_install_conf (backend_from_flat_tuple_cc (:'a) mc.target.config c)
             (cake_orac (:'a) mc.target.config c' (Syn po) (SND ∘ config_tuple1)
                (λps. ps.flat_prog))) s0.ffi po flat_code)` by
    (simp [Abbr `Syn`]
     \\ gen_tac
     \\ irule source_eval_to_flat_semantics
     \\ simp []
     \\ asm_exists_tac \\ simp [])
  \\ `∀po. evalSem$semantics_determ
          (source_eval_semProof$to_evalSem (OPTION_MAP mk_init_eval_state ev) (s0 with ptr_eq_oracle := po))
          env prog =
        {dataSem$semantics ffi (fromAList (SND (to_data c prog)))
           (cake_orac (:'a) mc.target.config c' (Syn po)
              (SND ∘ SND ∘ SND ∘ SND ∘ SND ∘ config_tuple2) (λps. ps.data_prog))
           (backend_from_data_tuple_cc (:'a) mc.target.config c) po c.data_conf.arch_width dataProps$zero_limits LN
           InitGlobals_location}` by
    (gen_tac \\ irule flat_to_data_semantics
     \\ simp [backend_config_ok_def])
  \\ `∀po. dataSem$semantics ffi (fromAList (SND (to_data c prog)))
           (cake_orac (:'a) mc.target.config c' (Syn po)
              (SND ∘ SND ∘ SND ∘ SND ∘ SND ∘ config_tuple2) (λps. ps.data_prog))
           (backend_from_data_tuple_cc (:'a) mc.target.config c) po c.data_conf.arch_width dataProps$zero_limits LN
           InitGlobals_location ≠ Fail` by
    (gen_tac
     \\ qpat_x_assum `∀po. ¬evalSem$semantics_determ _ _ _ Fail` (qspec_then `po` mp_tac)
     \\ qpat_x_assum `∀po. evalSem$semantics_determ _ _ _ = _` (qspec_then `po` (fn th => rewrite_tac [th]))
     \\ metis_tac [IN_DEF, IN_SING])
  \\ fs [primSemEnvTheory.prim_sem_env_eq]
  \\ qpat_x_assum `_ = s0` (assume_tac o Abbrev_intro o SYM)
  \\ qpat_x_assum `_ = env` (assume_tac o Abbrev_intro o SYM)
  \\ fs []
  \\ qhdtm_x_assum `from_flat` mp_tac
  \\ srw_tac[][from_flat_def]
  \\ pop_assum mp_tac \\ BasicProvers.LET_ELIM_TAC
  \\ qhdtm_x_assum `from_clos` mp_tac
  \\ srw_tac[][from_clos_def]
  \\ pop_assum mp_tac \\ BasicProvers.LET_ELIM_TAC
  \\ qhdtm_x_assum `from_bvl` mp_tac
  \\ simp [from_bvl_def]
  \\ pairarg_tac \\ fs [] \\ strip_tac
  \\ fs [from_bvi_def]
  \\ `s0.ffi = ffi` by simp [Abbr `s0`] \\ pop_assum SUBST_ALL_TAC \\ fs []
  \\ qpat_x_assum `Abbrev (_ = c with <|source_conf := _; clos_conf := _|>)`
       (fn th => fs [REWRITE_RULE [markerTheory.Abbrev_def] th])
  \\ qmatch_assum_abbrev_tac `from_data _ c4 p4 = _`
  \\ qhdtm_x_assum `from_data` mp_tac
  \\ simp [from_data_def]
  \\ pairarg_tac \\ fs []
  \\ strip_tac
  \\ rename1`compile _ _ _ p4 = (col,p5)` \\

  qhdtm_x_assum`from_word`mp_tac \\
  simp[from_word_def] \\ pairarg_tac \\ fs[] \\ strip_tac \\

  qmatch_assum_rename_tac`compile _ _ p5 = (bm,c6,_,p6)` \\
  fs[from_stack_def,from_lab_def] \\

  qmatch_assum_abbrev_tac`_ _ (compile _ c4.lab_conf p7) = SOME (bytes,bitmaps,c')`
  \\ drule attach_bitmaps_SOME
  \\ disch_tac \\ fs []
  \\ fs [attach_bitmaps_def] \\ rveq \\ fs []
  \\ fs [targetSemTheory.installed_def, GSYM MAP_MAP_o]
  \\ qmatch_assum_abbrev_tac `good_init_state mc ms bytes cbspace tar_st m dm sdm`
  \\ qpat_x_assum `Abbrev(p7 = _)` mp_tac
  \\ qmatch_goalsub_abbrev_tac `compile _ _ _ _ stk stoff`
  \\ strip_tac
  \\ qabbrev_tac `kkk = stk - 2` >>
  qabbrev_tac `c4_data_conf =
  (c4.data_conf with
     <| has_fp_ops := (1 < mc.target.config.fp_reg_count);
        has_fp_tern := (mc.target.config.ISA = ARMv7 /\ 2 < mc.target.config.fp_reg_count) |>)`
  \\ qmatch_asmsub_abbrev_tac `compile mc.target.config c prog = SOME (bytes,bitmaps,cnf)`
  \\ qabbrev_tac `wst = λs. word_to_stackProof$make_init mc.target.config kkk
       (FST (stack_to_labProof$full_make_init (arch_wordsize mc.target.config.ISA) c4.stack_conf c4.data_conf
               (2 * max_heap_limit (dimindex (:'a)) c4_data_conf - 1) stk stoff (MAP n2w bitmaps) p6
               (lab_to_targetProof$make_init mc ffi tar_st m (dm ∩ byte_aligned)
                  (sdm ∩ byte_aligned) ms p7 (lab_to_target$compile mc.target.config)
                  (mc.target.get_pc ms + n2w (LENGTH bytes)) cbspace
                  (cake_orac (:'a) mc.target.config cnf s
                     (SND ∘ SND ∘ SND ∘ SND ∘ SND ∘ SND ∘ config_tuple2)
                     (λps. ps.lab_prog)))
               (set mc.callee_saved_regs) data_sp
               (cake_orac (:'a) mc.target.config cnf s
                  (SND ∘ SND ∘ SND ∘ SND ∘ SND ∘ SND ∘ config_tuple2)
                  (λps. (ps.stack_prog, (MAP n2w ps.cur_bm:'a word list))))))
       (fromAList p5)
       (cake_orac (:'a) mc.target.config cnf s
          (SND ∘ SND ∘ SND ∘ SND ∘ SND ∘ config_tuple2) (λps. ps.word_prog))
       (data_to_word_memoryProof$word_ptr_eq c4_data_conf)`
  \\ sg `∃po.
        ∀k. ∃rest.
          wordSem$evaluate (wordLang$Call NONE (SOME InitGlobals_location) [0] NONE,
            wst (Syn po) with <|clock := k; ptr_eq_oracle := SOME po|>) =
          (I ## (λt. t with ptr_eq_oracle := SOME rest))
            (wordSem$evaluate (wordLang$Call NONE (SOME InitGlobals_location) [0] NONE,
               wst (Syn po) with clock := k))`
  >- (
    qexists_tac `wordProps$ptr_eq_fix Syn wst InitGlobals_location`
    \\ irule wordPropsTheory.ptr_eq_fix_thm
    \\ conj_tac >- simp []
    \\ qexists_tac `λs. cake_orac (:'a) mc.target.config cnf s
          (SND ∘ SND ∘ SND ∘ SND ∘ SND ∘ config_tuple2) (λps. ps.word_prog)`
    \\ qexists_tac `wst (K ((0,0),[]))`
    \\ rpt conj_tac
    >- simp [Abbr `wst`, word_to_stackProofTheory.make_init_def,
             data_to_word_memoryProofTheory.word_ptr_eq_def]
    >- (rpt strip_tac \\ BETA_TAC \\ irule cake_configs_prefix \\ simp [])
    >- (rpt strip_tac \\ BETA_TAC \\ irule cake_orac_prefix \\ simp [])
    >- (simp [Abbr `wst`] \\ gen_tac \\ MATCH_ACCEPT_TAC word_init_compile_oracle)
    \\ simp [Abbr `wst`, word_to_stackProofTheory.make_init_def])
  \\ qabbrev_tac `data_oracle = cake_orac (:'a) mc.target.config cnf (Syn po)
        (SND ∘ SND ∘ SND ∘ SND ∘ SND ∘ config_tuple2) (λps. ps.data_prog)`
  \\ qabbrev_tac `word_oracle = cake_orac (:'a) mc.target.config cnf (Syn po)
        (SND ∘ SND ∘ SND ∘ SND ∘ SND ∘ config_tuple2) (λps. ps.word_prog)`
  \\ qabbrev_tac `stack_oracle = cake_orac (:'a) mc.target.config cnf (Syn po)
        (SND ∘ SND ∘ SND ∘ SND ∘ SND ∘ SND ∘ config_tuple2) (λps. (ps.stack_prog, (MAP n2w ps.cur_bm:'a word list)))`
  \\ qabbrev_tac `lab_oracle = cake_orac (:'a) mc.target.config cnf (Syn po)
        (SND ∘ SND ∘ SND ∘ SND ∘ SND ∘ SND ∘ config_tuple2) (λps. ps.lab_prog)`
  \\ qunabbrev_tac `cnf`
  \\ qabbrev_tac`lab_st:('a,lab_to_target$config,'ffi,inst,asm_cond) labSem$state =
      (lab_to_targetProof$make_init
      mc ffi tar_st m (dm ∩ byte_aligned) (sdm ∩ byte_aligned) ms p7 (lab_to_target$compile mc.target.config)
       (mc.target.get_pc ms + n2w (LENGTH bytes)) cbspace lab_oracle)`

  \\ qabbrev_tac`stack_st_opt =
    stack_to_labProof$full_make_init (arch_wordsize mc.target.config.ISA)
      c4.stack_conf
      c4.data_conf
      (2 * max_heap_limit (dimindex (:'a)) c4_data_conf - 1)
      stk
      stoff
      (MAP n2w bitmaps)
      p6
      lab_st
      (set mc.callee_saved_regs)
      data_sp
      stack_oracle` >>
  qabbrev_tac`stack_st = FST stack_st_opt` >>
  qabbrev_tac`word_st = word_to_stackProof$make_init mc.target.config kkk stack_st (fromAList p5) word_oracle (data_to_word_memoryProof$word_ptr_eq c4_data_conf)` >>

  `∀k. ∃rest.
     wordSem$evaluate (wordLang$Call NONE (SOME InitGlobals_location) [0] NONE,
       word_st with <|clock := k; ptr_eq_oracle := SOME po|>) =
     (I ## (λt. t with ptr_eq_oracle := SOME rest))
       (wordSem$evaluate (wordLang$Call NONE (SOME InitGlobals_location) [0] NONE,
          word_st with clock := k))` by
    (`wst (Syn po) = word_st` by
       simp [Abbr `wst`, Abbr `word_st`, Abbr `stack_st`, Abbr `stack_st_opt`,
             Abbr `lab_st`, Abbr `word_oracle`, Abbr `stack_oracle`, Abbr `lab_oracle`]
     \\ fs []) >>

  rewrite_tac [is_safe_for_space_def] \\
  `SND(to_data c prog) = p4 /\ SND(to_word mc.target.config c prog) = p5` by
    fs[to_word_def,to_data_def,to_bvi_def,to_bvl_def,to_clos_def,to_flat_def] \\
  pop_assum (fn th => rewrite_tac [th]) \\
  pop_assum (fn th => rewrite_tac [th,LET_THM] \\ RULE_ASSUM_TAC (REWRITE_RULE [th])) \\
  simp_tac std_ss [] \\

  suspend "data_word"
QED

Resume compile_correct_evalSem[data_word]:
  `arch_width_bits c.data_conf.arch_width = dimindex (:'a)` by
    fs[data_to_wordTheory.conf_ok_def]
  \\ (data_to_wordProofTheory.compile_semantics
   |> GEN_ALL
   |> SIMP_RULE (srw_ss()) [markerTheory.Abbrev_def]
   |> CONV_RULE(RESORT_FORALL_CONV(sort_vars["t","co","po","x1","start","prog","c"]))
   |> Q.ISPECL_THEN [`word_st`,`data_oracle`,`po`]
    mp_tac)

  \\ qhdtm_x_assum`data_to_word$compile`mp_tac
  \\ (data_to_word_compile_conventions
     |> Q.GENL[`data_conf`,`wc`,`ac`,`prog`]
     |> C specl_compile_args_of_then mp_tac)
  \\ impl_tac >- fs[mc_conf_ok_def]
  \\ strip_tac \\ fs[]
  \\ (data_to_word_compile_lab_pres
     |> Q.GENL[`data_conf`,`word_conf`,`asm_conf`,`prog`]
     |> C specl_compile_args_of_then mp_tac)
  \\ ntac 2 strip_tac
  \\ FULL_SIMP_TAC std_ss [Once LET_THM]>>
  imp_res_tac (word_to_stack_compile_lab_pres |> INST_TYPE [beta|->alpha])>>
  pop_assum (qspec_then`mc.target.config` assume_tac)>>fs[]>>
  rfs[]>>
  (word_to_stack_stack_asm_convs |> GEN_ALL |> Q.SPECL_THEN[`p5`,`mc.target.config`] mp_tac)>>
  impl_tac >- (
    fs[Abbr`c4`,EVERY_MEM,FORALL_PROD,data_to_wordTheory.conf_ok_def]>>
     unabbrev_all_tac \\ fs[] >>
    rpt gen_tac>>
    strip_tac >>
    rpt (first_x_assum drule)>>
    simp[]>>
    metis_tac[]
  )
  \\ strip_tac>>
  qmatch_asmsub_abbrev_tac`word_to_stack$compile _ perf_flag _ = _`>>
  `perf_flag = F` by simp[Abbr`perf_flag`, Abbr`c4`, backend_config_ok_def]>>
  gvs[]>>
  drule (word_to_stack_stack_convs|> GEN_ALL)>>
  simp[]>>
  impl_tac >- (
    fs[backend_config_ok_def,Abbr`c4`]>>
    unabbrev_all_tac >>
    fs[EVERY_MEM,FORALL_PROD,MEM_MAP,EXISTS_PROD]>>
    fs[PULL_EXISTS]>>
    metis_tac[]
  )
  \\ strip_tac>>
  fs[data_to_wordTheory.compile_def]
  \\ qmatch_assum_abbrev_tac`compile _ _ t_code = (_,p5)`
  \\ drule (GEN_ALL compile_distinct_names)
  \\ fs[bvl_to_bviTheory.compile_def]
  \\ pairarg_tac \\ fs[]
  \\ pairarg_tac \\ fs[]
  \\ pairarg_tac \\ fs[]
  \\ pairarg_tac \\ fs[]
  \\ pairarg_tac \\ fs[]
  \\ rveq
  \\ drule clos_to_bvlProofTheory.compile_all_distinct_locs
  \\ strip_tac
  \\ disch_then(qspec_then`0`mp_tac) \\ simp[] \\ strip_tac
  \\ `stubs_md c4.data_conf = stubs_md c4_data_conf`
    by simp[data_to_wordTheory.stubs_md_def,Abbr`c4_data_conf`]
  \\ qmatch_assum_rename_tac`bvi_tmc_compile_prog _ _ _ = (_,p3)`
  (* bvi_inline runs after bvi_tmc and preserves names *)
  \\ qpat_assum `bvi_inline$compile_prog _ = _`
       (strip_assume_tac o REWRITE_RULE [bvi_inlineTheory.compile_prog_def])
  \\ imp_res_tac bvi_inlineProofTheory.compile_inc_MAP_FST
  \\ `MAP FST p4 = MAP FST p3`
    by metis_tac[bvi_to_dataProofTheory.MAP_FST_compile_prog]
  \\ `data_to_word_gcProof$code_rel c4_data_conf (fromAList p4) (fromAList t_code)`
  by (
    simp[data_to_word_gcProofTheory.code_rel_def] \\
    simp[Abbr`t_code`,lookup_fromAList,ALOOKUP_APPEND,EVERY_MEM,FORALL_PROD] \\
    conj_tac>-
      (fs[domain_fromAList]>>
      simp[Once UNION_COMM,SimpRHS]>>
      AP_TERM_TAC>>
      simp[data_to_wordTheory.compile_part_def,FST_triple,MAP_MAP_o,o_DEF,UNCURRY,ETA_AX])>>
    conj_tac >- (
      rw[] \\
      metadata_drule(ONCE_REWRITE_RULE[CONJ_COMM] ALOOKUP_ALL_DISTINCT_MEM) \\
      impl_tac >-
        simp[data_to_wordTheory.stubs_md_def,MAP_MAP_o,o_DEF,UNCURRY,ETA_AX,
             ALL_DISTINCT_MAP_FST_stubs] \\ simp[] ) \\
    rw[] \\
    reverse CASE_TAC >- (
      imp_res_tac ALOOKUP_MEM \\
      fs[data_to_wordTheory.stubs_md_def,MEM_MAP,EXISTS_PROD] \\
      qpat_x_assum`MAP FST p4 = _`(assume_tac o SYM) \\ fs[] \\
      fs[EVERY_MEM,EVERY_MAP,FORALL_PROD] \\
      res_tac \\
      imp_res_tac(SIMP_RULE(std_ss)[MEM_MAP,Once EXISTS_PROD,PULL_EXISTS]MAP_FST_stubs_bound) \\
      fs[] ) \\
    match_mp_tac ALOOKUP_ALL_DISTINCT_MEM \\
    simp[MAP_MAP_o,o_DEF,UNCURRY,ETA_AX,data_to_wordTheory.compile_part_def,
         FST_triple,MEM_MAP,EXISTS_PROD] \\
    metis_tac[ALOOKUP_MEM] ) \\
  `word_to_wordProof$code_rel_ext (dimindex (:'a)) (fromAList t_code) (fromAList p5)` by metis_tac[word_to_wordProofTheory.code_rel_ext_word_to_word] \\
  (* syntactic properties from stack_to_lab *)
  `asm_insts_ok mc.target.config p7` by (
    fs[Abbr`p7`,Abbr`stoff`,Abbr`stk`]>>
    match_mp_tac stack_to_lab_compile_asm_insts_ok>>
    fs[stackPropsTheory.reg_name_def,Abbr`c4`,mc_conf_ok_def]>>
    unabbrev_all_tac >>
    fs[EVERY_MEM,MEM_MAP,PULL_EXISTS,FORALL_PROD]>>rfs[]>>
    `-8 ≤ (0:int) ∧ (0:int) ≤ 8` by fs[]>>
    metis_tac[])>>
  `stack_to_labProof$labels_ok p7` by
    (fs[Abbr`p7`]>>
    match_mp_tac stack_to_lab_compile_lab_pres>>
    rw[]>>EVAL_TAC>>
    fs[EVERY_MEM]>> rpt strip_tac>>
    first_x_assum drule>>
    EVAL_TAC>>rw[])>>
  disch_then(qspecl_then[`fromAList t_code`,`InitGlobals_location`,`p4`,`c4_data_conf`]mp_tac) \\

  (* TODO: make this auto *)
  disch_then(qspecl_then[`mc.target.config.two_reg_arith`,`kkk`,`mc.target.config`,`c.word_to_word_conf.reg_alg`]mp_tac)

  \\ rpt (qsubpat_x_assum kall_tac `closSem$semantics`)
  \\ rpt (qsubpat_x_assum kall_tac `bvlSem$semantics`)
  \\ `∀n. EVERY ($<= data_num_stubs) (MAP FST (SND (data_oracle n)))` by (
    rpt (qsubpat_x_assum kall_tac `dataSem$semantics`)
    \\ gen_tac
    \\ simp[Abbr`data_oracle`, GSYM simple_orac_eqs]
    \\ irule (listTheory.MONO_EVERY |> Q.GEN `P` |> Q.ISPEC `$<= bvl_num_stubs`)
    \\ irule_at Any bvl_num_stubs_LE_bvi_prog
    \\ first_x_assum (irule_at Any)
    \\ EVAL_TAC \\ simp []
  )
  \\ `loc = InitGlobals_location` by
   (fs [bvl_to_bviTheory.compile_def,bvl_to_bviTheory.compile_prog_def]
    \\ rpt (pairarg_tac \\ fs []))
  \\ match_mp_tac (GEN_ALL (METIS_PROVE [] ``(b ⇒ p) ∧ ((b ⇒ q) ⇒ g) ⇒ ((p ⇒ q) ⇒ g)``))
  \\ qexists_tac `~c.data_conf.malloc_heap ∨ SND stack_st_opt ≠ NONE`
  \\ conj_tac >- (
    disch_tac \\
    Cases_on `c.data_conf.malloc_heap` >- (
      `?xxx. SND stack_st_opt = SOME xxx` by (Cases_on `SND stack_st_opt` \\ fs []) \\
      conj_tac >- simp [] \\
      simp[Abbr`word_st`,word_to_stackProofTheory.make_init_def,Abbr`c4`,Abbr`c4_data_conf`,
           EVAL ``wordSem$stack_size []``]
      \\ fs[mc_conf_ok_def] \\
      conj_tac >- (
        simp[Abbr`stack_st`] \\
        simp[full_make_init_def,stack_allocProofTheory.make_init_def,Abbr`stack_st_opt`] ) \\
      simp[Abbr`stack_st`] \\
      conj_tac >- (
        conj_tac >- (
          simp [Abbr`stack_st_opt`,stack_to_labProofTheory.full_make_init_def,
                stack_allocProofTheory.make_init_def,
                stack_removeProofTheory.make_init_malloc_any_heap_grow,
                stack_namesProofTheory.make_init_def,stack_to_labProofTheory.make_init_def]
          \\ simp [data_to_wordTheory.heap_grow_limit_def,
                   data_to_wordTheory.max_heap_limit_def,
                   data_to_wordTheory.shift_length_def])
        \\ qmatch_goalsub_abbrev_tac `data_to_word_gcProof$init_store_malloc_ok cc`
        \\ `!x (st:store_name |-> 'a word_loc) (m:'a word -> 'a word_loc) dm ar ms
             (cb:('a,8) buffer) (db:('a,'a) buffer).
              data_to_word_gcProof$init_store_malloc_ok cc x st m dm ar ms cb db =
              data_to_word_gcProof$init_store_malloc_ok c.data_conf x st m dm ar ms cb db`
             by (
               `max_heap_limit (dimindex (:'a)) cc = max_heap_limit (dimindex (:'a)) c.data_conf` by
                 simp [Abbr`cc`,data_to_wordTheory.max_heap_limit_def,
                       data_to_wordTheory.shift_length_def]
               \\ simp [data_to_word_gcProofTheory.init_store_malloc_ok_def,
                       data_to_wordTheory.heap_grow_limit_def])
        \\ pop_assum (rewrite_tac o single)
        \\ Cases_on `stack_st_opt` \\ fs []
        \\ irule IMP_init_store_malloc_ok
        \\ qpat_x_assum `Abbrev ((q,_) = _)`
             (assume_tac o SYM o REWRITE_RULE [markerTheory.Abbrev_def])
        \\ first_assum (irule_at Any)
        \\ fs [dimword_def]) \\
      fs[Abbr`stack_st_opt`,full_make_init_buffer]>>
      fs[Abbr`lab_st`,full_make_init_ffi]>>
      fs[Abbr`word_oracle`,Abbr`t_code`,domain_fromAList]>>
      conj_tac
      >- fs [data_to_wordTheory.conf_ok_def,
             data_to_wordTheory.shift_length_def] \\
      CONJ_TAC>- (
        fs[Abbr`data_oracle`,full_co_def]
        \\ fs [backendPropsTheory.SND_state_co]
        \\ qpat_x_assum`∀n. EVERY _ _`mp_tac
        \\ rewrite_tac[GSYM bvi_to_dataProofTheory.MAP_FST_compile_prog]
        \\ simp[EVERY_MAP, LAMBDA_PROD] ) \\
      conj_tac >- (
        AP_TERM_TAC>>
        simp[data_to_wordTheory.compile_part_def,FST_triple,MAP_MAP_o,o_DEF,UNCURRY,ETA_AX])>>
      conj_tac >- (
        qpat_x_assum `SND _ = SOME _` mp_tac
        \\ qpat_x_assum `c.data_conf.malloc_heap` mp_tac
        \\ qpat_x_assum `mc_init_ok _ _ _` mp_tac
        \\ rpt (pop_assum kall_tac)
        \\ rpt strip_tac
        \\ gvs [stack_to_labProofTheory.full_make_init_def,
                stack_allocProofTheory.make_init_def,
                stack_removeProofTheory.make_init_malloc_any_def]
        \\ qpat_x_assum `make_init_malloc_opt _ _ _ _ _ _ _ _ _ _ _ = _` mp_tac
        \\ simp [stack_removeProofTheory.make_init_malloc_opt_def,AllCaseEqs()]
        \\ simp [stack_removeProofTheory.make_init_opt_def,AllCaseEqs()]
        \\ rpt strip_tac \\ rveq
        \\ fs [stack_namesProofTheory.make_init_def,stack_to_labProofTheory.make_init_def,
               lab_to_targetProofTheory.make_init_def,mc_init_ok_def,
               stack_removeProofTheory.init_reduce_def]
        \\ imp_res_tac stackPropsTheory.evaluate_consts \\ fs []) \\
      conj_tac >- (
        qpat_x_assum `SND _ = SOME _` mp_tac
        \\ qpat_x_assum `c.data_conf.malloc_heap` mp_tac
        \\ rpt (pop_assum kall_tac)
        \\ rpt strip_tac
        \\ gvs [stack_to_labProofTheory.full_make_init_def,
                stack_allocProofTheory.make_init_def,
                stack_removeProofTheory.make_init_malloc_any_def]
        \\ drule (GEN_ALL stack_removeProofTheory.make_init_malloc_opt_init_prop)
        \\ simp [stack_removeProofTheory.init_prop_malloc_def]
        \\ rpt strip_tac \\ fs []) \\
      conj_tac >- (
        simp [Abbr `data_oracle`]
        \\ simp [GSYM pure_co_def]
        \\ qpat_assum `isa_bits _ = dimindex (:'a)`
             (fn th => rewrite_tac [GSYM th])
        \\ drule_then (irule o GSYM) data_to_word_orac_eq
        \\ fs [markerTheory.Abbrev_def, ensure_fp_conf_ok_def]
      )
      \\ qmatch_goalsub_abbrev_tac`dataSem$semantics _ _ _ TODO_cc'`
      \\ first_x_assum (qspec_then `po` mp_tac)
      \\ qmatch_goalsub_abbrev_tac`dataSem$semantics _ _ _ TODO_cc`
      \\ simp [Abbr `data_oracle`]
      \\ simp [simple_orac_eqs]
      \\ `TODO_cc' = TODO_cc` suffices_by
            (once_rewrite_tac [dataPropsTheory.semantics_zero_limits] \\ simp[])
      \\ simp[Abbr`TODO_cc`,Abbr`TODO_cc'`, FUN_EQ_THM]
      \\ rpt gen_tac
      \\ simp [backend_from_data_tuple_cc_def,Abbr`kkk`,Abbr`stk`,
               ensure_fp_conf_ok_def,full_make_init_compile,
               lab_make_init_compile,
               Abbr`stoff`]
      \\ rpt (pairarg_tac \\ fs [])
      \\ drule MAP_upper_n2w_eq_upper_w2w
      \\ disch_then (fn th => simp [th,OPTION_MAP_COMPOSE,o_DEF,LAMBDA_PROD,PAIR_MAP])) \\
    conj_tac >- simp [] \\
    simp[Abbr`word_st`,word_to_stackProofTheory.make_init_def,Abbr`c4`,Abbr`c4_data_conf`,
         EVAL ``wordSem$stack_size []``]
    (*
    qmatch_goalsub_rename_tac`c5.data_conf` \\ qunabbrev_tac`c5` \\
    *)
    \\ fs[mc_conf_ok_def] \\
    conj_tac >- (
      simp[Abbr`stack_st`] \\
      simp[full_make_init_def,stack_allocProofTheory.make_init_def,Abbr`stack_st_opt`] ) \\
    simp[Abbr`stack_st`] \\
    conj_tac >- (
      conj_tac >- (
        simp [Abbr`stack_st_opt`,stack_to_labProofTheory.full_make_init_def,
              stack_allocProofTheory.make_init_def,
              stack_removeProofTheory.make_init_any_def]
        \\ TOP_CASE_TAC \\ fs []
        \\ fs [stack_removeProofTheory.make_init_opt_def,CaseEq"option",pair_case_eq] \\ rveq
        \\ fs [stack_namesProofTheory.make_init_def,stack_to_labProofTheory.make_init_def,
               stack_removeProofTheory.init_reduce_def]
        \\ imp_res_tac stackPropsTheory.evaluate_consts \\ fs [])
      \\ match_mp_tac (GEN_ALL IMP_init_store_ok)
      \\ simp[Abbr`stack_st_opt`]
      \\ metis_tac[PAIR])>>
    fs[Abbr`stack_st_opt`,full_make_init_buffer]>>
    fs[Abbr`lab_st`,full_make_init_ffi]>>
    fs[Abbr`word_oracle`,Abbr`t_code`,domain_fromAList]>>
    conj_tac
    >- fs [data_to_wordTheory.conf_ok_def,
           data_to_wordTheory.shift_length_def] \\
    CONJ_TAC>- (
      fs[Abbr`data_oracle`,full_co_def]
      \\ fs [backendPropsTheory.SND_state_co]
      \\ qpat_x_assum`∀n. EVERY _ _`mp_tac
      \\ rewrite_tac[GSYM bvi_to_dataProofTheory.MAP_FST_compile_prog]
      \\ simp[EVERY_MAP, LAMBDA_PROD] ) \\
    conj_tac >- (
      AP_TERM_TAC>>
      simp[data_to_wordTheory.compile_part_def,FST_triple,MAP_MAP_o,o_DEF,UNCURRY,ETA_AX])>>
    conj_tac >- (
      simp [stack_to_labProofTheory.full_make_init_def,
            stack_allocProofTheory.make_init_def,
            stack_removeProofTheory.make_init_any_def,
            stack_removeProofTheory.make_init_opt_def,AllCaseEqs()]
      \\ TOP_CASE_TAC \\ fs []
      \\ fs [stack_removeProofTheory.make_init_opt_def,CaseEq"option",pair_case_eq] \\ rveq
      \\ fs [stack_namesProofTheory.make_init_def,stack_to_labProofTheory.make_init_def,
             lab_to_targetProofTheory.make_init_def,mc_init_ok_def,
             stack_removeProofTheory.init_reduce_def]
      \\ imp_res_tac stackPropsTheory.evaluate_consts \\ fs [])>>
    conj_tac >- (
      simp [stack_to_labProofTheory.full_make_init_def,
            stack_allocProofTheory.make_init_def,
            stack_removeProofTheory.make_init_any_def]
      \\ TOP_CASE_TAC \\ fs []
      \\ fs [stack_removeProofTheory.make_init_opt_def,CaseEq"option",pair_case_eq] \\ rveq
      \\ fs [stack_removeProofTheory.init_reduce_def]
      \\ rewrite_tac [GSYM ADD1,stack_removeProofTheory.read_mem_def] \\ simp []) >>
    conj_tac >- (
      simp [Abbr `data_oracle`]
      \\ simp [GSYM pure_co_def]
      \\ qpat_assum `isa_bits _ = dimindex (:'a)`
           (fn th => rewrite_tac [GSYM th])
      \\ drule_then (irule o GSYM) data_to_word_orac_eq
      \\ fs [markerTheory.Abbrev_def, ensure_fp_conf_ok_def]
    )
    \\ qmatch_goalsub_abbrev_tac`dataSem$semantics _ _ _ TODO_cc'`
    \\ first_x_assum (qspec_then `po` mp_tac)
    \\ qmatch_goalsub_abbrev_tac`dataSem$semantics _ _ _ TODO_cc`
    \\ simp [Abbr `data_oracle`]
    \\ simp [simple_orac_eqs]
    \\ `TODO_cc' = TODO_cc` suffices_by
          (once_rewrite_tac [dataPropsTheory.semantics_zero_limits] \\ simp[])
    \\ simp[Abbr`TODO_cc`,Abbr`TODO_cc'`, FUN_EQ_THM]
    \\ rpt gen_tac
    \\ simp [backend_from_data_tuple_cc_def,Abbr`kkk`,Abbr`stk`,
             ensure_fp_conf_ok_def,full_make_init_compile,
             lab_make_init_compile,
             Abbr`stoff`]
    \\ rpt (pairarg_tac \\ fs [])
    \\ drule MAP_upper_n2w_eq_upper_w2w
    \\ disch_then (fn th => simp [th,OPTION_MAP_COMPOSE,o_DEF,LAMBDA_PROD,PAIR_MAP]) ) \\

  `lab_st.ffi = ffi` by ( fs[Abbr`lab_st`, lab_to_targetProofTheory.make_init_def] ) \\
  `word_st.ffi = ffi` by (
    simp[Abbr`word_st`,word_to_stackProofTheory.make_init_def] \\
    fs[Abbr`stack_st`,Abbr`stack_st_opt`,full_make_init_ffi]) \\
  strip_tac \\
  qexists_tac `po` \\
  qpat_x_assum `∀po. evalSem$semantics_determ _ _ _ = _` (qspec_then `po` (fn th => rewrite_tac [th])) \\

  suspend "lab_target"
QED

Resume compile_correct_evalSem[lab_target]:
  qmatch_abbrev_tac`x ⊆ extend_with_resource_limit' _ y` \\
  `Fail ∉ y` by
    (simp [Abbr `y`] \\ qpat_x_assum `∀po. _ ≠ Fail` (qspec_then `po` mp_tac) \\ simp []) \\
  pop_assum mp_tac \\ simp[GSYM implements'_def] \\
  simp[Abbr`y`] \\
  drule $ GEN_ALL $
    INST_TYPE [gamma |-> ``:'ffi``] lab_to_targetProofTheory.semantics_compile \\
  disch_then(drule o CONV_RULE(STRIP_QUANT_CONV(LAND_CONV(move_conj_left(optionSyntax.is_some o rhs))))) \\
  simp[Abbr`c4`] \\
  disch_then(drule o CONV_RULE(STRIP_QUANT_CONV(LAND_CONV(move_conj_left(same_const``good_init_state`` o fst o strip_comb))))) \\
  disch_then $ (qspecl_then[`ffi`,`lab_oracle`]mp_tac)
    o CONV_RULE (RESORT_FORALL_CONV (fn l => append (tl l) [hd l]))
  \\ drule (GEN_ALL bvi_tailrecProofTheory.compile_prog_next_mono)
  \\ strip_tac
  \\ pop_assum(assume_tac o Abbrev_intro)
  \\ full_simp_tac (bool_ss ++ simpLib.type_ssfrag ``:config``) []

  \\ rename1 `labcf.ffi_names = SOME mc.ffi_names`
  \\ `labProps$no_share_mem_inst p7` by (
    irule compile_no_share_mem_inst >>
    irule_at (Pos hd) EQ_SYM >>
    qpat_assum `Abbrev(p7 = _)` $ irule_at (Pos hd) o
      PURE_REWRITE_RULE[markerTheory.Abbrev_def] >>
   drule_then irule compile_no_shmemop >>
   irule compile_no_share_inst >>
   simp[data_to_wordTheory.compile_def] >>
   irule_at (Pos hd) EQ_TRANS >>
   qpat_assum `_ = (_,p5)` $ irule_at (Pos last) >>
   qpat_assum `Abbrev(t_code = _)` $ mp_tac o
     PURE_REWRITE_RULE[markerTheory.Abbrev_def] >>
   simp[] >>
   metis_tac[] )

  \\ `?ffi_names. labcf.ffi_names = SOME ffi_names /\
      mmio_pcs_min_index ffi_names = SOME $ LENGTH ffi_names` by (
    irule compile_lab_no_share_mem_IMP_mmio_pcs_min_index >>
    first_x_assum $ irule_at (Pos last) >>
    fs[lab_to_targetTheory.compile_def] >>
    metis_tac[])
  \\ `mc.ffi_names = ffi_names` by fs[]
  \\ simp[]

  \\ impl_keep_tac >- (
    conj_tac >- (
      rpt (qsubpat_x_assum kall_tac `dataSem$semantics`)
      \\ rpt (qsubpat_x_assum kall_tac `closSem$semantics`)
      \\ simp [Abbr `lab_oracle`]
      \\ simp [compiler_oracle_ok_def]
      \\ conj_tac >- (
        gen_tac
        \\ pairarg_tac \\ simp []
        \\ conj_tac >- (
          drule_then (drule_then irule) (GEN_ALL good_code_lab_oracle)
          \\ fs [Abbr `stoff`, backend_config_ok_def,
                asmTheory.int_offset_ok_def]
          \\ asm_exists_tac
          \\ simp [])
        (* lab_to_targetProof$no_share_mem_inst (newly installed code)*)
        \\ drule_then (fn t => gvs[t]) stack_to_lab_orac_eq_std_sym
        \\ pop_assum mp_tac
        \\ simp[pure_co_def,combinTheory.o_DEF,PAIR_MAP]
        \\ rpt strip_tac
        \\ drule_at_then (Pos last) irule compile_no_stubs_no_share_mem_inst
        \\ qpat_x_assum `Abbrev(stack_oracle = _)` $ assume_tac o
          PURE_REWRITE_RULE[markerTheory.Abbrev_def]
        \\ drule_then (fn t => fs[GSYM t]) word_to_stack_orac_eq
        \\ ntac 2 (pairarg_tac >> simp[])
        \\ drule_at_then (Pos last) irule compile_word_to_stack_no_share_inst
        \\ qpat_x_assum `Abbrev(word_oracle = _)` $ assume_tac o
          PURE_REWRITE_RULE[markerTheory.Abbrev_def]
        \\ drule_then (fn t => fs[t]) data_to_word_orac_eq_sym_std
        \\ qpat_x_assum `word_oracle = _` kall_tac
        \\ qpat_x_assum `pure_co _ _ = (_,prg)` mp_tac
        \\ simp[pure_co_def,combinTheory.o_DEF,PAIR_MAP]
        \\ rw []
        \\ simp [EVERY_MAP]
        \\ rw [EVERY_MEM]
        \\ simp[ELIM_UNCURRY]
        \\ irule word_to_wordProofTheory.full_compile_single_no_share_inst
        \\ simp[DefnBase.one_line_ify NONE data_to_wordTheory.compile_part_def]
        \\ rpt (TOP_CASE_TAC >> simp[])
        \\ irule comp_no_share_inst
        \\ metis_tac[FST_EQ_EQUIV])
      \\ fs [markerTheory.Abbrev_def]
      \\ fs [lab_to_targetTheory.compile_def]
      \\ drule compile_lab_LENGTH
      \\ simp [cake_orac_0, config_tuple2_def])
    (* ugh have to use metis just to show p7 is compiled from a data prog *)
    \\ conj_tac >- (
      qpat_x_assum`Abbrev(p7 = _)` mp_tac
      \\ disch_then (assume_tac o SYM o REWRITE_RULE [markerTheory.Abbrev_def])
      \\ irule (GEN_ALL to_lab_good_code_lemma)
      \\ qpat_x_assum `asm_insts_ok _ _` mp_tac \\ simp []
      \\ disch_tac
      \\ first_x_assum (irule_at Any)
      \\ first_x_assum (irule_at Any)
      \\ simp [data_to_wordTheory.compile_def]
      \\ fs [markerTheory.Abbrev_def]
      \\ metis_tac[])
   \\ conj_tac >- (
      qunabbrev_tac `dm` \\ simp[EXTENSION] \\ disj1_tac
      \\ qexists_tac `t.regs (find_name c.stack_conf.reg_names 2)` \\ simp[]
      \\ `dimindex (:'a) = 32 ∨ dimindex (:'a) = 64` by
           (qpat_x_assum `arch_width_bits c.data_conf.arch_width = _` mp_tac
            \\ Cases_on `c.data_conf.arch_width`
            \\ simp[asmTheory.arch_width_bits_def])
      \\ qpat_x_assum `t.regs _ ≤₊ t.regs _` mp_tac
      \\ rw[WORD_LOWER_OR_EQ]
      \\ qpat_x_assum `1024w * bytes_in_word ≤₊ _` mp_tac
      \\ qpat_x_assum `t.regs _ = t.regs _` (fn th => rewrite_tac[th])
      \\ qpat_x_assum `dimindex _ = _` (fn th =>
           simp[th, WORD_LS_word_0, bytes_in_word_def, word_mul_n2w, dimword_def]))
   \\ conj_tac >- (
      simp[lab_to_targetProofTheory.no_install_or_no_share_mem_def]
      \\ disj1_tac
      \\ drule mmio_pcs_min_index_is_SOME
      \\ rw[EVERY_MEM,MEM_EL]
      \\ metis_tac[])
    \\ ntac 2 strip_tac
    >> fs[OPTION_ALL_def]
  )
  \\ strip_tac
  \\ qpat_x_assum`Abbrev(stack_st_opt = _)`(mp_tac o REWRITE_RULE[markerTheory.Abbrev_def]) \\
  disch_then(assume_tac o SYM) \\
  Cases_on`stack_st_opt` \\
  suspend "stack_init"
QED

Resume compile_correct_evalSem[stack_init]:
  `c4_data_conf.arch_width = c.data_conf.arch_width` by simp [Abbr `c4_data_conf`] \\
  `∀a. a ∈ lab_st.ds.mem_domain ⇒ ∃w. lab_st.ds.mem a = Word w` by (
    simp [Abbr`lab_st`,lab_to_targetProofTheory.make_init_def]
    \\ rpt strip_tac
    \\ qpat_x_assum `good_init_state _ _ _ _ _ _ _ _`
         (strip_assume_tac o REWRITE_RULE [targetSemTheory.good_init_state_def])
    \\ qpat_x_assum `!a. ?w. _ /\ m (byte_align a) = Word w`
         (qspec_then `a` strip_assume_tac)
    \\ fs [IN_DEF,alignmentTheory.byte_align_aligned] \\ metis_tac []) \\
  `c.data_conf.malloc_heap ⇒
       c.data_conf.gc_kind = Simple ∧
       dimindex (:'a) DIV 8 ≤ heap_grow_limit (dimindex (:'a)) c.data_conf ∧
       ∀a. a ∈ lab_st.ds.mem_domain ⇒ ∃w. lab_st.ds.mem a = Word w` by
    fs [] \\
  drule (REWRITE_RULE [markerTheory.Abbrev_def] full_make_init_semantics_gen) \\

  impl_tac >- (
    simp_tac std_ss [Once EVERY_FST_SND] \\
    qunabbrev_tac`stack_st` \\
    fs[Abbr`lab_st`,make_init_def] \\
    fs[mc_init_ok_def, mc_conf_ok_def, Abbr`stk`,byte_aligned_MOD] \\
    `max_heap_limit (dimindex (:'a)) c4_data_conf = max_heap_limit (dimindex (:'a)) c.data_conf` by
      (simp[Abbr`c4_data_conf`] \\ EVAL_TAC) \\
    rewrite_tac [GSYM CONJ_ASSOC] \\
    conj_tac >- fs[Abbr`p7`] \\
    conj_tac >- (
      qunabbrev_tac `lab_oracle`
      \\ qunabbrev_tac `stack_oracle`
      \\ drule (INST_TYPE [``:'e`` |-> ``:lab_to_target$config``] stack_to_lab_orac_eq)
      \\ simp [Abbr`stoff`]
      \\ disch_then (fn th => simp [GSYM th, FUN_EQ_THM, pure_co_def, UNCURRY])
      \\ metis_tac [pairTheory.PAIR]
    ) \\
    `max_stack_alloc ≤ 2 * max_heap_limit (dimindex (:α)) c4_data_conf − 1` by
       fs [] \\ fs [] \\
    conj_tac >- (
      drule_then strip_assume_tac targetPropsTheory.good_init_state_DISJOINT_arena \\
      qpat_x_assum `dm ≠ ∅` kall_tac \\
      rfs[memory_assumption_def,Abbr`dm`,FLOOKUP_FUN_FMAP,FINITE_DIFF,
          asmTheory.reg_ok_def] \\
      `(w2n:'a word -> num) bytes_in_word = dimindex (:α) DIV 8` by
       rfs [good_dimindex_def,bytes_in_word_def,dimword_def]>>
      fs [attach_bitmaps_def] \\
      once_rewrite_tac[INTER_COMM] \\
      rewrite_tac[UNION_OVER_INTER] \\
      once_rewrite_tac[UNION_COMM] \\
      match_mp_tac fun2set_disjoint_union \\
      conj_tac >- (
        match_mp_tac DISJOINT_INTER
        \\ metis_tac[DISJOINT_SYM] ) \\
      conj_tac >- (
        fs[attach_bitmaps_def] )
      \\ (
        match_mp_tac word_list_exists_imp>>
        fs [stack_removeProofTheory.addresses_thm]>>
        fs[mc_conf_ok_def]>>
        `0 < dimindex (:α) DIV 8` by
          rfs [good_dimindex_def]>>
        reverse conj_tac >-
         (fs [] \\ match_mp_tac IMP_MULT_DIV_LESS \\ fs [w2n_lt]
          \\ rfs [good_dimindex_def])
        \\ qabbrev_tac `a = t.regs mc.len_reg`
        \\ qabbrev_tac `b = t.regs mc.len2_reg`
        \\ qpat_x_assum `a <=+ b` assume_tac
        \\ drule WORD_LS_IMP \\ strip_tac \\ fs [EXTENSION]
        \\ fs [IN_DEF,PULL_EXISTS,bytes_in_word_def,word_mul_n2w]
        \\ rw [] \\ reverse eq_tac THEN1
         (rw [] \\ fs [] \\ qexists_tac `i * (dimindex (:α) DIV 8)` \\ fs []
          \\ `0 < dimindex (:α) DIV 8` by rfs [good_dimindex_def]
          \\ drule X_LT_DIV \\ disch_then (fn th => fs [th])
          \\ fs [RIGHT_ADD_DISTRIB]
          \\ fs [GSYM word_mul_n2w,GSYM bytes_in_word_def]
          \\ fs [byte_aligned_mult])
        \\ rw [] \\ fs []
        \\ `i < dimword (:'a)` by metis_tac [LESS_TRANS,w2n_lt] \\ fs []
        \\ qexists_tac `i DIV (dimindex (:α) DIV 8)`
        \\ rfs [alignmentTheory.byte_aligned_def,
             ONCE_REWRITE_RULE [WORD_ADD_COMM] alignmentTheory.aligned_add_sub]
        \\ fs [aligned_w2n]
        \\ drule DIVISION
        \\ disch_then (qspec_then `i` (strip_assume_tac o GSYM))
        \\ `2 ** LOG2 (dimindex (:α) DIV 8) = dimindex (:α) DIV 8` by
             (fs [good_dimindex_def] \\ NO_TAC)
        \\ fs [] \\ rfs [] \\ `-1w * a + b = b - a` by fs []
        \\ full_simp_tac std_ss []
        \\ Cases_on `a` \\ Cases_on `b`
        \\ full_simp_tac std_ss [WORD_LS,addressTheory.word_arith_lemma2]
        \\ fs [] \\ match_mp_tac DIV_LESS_DIV \\ fs []
        \\ rfs [] \\ fs [] \\ match_mp_tac MOD_SUB_LEMMA \\ fs []))>>
    conj_tac>- (
      fs[stack_to_labProofTheory.good_code_def]>>
      rfs[]>>
      CONJ_TAC>-
        (fs[ALL_DISTINCT_MAP_FST_stubs,ALL_DISTINCT_APPEND]
        \\ fs[EVERY_MEM]
        \\ rw[] \\ CCONTR_TAC \\ fs[]
        \\ res_tac
        \\ imp_res_tac MAP_FST_stubs_bound
        \\ pop_assum mp_tac \\ EVAL_TAC
        \\ pop_assum mp_tac \\ EVAL_TAC
        \\ pop_assum mp_tac \\ EVAL_TAC
        \\ TRY (
          strip_tac
          \\ qpat_x_assum`MEM k _ `mp_tac
          \\ EVAL_TAC
          \\ simp[] \\ NO_TAC )
        \\ decide_tac )>>
      `EVERY (λk. stack_num_stubs ≤ k) (MAP FST p6)` suffices_by
        (fs[EVERY_MEM,EVERY_MAP,FORALL_PROD] >> metis_tac[]) >>
      simp[] >>
      CONJ_TAC >- EVAL_TAC >>
      CONJ_TAC >- EVAL_TAC >>
      `!k. data_num_stubs <= k ⇒ stack_num_stubs <= k` by
        (EVAL_TAC >> fs[]) >>
      CONJ_TAC >- EVAL_TAC >>
      metis_tac[EVERY_MONOTONIC]) >>
    fs[Abbr `stack_oracle`]
    \\ gen_tac
    \\ drule_then irule oracle_stack_good_code
    \\ simp [backend_config_ok_def]
    \\ simp [Abbr `stoff`]
    \\ qexists_tac `mc`
    \\ simp [mc_conf_ok_def]
  )
  \\ qpat_x_assum `c.data_conf.malloc_heap ⇒ _ ∧ _ ∧ ∀a. _` kall_tac
  \\ fs[Abbr`word_st`] \\ rfs[] \\
  strip_tac >- (
    `(~c.data_conf.malloc_heap) ⇔ F` by fs []
    \\ pop_assum (rewrite_tac o single) \\ rewrite_tac []
    \\ match_mp_tac implements'_trans
    \\ qexists_tac `{asm_semantics lab_st}`
    \\ reverse conj_tac
    >- (match_mp_tac implements'_strengthen \\ qexists_tac `T` \\ simp [])
    \\ qpat_x_assum `asm_semantics lab_st = _` (rewrite_tac o single)
    \\ qpat_x_assum `lab_st.ffi = ffi` (rewrite_tac o single)
    \\ rewrite_tac [implements'_F]
    \\ irule dataPropsTheory.Resource_limit_hit_implements_semantics) \\
  qpat_x_assum `(r = NONE ⇒ _) ⇒ _` mp_tac \\
  impl_tac >- simp [] \\
  strip_tac \\

  qmatch_goalsub_abbrev_tac `dataSem$data_lang_safe_for_space _ _ _ lim1 fs1` \\
  qmatch_asmsub_abbrev_tac `dataSem$data_lang_safe_for_space _ _ _ lim2 fs2` \\
  `~c.data_conf.malloc_heap ⇒ lim1 = lim2 /\ fs1 = fs2` by
    suspend "limits" \\
  `(dataSem$data_lang_safe_for_space ffi po (fromAList p4) lim1 fs1 InitGlobals_location ∧
    c.data_conf.gc_kind ≠ None ∧ ~c.data_conf.malloc_heap) ⇔
   (dataSem$data_lang_safe_for_space ffi po (fromAList p4) lim2 fs2 InitGlobals_location ∧
    c.data_conf.gc_kind ≠ None ∧ ~c.data_conf.malloc_heap)` by
    (Cases_on `~c.data_conf.malloc_heap` \\ fs []) \\
  pop_assum (rewrite_tac o single) \\

  match_mp_tac implements'_trans \\
  qmatch_assum_abbrev_tac`z InitGlobals_location ∈ _ {_}` \\
  qexists_tac`{z InitGlobals_location}` \\
  conj_tac >- (
    rewrite_tac [implements'_def,extend_with_resource_limit'_def] \\
    simp[]
    \\ fs[full_make_init_compile]
    \\ fs[lab_make_init_compile]
    \\ fs[Abbr`stoff`]
    \\ fs[EVAL``(word_to_stackProof$make_init _ a b c d e).compile``]
    \\ fs[Abbr`kkk`,Abbr`stk`,Abbr`stack_st`] \\ rfs[]
    \\ qmatch_goalsub_abbrev_tac`dataSem$semantics _ _ _ foo1`
    \\ qmatch_asmsub_abbrev_tac`dataSem$semantics _ _ _ foo2`
    \\ `c4_data_conf.gc_kind = c.data_conf.gc_kind` by fs [Abbr`c4_data_conf`]
    \\ `c4_data_conf.malloc_heap = c.data_conf.malloc_heap` by
      fs [Abbr`c4_data_conf`]
    \\ fs []
    \\ `foo1 = foo2` suffices_by
      (qpat_x_assum `z InitGlobals_location IN _` mp_tac
       \\ once_rewrite_tac [dataPropsTheory.semantics_zero_limits]
       \\ fs [extend_with_resource_limit'_def])
    \\ simp[Abbr`foo1`,Abbr`foo2`]
    \\ simp[backend_from_data_tuple_cc_def, FUN_EQ_THM, ensure_fp_conf_ok_def]
    \\ rpt gen_tac
    \\ qhdtm_assum`stack_to_labProof$full_make_init`(mp_tac o Q.AP_TERM`FST`)
    \\ simp_tac std_ss []
    \\ disch_then(SUBST1_TAC o SYM)
    \\ simp[full_make_init_compile, Abbr`lab_st`]
    \\ fs[lab_make_init_compile]
    \\ simp[append_def]
    \\ rpt (pairarg_tac \\ fs [])
    \\ drule MAP_upper_n2w_eq_upper_w2w
    \\ disch_then (fn th => simp [th,OPTION_MAP_COMPOSE,o_DEF,LAMBDA_PROD,PAIR_MAP])) \\
  simp[Abbr`z`] \\
  match_mp_tac implements'_strengthen \\
  qmatch_goalsub_abbrev_tac `semantics s_tmp start_tmp` \\
  qexists_tac `wordSem$word_lang_safe_for_space s_tmp start_tmp` \\
  qunabbrev_tac `s_tmp` \\
  qunabbrev_tac `start_tmp` \\
  conj_tac >- (
    qpat_x_assum `dataSem$data_lang_safe_for_space _ _ _ _ _ _ /\ _ ==> _` mp_tac
    \\ `c4_data_conf.gc_kind = c.data_conf.gc_kind` by fs [Abbr`c4_data_conf`]
    \\ `c4_data_conf.malloc_heap = c.data_conf.malloc_heap` by
      fs [Abbr`c4_data_conf`]
     \\ simp []
  )
  \\ (word_to_stackProofTheory.compile_semantics
   |> Q.GENL[`t`,`code`,`asm_conf`,`start`,`pe_rel`]
   |> GEN_ALL
   |> Q.ISPECL_THEN[`kkk`,`word_oracle`,`stack_st`,`p5`,`mc.target.config`,`InitGlobals_location`,`data_to_word_memoryProof$word_ptr_eq c4_data_conf`]mp_tac) \\

  impl_tac >- (
    rename [`rrr <> NONE`] \\ Cases_on `rrr` \\ fs [] \\
    fs[] \\
    conj_tac >- (
      fs[Abbr`stack_st`,full_make_init_def]
      \\ rveq
      \\ fs[stack_allocProofTheory.make_init_def] ) \\
    conj_asm1_tac >- (
      fs[Abbr`kkk`,Abbr`stk`]) >>
    conj_tac >- (
      match_mp_tac (GEN_ALL IMP_init_state_ok_any) \\
      goal_assum(first_assum o mp_then Any mp_tac) \\
      fs[Abbr`kkk`,Abbr`stk`]>>
      fs[mc_conf_ok_def,backend_config_ok_def,Abbr`stack_st`] >>
      drule compile_word_to_stack_bitmaps>>
      CASE_TAC>>strip_tac>>fs[]>>
      reverse conj_tac >- (
        simp [Abbr `stack_oracle`, Abbr `word_oracle`]
        \\ drule_then (fn t => simp [GSYM t]) word_to_stack_orac_eq
        \\ simp [FUN_EQ_THM, UNCURRY, ETA_THM]
      )
      \\ simp [Abbr `word_oracle`]
      \\ drule_then (fn t => simp [t]) data_to_word_orac_eq_sym_std
      \\ gen_tac \\ Cases_on `data_oracle n`
      \\ simp [pure_co_def]
      \\ rpt (pairarg_tac \\ fs [])
      \\ qmatch_goalsub_abbrev_tac`EVERY _ fcs_pp`
      \\ drule_then assume_tac (GEN_ALL MAP_full_compile_single_to_compile)
      \\ rfs []
      \\ drule compile_to_word_conventions2
      \\ impl_tac >- (
            irule_at Any EVERY_MONOTONIC>>
            qexists ‘λx. wordConvs$no_share_inst (FST $ SND $ SND x)’>>
            simp[FORALL_PROD]>>
            fs[EVERY_MAP,LAMBDA_PROD]>>
            simp[data_to_wordTheory.compile_part_def]>>
            simp[EVERY_MEM]>>rw[]>>
            pairarg_tac>>fs[]>>
            irule comp_no_share_inst>>metis_tac[PAIR]
)
      \\ simp [EVERY_MAP |> REWRITE_RULE [GSYM o_DEF] |> Q.SPEC `P` |> Q.ISPEC `FST` |> GSYM]
      \\ simp [MAP_MAP_o |> REWRITE_RULE [o_DEF], Q.ISPEC `FST` ETA_THM]
      \\ rw [EVERY_MEM] \\ TRY (first_x_assum drule \\ simp [UNCURRY])
      \\ fs [Abbr `data_oracle`] \\ fs [cake_orac_0, config_tuple2_def]
      \\ first_x_assum (qspecl_then [`n`] mp_tac)
      \\ simp [EVERY_MEM]
      \\ metis_tac [EVAL ``data_num_stubs <= raise_stub_location``,
                    EVAL ``data_num_stubs <= store_consts_stub_location``]
    ) \\
    conj_tac >- (
      qunabbrev_tac`t_code` \\
      imp_res_tac data_to_word_names \\
      simp[ALOOKUP_NONE] \\
      conj_tac >- EVAL_TAC \\
      strip_tac \\ fs[EVERY_MEM] \\
      res_tac \\ pop_assum mp_tac >> EVAL_TAC) \\
    conj_tac >- (
      qunabbrev_tac`t_code` \\
      imp_res_tac data_to_word_names \\
      simp[ALOOKUP_NONE] \\
      conj_tac >- EVAL_TAC \\
      strip_tac \\ fs[EVERY_MEM] \\
      res_tac \\ pop_assum mp_tac >> EVAL_TAC) \\
    conj_tac >- (
      reverse (Cases_on `c.data_conf.malloc_heap`)
      >- (
        simp[Abbr`stack_st`] \\
        fs[full_make_init_def] \\ rveq \\
        simp[stack_allocProofTheory.make_init_def,
             stack_removeProofTheory.make_init_any_bitmaps]
        \\ rfs [optionTheory.IS_SOME_EXISTS])
      \\ qpat_x_assum `stack_to_labProof$full_make_init _ _ _ _ _ _ _ _ _ _ _ _ = _` mp_tac
      \\ qpat_x_assum `c.data_conf.malloc_heap` mp_tac
      \\ rpt (pop_assum kall_tac)
      \\ rpt strip_tac
      \\ gvs [stack_to_labProofTheory.full_make_init_def,
              stack_allocProofTheory.make_init_def,
              stack_removeProofTheory.make_init_malloc_any_def]
      \\ drule (GEN_ALL stack_removeProofTheory.make_init_malloc_opt_data_buffer)
      \\ simp []) \\
    conj_tac >- (
      fs[EVERY_MEM,FORALL_PROD] \\
      metis_tac[] ) \\
    fs[extend_with_resource_limit_def,extend_with_resource_limit'_def]
    \\ qmatch_asmsub_abbrev_tac `if bb then _ else _`
    \\ Cases_on `bb` \\ pop_assum mp_tac \\ simp [Once markerTheory.Abbrev_def]
    \\ strip_tac \\ fs []
        \\ qpat_x_assum `∀po. _ ≠ Fail` (qspec_then `po` assume_tac)
    \\ once_rewrite_tac [dataPropsTheory.semantics_zero_limits]
    \\ qmatch_asmsub_abbrev_tac`dataSem$semantics _ _ orac1 foo1 _ _ _ _ _ ≠ Fail`
    \\ qmatch_goalsub_abbrev_tac`dataSem$semantics _ _ orac2 foo2`
    \\ `foo1 = foo2 /\ orac1 = orac2` suffices_by metis_tac []
    \\ simp[Abbr`foo1`,Abbr`foo2`,Abbr`orac1`,Abbr`orac2`,FUN_EQ_THM,
        Abbr `data_oracle`]
    \\ simp [GSYM simple_orac_eqs, ensure_fp_conf_ok_def, backend_from_data_tuple_cc_def]
    \\ rpt gen_tac
    \\ simp[EVAL``(word_to_stackProof$make_init _ a b c e pe).compile``]
    \\ rfs[Abbr`stack_st`]
    \\ qhdtm_assum`stack_to_labProof$full_make_init`(mp_tac o Q.AP_TERM`FST`)
    \\ simp_tac std_ss []
    \\ disch_then(SUBST_ALL_TAC o SYM)
    \\ fs[full_make_init_compile, Abbr`lab_st`]
    \\ fs[lab_make_init_compile]
    \\ simp[append_def]
    \\ rpt (pairarg_tac \\ fs [])
    \\ drule MAP_upper_n2w_eq_upper_w2w
    \\ disch_then (fn th => simp [th,OPTION_MAP_COMPOSE,o_DEF,LAMBDA_PROD,PAIR_MAP])) \\

  strip_tac \\
  match_mp_tac implements'_trans \\
  qmatch_assum_abbrev_tac`z ∈ _ {_}` \\
  qexists_tac`{z}` \\
  conj_tac >- (
    fs [implements'_def]
    \\ strip_tac \\ gvs []
  )
  \\ simp[Abbr`z`] \\
  simp[Abbr`stack_st`] \\
  simp[Abbr`x`] \\
  match_mp_tac implements'_strengthen \\ qexists_tac `T` \\ rewrite_tac [] \\
  match_mp_tac (GEN_ALL (MP_CANON implements'_trans)) \\
  ONCE_REWRITE_TAC[CONJ_COMM] \\
  asm_exists_tac \\ simp[] \\
  fs [implements'_def] \\ rw [] \\ fs [] \\
  fs [extend_with_resource_limit'_def]
QED

Resume compile_correct_evalSem[limits]:
strip_tac \\
reverse conj_tac THEN1
      (simp [Abbr`fs1`,Abbr`fs2`]
       \\ simp [word_to_stackProofTheory.make_init_def,compute_stack_frame_sizes_thm]
       \\ qpat_abbrev_tac `kkk2 = _ - (_:num)`
       \\ qsuff_tac `kkk = kkk2` \\ fs []
       \\ simp [Abbr`kkk`,Abbr`kkk2`,Abbr`stk`])
     \\ simp [Abbr`lim1`,Abbr`lim2`]
     \\ simp [dataSemTheory.limits_component_equality]
     \\ fs [data_to_wordProofTheory.get_limits_def]
     \\ simp [dataSemTheory.compute_limits_def,is_64_bits_def]
     \\ qunabbrev_tac `c4_data_conf` \\ simp []
     \\ simp [word_to_stackProofTheory.make_init_def,DOMSUB_FAPPLY_THM]
     \\ fs [stack_to_labProofTheory.full_make_init_def]
     \\ qpat_x_assum `~c.data_conf.malloc_heap` (fn th =>
          RULE_ASSUM_TAC (REWRITE_RULE [th,optionTheory.option_case_def])
          \\ assume_tac th)
     \\ Cases_on `r` \\ fs []
     \\ fs [stack_removeProofTheory.make_init_opt_def,CaseEq"option",pair_case_eq]
     \\ qpat_x_assum `_ = x'` assume_tac \\ var_eq_tac
     \\ qmatch_asmsub_abbrev_tac `stack_removeProof$read_pointers stack_names_init`
     \\ qmatch_asmsub_abbrev_tac `stack_removeProof$get_stack_heap_limit real_max_heap`
     \\ fs [stack_removeProofTheory.init_prop_def]
     \\ qpat_x_assum `stack_removeProof$stack_heap_limit_ok _ _` assume_tac
     \\ qpat_assum `_ = stack_st` (fn th => rewrite_tac [GSYM th])
     \\ rewrite_tac [stack_removeProofTheory.make_init_any_def]
     \\ simp [stack_removeProofTheory.make_init_opt_def]
     \\ reverse IF_CASES_TAC THEN1
      (qsuff_tac `F` \\ fs [] \\ pop_assum mp_tac
       \\ fs [stack_removeProofTheory.init_prop_def]
       \\ qexists_tac `len` \\ fs [])
     \\ simp []
     \\ simp [stack_allocProofTheory.make_init_def]
     \\ qpat_abbrev_tac `init_reduce_state = stack_removeProof$init_reduce _ _ _ _ _ _ _ _ _ _`
     \\ Cases_on `stack_removeProof$get_stack_heap_limit real_max_heap
                    (stack_removeProof$read_pointers stack_names_init)`
     \\ fs [stack_removeProofTheory.stack_heap_limit_ok_def]
     \\ qpat_x_assum `FLOOKUP _ _ = _` mp_tac
     \\ simp_tac std_ss [FLOOKUP_DEF,wordSemTheory.theWord_def,bytes_in_word_def]
     \\ strip_tac
     \\ rename [`_ = (stack_len, heap_len)`]
     \\ qpat_x_assum `stack_len = _` (assume_tac o GSYM)
     \\ `LENGTH (stackSem$read_stack init_reduce_state) =
         stackSem$read_stack_space init_reduce_state + 1`
           by fs [Abbr`init_reduce_state`,stack_removeProofTheory.init_reduce_def,
                  stackSemTheory.read_stack_def,stackSemTheory.read_stack_space_def]
     \\ pop_assum (assume_tac o REWRITE_RULE
           [stackSemTheory.read_stack_def,stackSemTheory.read_stack_space_def])
     \\ pop_assum mp_tac \\ asm_rewrite_tac [] \\ pop_assum kall_tac \\ strip_tac
     \\ Cases_on `stack_len` \\ fs [ADD1]
     \\ simp [word_mul_n2w]
     \\ `0 < dimindex (:α) DIV 8` by
      (fs [lab_to_targetProofTheory.mc_conf_ok_def]
       \\ qpat_x_assum `good_dimindex _` mp_tac
       \\ rpt (pop_assum kall_tac)
       \\ rw [good_dimindex_def] \\ simp [])
     \\ rewrite_tac[CONJ_ASSOC]
     \\ simp [MULT_DIV,FST_SND_EQ]
     \\ qpat_x_assum `_ = (_,_)` (assume_tac o GSYM) \\ simp []
     \\ suspend "read_limits"
QED

Resume compile_correct_evalSem[read_limits]:
     rewrite_tac [read_limits_def]
     \\ simp [Abbr`real_max_heap`,data_to_wordTheory.max_heap_limit_def,
              data_to_wordTheory.shift_length_def]
     \\ AP_TERM_TAC \\ simp [stack_removeProofTheory.read_pointers_def]
     \\ simp [Abbr`stack_names_init`,stack_namesProofTheory.make_init_def]
     \\ simp [stack_to_labProofTheory.make_init_def]
     \\ simp [lab_to_targetProofTheory.make_init_def,Abbr`lab_st`]
     \\ simp [FUPDATE_LIST]
     \\ qmatch_goalsub_abbrev_tac `MAP_KEYS fff`
     \\ drule pred_setTheory.BIJ_LINV_BIJ \\ simp []
     \\ strip_tac
     \\ `!m. INJ fff m UNIV` by fs [BIJ_DEF,INJ_DEF]
     \\ `!x. ((2 = fff x) <=> x = find_name c.stack_conf.reg_names 2) /\
             ((3 = fff x) <=> x = find_name c.stack_conf.reg_names 3) /\
             ((4 = fff x) <=> x = find_name c.stack_conf.reg_names 4)` by
      (rpt (qpat_x_assum `BIJ _ _ _` mp_tac) \\ simp [Abbr`fff`]
       \\ rpt (pop_assum kall_tac) \\ metis_tac [PERMUTE_IMP_LINV])
     \\ `∀r. r = 2 ∨ r = 3 ∨ r = 4 ⇒
            find_name c.stack_conf.reg_names r < mc.target.config.reg_count ∧
            ¬MEM (find_name c.stack_conf.reg_names r)
              mc.target.config.avoid_regs` by
       (qpat_x_assum `mc_init_ok _ _ _` mp_tac
        \\ qpat_x_assum `lab_to_targetProof$mc_conf_ok _` mp_tac
        \\ rpt (pop_assum kall_tac)
        \\ rw[mc_init_ok_def, lab_to_targetProofTheory.mc_conf_ok_def,
              asmTheory.reg_ok_def] \\ simp[])
     \\ asm_rewrite_tac [] \\ csimp [FLOOKUP_MAP_KEYS]
     \\ ASM_SIMP_TAC (srw_ss())
          [FLOOKUP_DRESTRICT, FDOM_DRESTRICT, FDOM_FMAP, FLOOKUP_FUN_FMAP,
           FINITE_DIFF, wordSemTheory.theWord_def]
     \\ fs [targetSemTheory.good_init_state_def]
     \\ qpat_x_assum `target_state_rel mc.target t ms` assume_tac
     \\ fs [asmPropsTheory.target_state_rel_def]
     \\ rpt conj_tac
     \\ first_x_assum match_mp_tac
     \\ qpat_x_assum `names_ok _ _ _` mp_tac
     \\ simp [stack_namesTheory.names_ok_def]
     \\ qmatch_goalsub_abbrev_tac `GENLIST _ k1`
     \\ `?k2. k1 = SUC (SUC (SUC (SUC (SUC k2))))` by
      (`5 <= k1` by fs [Abbr`k1`]
       \\ drule (DECIDE ``5 <= n ==> n = SUC (SUC (SUC (SUC (SUC (n-5)))))``)
       \\ strip_tac \\ asm_exists_tac  \\ simp [])
     \\ pop_assum (fn th => rewrite_tac [th])
     \\ rewrite_tac [GENLIST_CONS]
     \\ simp [ADD1,o_DEF]
QED

Finalise compile_correct_evalSem;

(* every evalSem behaviour is a behaviour of the source semantics *)
Theorem evalSem_determ_SUBSET_semantics_prog[local]:
  source_eval_semProof$to_evalSem_ok r s ∧
  ¬semantics$semantics_prog s env prog Fail ⇒
  evalSem$semantics_determ
    (source_eval_semProof$to_evalSem r (s with ptr_eq_oracle := po)) env prog ⊆
  semantics$semantics_prog s env prog
Proof
  strip_tac
  \\ drule_all source_eval_semProofTheory.to_evalSem_semantics
  \\ rw [SUBSET_DEF, IN_DEF, evalSemTheory.semantics_def]
  \\ first_x_assum irule
  \\ first_x_assum $ irule_at Any
QED

Theorem semantics_prog_Fail_evalSem[local]:
  source_eval_semProof$to_evalSem_ok r s ∧
  ¬semantics$semantics_prog s env prog Fail ⇒
  ¬evalSem$semantics (source_eval_semProof$to_evalSem r s) env prog Fail
Proof
  metis_tac [SUBSET_DEF, IN_DEF, source_eval_semProofTheory.to_evalSem_semantics]
QED

Theorem to_evalSem_add_eval_state[local,simp]:
  source_eval_semProof$to_evalSem r (add_eval_state ev s with ptr_eq_oracle := po) =
  source_eval_semProof$to_evalSem r (s with ptr_eq_oracle := po) ∧
  source_eval_semProof$to_evalSem r (add_eval_state ev s) =
  source_eval_semProof$to_evalSem r s
Proof
  Cases_on ‘ev’
  \\ simp [add_eval_state_def, source_eval_semProofTheory.to_evalSem_def]
QED

Theorem prim_sem_env_eval_state[local]:
  THE (prim_sem_env ffi) = (s0,env) ⇒ s0.eval_state = NONE
Proof
  rw [primSemEnvTheory.prim_sem_env_eq] \\ simp []
QED

Theorem compile_correct':
  compile (asm_conf:asm_config) (c:config) prog = SOME (bytes,bitmaps,c') ⇒
   let (s,env) = THE (prim_sem_env (ffi:'ffi ffi_state)) in
   ¬semantics_prog s env prog Fail ∧
   backend_config_ok asm_conf c ∧ lab_to_targetProof$mc_conf_ok (mc:('a,'b,'c) machine_config) ∧ mc_init_ok asm_conf c mc ∧
   installed bytes cbspace bitmaps data_sp c'.lab_conf.ffi_names (heap_regs c.stack_conf.reg_names) mc
      c'.lab_conf.shmem_extra ms ⇒
   ∃po.
     machine_sem (mc:(α,β,γ) machine_config) ffi ms ⊆
       extend_with_resource_limit'
         (is_safe_for_space (:'a) ffi po asm_conf c prog (read_limits asm_conf c mc ms))
         (semantics$semantics_determ (s with ptr_eq_oracle := po) env prog)
Proof
  rw [] \\ pairarg_tac \\ fs [] \\ rw []
  \\ drule prim_sem_env_eval_state \\ strip_tac
  \\ mp_tac (compile_correct_evalSem |> Q.INST [`ev` |-> `NONE`]
             |> SIMP_RULE bool_ss [opt_eval_config_wf_def, OPTION_MAP_DEF])
  \\ fs [semantics_prog_Fail_evalSem, source_eval_semProofTheory.to_evalSem_ok_def,
         source_eval_semProofTheory.semantics_determ_to_evalSem_NONE]
QED

Theorem compile_correct_no_eval[local] = compile_correct'

Theorem extend_with_resource_limit_MONO =
  extend_with_resource_limit'_MONO |> Q.INST [`b` |-> `F`]
    |> REWRITE_RULE [extend_with_resource_limit'_def]

Theorem compile_correct_determ:
  compile (asm_conf:asm_config) (c:config) prog = SOME (bytes,bitmaps,c') ⇒
   let (s,env) = THE (prim_sem_env (ffi:'ffi ffi_state)) in
   ¬semantics_prog s env prog Fail ∧
   backend_config_ok asm_conf c ∧ lab_to_targetProof$mc_conf_ok (mc:('a,'b,'c) machine_config) ∧ mc_init_ok asm_conf c mc ∧
   installed bytes cbspace bitmaps data_sp c'.lab_conf.ffi_names
        (heap_regs c.stack_conf.reg_names) mc
        c'.lab_conf.shmem_extra ms ⇒
   ∃po.
     machine_sem (mc:(α,β,γ) machine_config) ffi ms ⊆
       extend_with_resource_limit (semantics$semantics_determ (s with ptr_eq_oracle := po) env prog)
Proof
  rw [] \\ pairarg_tac \\ fs [] \\ rw []
  \\ mp_tac compile_correct_no_eval \\ fs []
  \\ strip_tac \\ qexists_tac `po`
  \\ match_mp_tac SUBSET_TRANS
  \\ asm_exists_tac
  \\ fs [extend_with_resource_limit'_SUBSET]
QED

Theorem compile_correct:
  compile (asm_conf:asm_config) (c:config) prog = SOME (bytes,bitmaps,c') ⇒
   let (s,env) = THE (prim_sem_env (ffi:'ffi ffi_state)) in
   ¬semantics_prog s env prog Fail ∧
   backend_config_ok asm_conf c ∧ lab_to_targetProof$mc_conf_ok (mc:('a,'b,'c) machine_config) ∧ mc_init_ok asm_conf c mc ∧
   installed bytes cbspace bitmaps data_sp c'.lab_conf.ffi_names
        (heap_regs c.stack_conf.reg_names) mc
        c'.lab_conf.shmem_extra ms ⇒
   machine_sem (mc:(α,β,γ) machine_config) ffi ms ⊆
     extend_with_resource_limit (semantics_prog s env prog)
Proof
  rw [] \\ pairarg_tac \\ fs [] \\ rw []
  \\ drule prim_sem_env_eval_state \\ strip_tac
  \\ ‘source_eval_semProof$to_evalSem_ok NONE s’
    by simp [source_eval_semProofTheory.to_evalSem_ok_def]
  \\ mp_tac (compile_correct_evalSem |> Q.INST [`ev` |-> `NONE`]
             |> SIMP_RULE bool_ss [opt_eval_config_wf_def, OPTION_MAP_DEF])
  \\ fs [semantics_prog_Fail_evalSem]
  \\ strip_tac
  \\ irule SUBSET_TRANS \\ first_x_assum $ irule_at Any
  \\ irule SUBSET_TRANS \\ irule_at Any extend_with_resource_limit'_SUBSET
  \\ irule extend_with_resource_limit_MONO
  \\ irule evalSem_determ_SUBSET_semantics_prog \\ simp []
QED

Theorem semantics_determ_sing:
  ?x. semantics$semantics_determ s env prog = { x }
Proof
  fs [EXTENSION,IN_DEF]
  \\ metis_tac [semanticsPropsTheory.semantics_determ_total,
             semanticsPropsTheory.semantics_determ_deterministic]
QED

Theorem compile_correct_is_safe_for_space:
  compile (asm_conf:asm_config) (c:config) prog = SOME (bytes,bitmaps,c') ⇒
  (∀po. is_safe_for_space (:'a) ffi po asm_conf c prog (stack_limit,heap_limit)) ⇒
  (read_limits asm_conf c mc ms) = (stack_limit,heap_limit) ⇒
  let (s,env) = THE (prim_sem_env (ffi:'ffi ffi_state)) in
  ¬semantics_prog s env prog Fail ∧
  backend_config_ok asm_conf c ∧ lab_to_targetProof$mc_conf_ok (mc:('a,'b,'c) machine_config) ∧ mc_init_ok asm_conf c mc ∧
  installed bytes cbspace bitmaps data_sp c'.lab_conf.ffi_names
       (heap_regs c.stack_conf.reg_names) mc
       c'.lab_conf.shmem_extra ms ⇒
  machine_sem (mc:(α,β,γ) machine_config) ffi ms ⊆
  semantics_prog s env prog
Proof
  rw [] \\ pairarg_tac \\ fs [] \\ rw []
  \\ drule prim_sem_env_eval_state \\ strip_tac
  \\ ‘source_eval_semProof$to_evalSem_ok NONE s’
    by simp [source_eval_semProofTheory.to_evalSem_ok_def]
  \\ mp_tac (compile_correct_evalSem |> Q.INST [`ev` |-> `NONE`]
             |> SIMP_RULE bool_ss [opt_eval_config_wf_def, OPTION_MAP_DEF])
  \\ fs [semantics_prog_Fail_evalSem]
  \\ strip_tac
  \\ qpat_x_assum `∀po. is_safe_for_space _ _ _ _ _ _ _` (qspec_then `po` assume_tac)
  \\ gvs [extend_with_resource_limit'_def]
  \\ irule SUBSET_TRANS \\ first_x_assum $ irule_at Any
  \\ irule evalSem_determ_SUBSET_semantics_prog \\ simp []
QED

Definition the_EvalDecs_def:
  the_EvalDecs (EvalDecs x) = x
End

Theorem compile_correct_eval:
  compile asm_conf c prog = SOME (bytes,bitmaps,c') ⇒
   let (s0,env) = THE (prim_sem_env (ffi: 'ffi ffi_state)) in
   ¬semantics_prog (add_eval_state ev s0) env prog Fail ∧ backend_config_ok asm_conf c ∧
   lab_to_targetProof$mc_conf_ok (mc:('a,'b,'c) machine_config) ∧ mc_init_ok asm_conf c mc ∧ opt_eval_config_wf (:'a) asm_conf c' ev ∧
   installed bytes cbspace bitmaps data_sp c'.lab_conf.ffi_names
     (heap_regs c.stack_conf.reg_names) mc
     c'.lab_conf.shmem_extra ms ⇒
     machine_sem mc ffi ms ⊆
       extend_with_resource_limit
         (semantics_prog (add_eval_state ev s0) env prog)
Proof
  fs [LET_THM] \\ pairarg_tac \\ rw []
  \\ drule prim_sem_env_eval_state \\ strip_tac
  \\ drule_all to_evalSem_ok_add_eval_state \\ strip_tac
  \\ drule_all semantics_prog_Fail_evalSem \\ simp [] \\ strip_tac
  \\ mp_tac compile_correct_evalSem
  \\ simp [] \\ strip_tac
  \\ irule SUBSET_TRANS \\ first_x_assum $ irule_at Any
  \\ irule SUBSET_TRANS \\ irule_at Any extend_with_resource_limit'_SUBSET
  \\ irule extend_with_resource_limit_MONO
  \\ drule_all evalSem_determ_SUBSET_semantics_prog \\ simp []
QED
