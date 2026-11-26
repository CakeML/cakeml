(*
  Correctness of the x64 instance of labLang: x64_unpack preserves the
  semantics of a program of the target-neutral instance, and the x64
  assembler implements the x64 instance.
*)
Theory lab_x64Proof
Ancestors
  labSem labProps lab_mapProps lab_x64 asm_x64 lab_to_target
  lab_to_targetProof x64_target x64_targetProof targetSem targetProps asmProps
Libs
  preamble blastLib

(* -- x64_unpack preserves the semantics -- *)

Theorem asm_isem_flags:
  asm_isem i (ds with flags := fl) =
  OPTION_MAP (λd. d with flags := fl) (asm_isem i (ds:'a dstate))
Proof
  Cases_on `i`
  >~ [`Arith a`]
  >- (
    `∀ri. ri_val ri (ds with flags := fl) = ri_val ri ds`
      by (Cases \\ simp[ri_val_def])
    \\ Cases_on `a`
    \\ simp[asm_isem_def, arith_sem_def, get_reg_def, get_word_def, set_reg_def]
    \\ rw[] \\ rpt TOP_CASE_TAC \\ gvs[])
  >~ [`Mem m _ a`]
  >- (
    Cases_on `m` \\ Cases_on `a`
    \\ simp[asm_isem_def, mem_sem_def, eff_addr_def, get_reg_def, get_word_def,
            set_reg_def]
    \\ rw[] \\ rpt TOP_CASE_TAC \\ gvs[])
  >~ [`FP f`]
  >- (
    Cases_on `f`
    \\ simp[asm_isem_def, fp_sem_def, get_fp_def, set_fp_def, get_reg_def,
            get_word_def, set_reg_def]
    \\ rw[] \\ rpt TOP_CASE_TAC \\ gvs[])
  \\ simp[asm_isem_def, set_reg_def]
QED

Theorem x64_isem_not_flags:
  ¬sets_flags x ∧ x ≠ XNop ⇒
  x64_isem x ds = OPTION_MAP (λd. d with flags := FEMPTY) (asm_isem (x64_to_asm x) ds)
Proof
  Cases_on `x` \\ simp[sets_flags_def, x64_isem_def]
QED

Theorem inst_sim_x64:
  inst_sim asm_instance x64_instance asm_to_x64
Proof
  rw[inst_sim_def, asm_instance_def, x64_instance_def]
  \\ Cases_on `asm_to_x64 i = XNop`
  >- (
    Cases_on `i` \\ gvs[asm_to_x64_def]
    >- (qexists_tac `fl` \\ simp[x64_isem_def, asm_isem_def])
    \\ Cases_on `a` \\ gvs[asm_to_x64_def, AllCaseEqs()])
  \\ qexists_tac `FEMPTY`
  \\ simp[x64_isem_not_flags, asm_isem_flags]
  \\ Cases_on `asm_isem i ds` \\ simp[]
QED

Theorem x64_cmp_inst_cond:
  (asm_cond (c,r,ri) ds = NONE ⇒
   x64_isem (x64_cmp_inst c r ri) (ds with flags := fl) = NONE) ∧
  (asm_cond (c,r,ri) ds = SOME b ⇒
   ∃fl1. x64_isem (x64_cmp_inst c r ri) (ds with flags := fl) =
           SOME (ds with flags := fl1) ∧
         cc_holds (cmp_cc c) fl1 = SOME b)
Proof
  `∀ri. ri_val ri (ds with flags := fl) = ri_val ri ds`
    by (Cases \\ simp[ri_val_def])
  \\ Cases_on `c`
  \\ simp[asm_cond_def, x64_cmp_inst_def, x64_isem_def, get_reg_def]
  \\ Cases_on `FLOOKUP ds.regs r` \\ simp[]
  \\ rename1 `FLOOKUP _ _ = SOME x`
  \\ Cases_on `ri_val ri ds` \\ simp[]
  \\ rename1 `ri_val _ _ = SOME y`
  \\ Cases_on `x` \\ Cases_on `y`
  \\ simp[x64_flags_def, wordSemTheory.word_cmp_def]
  \\ rw[]
  \\ simp[dstate_component_equality, cc_holds_sub_flags, cc_holds_and_flags,
          asmTheory.word_cmp_def]
  \\ simp[cc_holds_def, cmp_cc_def, FLOOKUP_UPDATE]
QED

Theorem block_label_x64_block[simp]:
  block_label (x64_block b) = block_label b
Proof
  Cases_on `b` \\ simp[x64_block_def, block_label_def]
QED

Theorem block_sim_x64:
  block_sim (:'ffi) asm_instance x64_instance x64_block cmp
Proof
  rw[block_sim_def] \\ qexists_tac `0` \\ simp[]
  \\ Cases_on `bl` \\ rename1 `Block lo body t`
  \\ fs[x64_block_def, step_block_def, run_body_append]
  \\ Cases_on `run_body x64_instance (MAP (instr_map asm_to_x64) body)
                 (tr_state x64_block cmp FEMPTY s)`
  \\ rename1 `_ = (r0, t0)`
  \\ qspecl_then [`body`,`clear_flags s`,`FEMPTY`,`r0`,`t0`] mp_tac
       (MATCH_MP run_body_tr inst_sim_x64 |> Q.GEN `f` |> Q.ISPEC `x64_block`)
  \\ impl_tac >- simp[clear_flags_def]
  \\ strip_tac \\ gvs[]
  \\ Cases_on `r0` \\ gvs[]
  >- (
    Cases_on `t`
    >~ [`CondGoto j l`]
    >- (
      PairCases_on `j`
      \\ gvs[x64_term_pre_def, term_map_def, run_body_def, exec_instr_def,
             step_term_def, x64_instance_def, asm_instance_def]
      \\ Cases_on `asm_cond (j0,j1,j2) s1.ds`
      >- (
        drule (CONJUNCT1 x64_cmp_inst_cond)
        \\ disch_then (qspec_then `fl1` assume_tac) \\ gvs[])
      \\ drule (CONJUNCT2 x64_cmp_inst_cond)
      \\ disch_then (qspec_then `fl1` strip_assume_tac) \\ gvs[x64_cond_def]
      \\ Cases_on `x` \\ gvs[goto_def, dec_clock_def, AllCaseEqs()]
      \\ metis_tac[])
    \\ gvs[x64_term_pre_def, run_body_def]
    \\ drule_at (Pos last) (Q.ISPEC `asm_instance` (Q.GEN `IP` step_term_tr))
    \\ simp[] \\ metis_tac[])
  \\ metis_tac[]
QED

(* -- the x64 assembler implements the x64 instance -- *)

(* x64 code has no alignment, and every byte is the last byte of some
   encoding (a mov of a 64-bit immediate) *)
Theorem x64_encoded_bytes_in_mem:
  a ∈ md ⇒ encoded_bytes_in_mem x64_config a m md
Proof
  rw[encoded_bytes_in_mem_def]
  \\ qabbrev_tac `c = (w2w (m a) << 56 || 0x100000000w) : word64`
  \\ `(63 >< 31) c ≠ (0w:33 word) ∧ c ≠ 0w ∧ (63 >< 56) c = m a`
       by (unabbrev_all_tac \\ BBLAST_TAC)
  \\ qexistsl_tac [`Inst (Const 0 (w2i c))`, `9`]
  \\ simp[x64_config_def, x64_enc_def, x64_ast_def, total_num2Zreg_def,
          integer_wordTheory.i2w_w2i, x64_encode_def,
          x64Theory.encode_def, x64Theory.e_ModRM_def, x64Theory.e_opsize_def,
          x64Theory.rex_prefix_def, x64Theory.e_opc_def, x64Theory.e_imm64_def,
          x64Theory.e_opsize_imm_def, x64Theory.Zsize_width_def]
  \\ simp[miscTheory.bytes_in_memory_def]
QED

(* the asserts form of x64_code_correct gives steps of the machine *)
Theorem x64_code_correct_evaluate:
  x64_code_correct bs s1 ms Q ∧ mc.target = x64_target ∧
  target_state_rel x64_target s1 ms ∧ s1.mem_domain = mem_addresses mc ∧
  bytes_in_memory s1.pc bs s1.mem s1.mem_domain ∧ bs ≠ [] ∧
  (∀k. k < LENGTH bs ⇒ ¬MEM (s1.pc + n2w k) mc.ffi_entry_pcs) ∧
  (∀ms. Q ms ⇒ x64_ok ms) ⇒
  ∃n ms'. 0 < n ∧
          (∀k. evaluate mc (ffi:'ffi ffi_state) (k + n) ms =
               evaluate mc ffi k ms') ∧ Q ms'
Proof
  rw[x64_code_correct_def]
  \\ first_x_assum (qspec_then `K I` mp_tac)
  \\ impl_tac >- simp[interference_ok_def]
  \\ strip_tac
  \\ qexists_tac `n + 1` \\ simp[]
  \\ ho_match_mp_tac (GEN_ALL evaluate_EQ_evaluate_lemma)
  \\ qexistsl_tac [`s1.pc`, `s1.mem_domain`, `bs`]
  \\ `x64_config.code_alignment = 0` by simp[x64_config_def]
  \\ gvs[x64_target_def, target_state_rel_def]
  \\ `0 < LENGTH bs` by (Cases_on `bs` \\ fs[])
  \\ `s1.pc ∈ mem_addresses mc`
       by (drule bytes_in_memory_in_domain
           \\ disch_then (qspec_then `0` mp_tac) \\ simp[])
  \\ `¬MEM s1.pc mc.ffi_entry_pcs`
       by (first_x_assum (qspec_then `0` mp_tac) \\ simp[])
  \\ sg `bytes_in_memory s1.pc bs ms.MEM (mem_addresses mc DIFF set mc.ffi_entry_pcs)`
  >- (
    irule bytes_in_memory_DIFF
    \\ qexistsl_tac [`mem_addresses mc`, `set mc.ffi_entry_pcs`] \\ simp[]
    \\ conj_tac >- (simp[IN_DISJOINT] \\ metis_tac[])
    \\ irule bytes_in_memory_change_mem \\ qexists_tac `s1.mem` \\ simp[]
    \\ rpt strip_tac
    \\ drule bytes_in_memory_in_domain \\ disch_then drule \\ simp[])
  \\ simp[]
  \\ reverse conj_tac >- (qexists_tac `0` \\ simp[])
  \\ rpt strip_tac
  \\ irule x64_encoded_bytes_in_mem
  \\ drule bytes_in_memory_in_domain \\ disch_then (qspec_then `j` mp_tac)
  \\ simp[]
QED

Theorem cond_correct_x64:
  cond_correct (:'ffi) x64_target x64_flag_rel x64_instance x64_assembler
Proof
  rw[cond_correct_def, x64_assembler_def, x64_instance_def, x64_cond_def]
  \\ drule_all x64_jcc_correct \\ strip_tac
  \\ drule x64_code_correct_evaluate
  \\ simp[x64_jcc_enc_length]
  \\ disch_then (qspecl_then [`mc`,`ffi`] mp_tac)
  \\ impl_tac
  >- (
    `LENGTH (x64_jcc_enc j off) = 6` by simp[x64_jcc_enc_length]
    \\ rpt strip_tac \\ gvs[target_state_rel_def, x64_target_def])
  \\ simp[]
QED

(* nop padding keeps the flags *)
Theorem x64_nops_evaluate:
  ∀m t ms.
    mc.target = x64_target ∧ target_state_rel x64_target t ms ∧
    t.mem_domain = mem_addresses mc ∧
    bytes_in_memory t.pc (FLAT (REPLICATE m (x64_enc (Inst Skip)))) t.mem
      t.mem_domain ∧
    (∀k. k < m ⇒ ¬MEM (t.pc + n2w k) mc.ffi_entry_pcs) ⇒
    ∃n ms'. (∀k. evaluate mc (ffi:'ffi ffi_state) (k + n) ms =
                 evaluate mc ffi k ms') ∧
            target_state_rel x64_target (t with pc := t.pc + n2w m) ms' ∧
            ms'.EFLAGS = ms.EFLAGS
Proof
  `x64_enc (Inst Skip) = [0x90w]`
    by simp[x64_enc_def, x64_ast_def, x64_encode_def, x64Theory.encode_def]
  \\ Induct \\ rw[]
  >- (qexistsl_tac [`0`, `ms`] \\ simp[])
  \\ `bytes_in_memory t.pc (x64_enc (Inst Skip)) t.mem t.mem_domain`
       by (qpat_x_assum `bytes_in_memory _ (_::_) _ _` mp_tac
           \\ simp[miscTheory.bytes_in_memory_def])
  \\ drule_all x64_nop_correct \\ strip_tac
  \\ drule x64_code_correct_evaluate \\ simp[]
  \\ disch_then (qspecl_then [`mc`,`ffi`] mp_tac)
  \\ impl_tac
  >- (
    rw[] \\ gvs[target_state_rel_def, x64_target_def]
    \\ first_x_assum (qspec_then `0` mp_tac) \\ simp[])
  \\ strip_tac
  \\ first_x_assum (qspecl_then [`t with pc := t.pc + 1w`, `ms'`] mp_tac)
  \\ impl_tac
  >- (
    gvs[miscTheory.bytes_in_memory_def] \\ rpt strip_tac
    \\ qpat_x_assum `∀k. k < SUC m ⇒ _` (qspec_then `SUC k` mp_tac)
    \\ simp[ADD1, GSYM word_add_n2w])
  \\ strip_tac
  \\ qexistsl_tac [`n + n'`, `ms''`]
  \\ gvs[ADD1, GSYM word_add_n2w]
  \\ rpt strip_tac
  \\ qpat_x_assum `∀k. evaluate mc ffi (k + n) ms = _`
       (qspec_then `k + n'` mp_tac)
  \\ simp[]
QED

Theorem x64_flag_rel_x64_flags:
  x64_flags test x y = SOME fl ∧
  word_loc_val p labs x = SOME a ∧ word_loc_val p labs y = SOME b ∧
  (∀n q. lab_lookup n 0 labs = SOME q ⇒ EVEN q) ∧ (1w && p) = 0w ∧
  x64_flag_rel (if test then and_flags a b else sub_flags a b) ms ⇒
  x64_flag_rel fl ms
Proof
  Cases_on `x` \\ Cases_on `y`
  \\ rw[x64_flags_def, word_loc_val_def, AllCaseEqs()]
  \\ gvs[x64_flag_rel_def, and_flags_def, FLOOKUP_UPDATE]
  \\ irule EVEN_add_AND \\ metis_tac[]
QED

(* an x64 instruction followed by nop padding *)
Theorem x64_code_nops_evaluate:
  x64_code_correct bs t ms
    (λms'. target_state_rel x64_target (t with pc := t.pc + n2w (LENGTH bs)) ms' ∧
           R ms') ∧
  mc.target = x64_target ∧ target_state_rel x64_target t ms ∧
  t.mem_domain = mem_addresses mc ∧ bs ≠ [] ∧
  bytes_in_memory t.pc (bs ++ FLAT (REPLICATE m (x64_enc (Inst Skip)))) t.mem
    t.mem_domain ∧
  (∀k. k < LENGTH bs + m ⇒ ¬MEM (t.pc + n2w k) mc.ffi_entry_pcs) ⇒
  ∃n ms'. (∀k. evaluate mc (ffi:'ffi ffi_state) (k + n) ms =
               evaluate mc ffi k ms') ∧
          target_state_rel x64_target (t with pc := t.pc + n2w (LENGTH bs + m))
            ms' ∧
          ∃ms1. R ms1 ∧ ms'.EFLAGS = ms1.EFLAGS
Proof
  strip_tac \\ fs[miscTheory.bytes_in_memory_APPEND]
  \\ drule x64_code_correct_evaluate
  \\ disch_then (qspecl_then [`mc`,`ffi`] mp_tac)
  \\ impl_tac
  >- (
    simp[target_state_rel_def, x64_target_def] \\ rpt strip_tac
    \\ first_x_assum (qspec_then `k` mp_tac) \\ simp[])
  \\ strip_tac
  \\ qspecl_then [`m`,`t with pc := t.pc + n2w (LENGTH bs)`,`ms'`] mp_tac
       x64_nops_evaluate
  \\ impl_tac
  >- (
    gvs[] \\ rpt strip_tac
    \\ qpat_x_assum `∀k. k < m + LENGTH bs ⇒ _`
         (qspec_then `LENGTH bs + k` mp_tac)
    \\ simp[GSYM word_add_n2w])
  \\ strip_tac
  \\ qexistsl_tac [`n + n'`, `ms''`] \\ gvs[GSYM word_add_n2w]
  \\ conj_tac
  >- (
    rpt strip_tac
    \\ qpat_x_assum `∀k. evaluate mc ffi (k + n) ms = _`
         (qspec_then `k + n'` mp_tac)
    \\ simp[])
  \\ metis_tac[]
QED

Theorem dstate_rel_flags_pc[simp]:
  dstate_rel p labs (ds with flags := fl) t = dstate_rel p labs ds t ∧
  dstate_rel p labs ds (t with pc := x) = dstate_rel p labs ds t
Proof
  simp[dstate_rel_def]
QED

Theorem inst_correct_x64:
  inst_correct (:'ffi) x64_target x64_flag_rel x64_instance x64_assembler
Proof
  rw[inst_correct_def, x64_assembler_def, x64_instance_def]
  \\ `x64_target.config.encode = x64_enc` by simp[x64_target_def, x64_config_def]
  \\ `x64_enc (Inst Skip) = [0x90w]`
       by simp[x64_enc_def, x64_ast_def, x64_encode_def, x64Theory.encode_def]
  \\ Cases_on `i = XNop`
  >- (
    gvs[x64_isem_def, asm_x64_enc_def, x64_to_asm_def]
    \\ qspecl_then [`SUC m`,`t`,`ms`] mp_tac x64_nops_evaluate
    \\ impl_tac >- gvs[REPLICATE]
    \\ strip_tac
    \\ qexistsl_tac [`n`, `t with pc := t.pc + n2w (SUC m)`, `ms'`]
    \\ gvs[x64_flag_rel_def, ADD1])
  \\ Cases_on `sets_flags i`
  >- (
    `bytes_in_memory t.pc (asm_x64_enc i) t.mem t.mem_domain`
         by fs[miscTheory.bytes_in_memory_APPEND]
    \\ sg `∃R. x64_code_correct (asm_x64_enc i) t ms
                (λms'. target_state_rel x64_target
                         (t with pc := t.pc + n2w (LENGTH (asm_x64_enc i))) ms' ∧
                       R ms') ∧
              ∀ms1. R ms1 ⇒ x64_flag_rel ds'.flags ms1`
    >- (
      Cases_on `i` \\ gvs[sets_flags_def, x64_isem_def, AllCaseEqs()]
      \\ `word_loc_val p labs x = SOME (t.regs n)`
           by (fs[dstate_rel_def, get_reg_def] \\ res_tac)
      \\ `word_loc_val p labs y = SOME (reg_imm r t)`
           by (Cases_on `r`
               \\ gvs[ri_val_def, dstate_rel_def, asmSemTheory.reg_imm_def,
                      asmSemTheory.read_reg_def, word_loc_val_def]
               \\ res_tac)
      >- (
        qexists_tac `x64_flag_rel (sub_flags (t.regs n) (reg_imm r t))`
        \\ qspecl_then [`n`,`r`,`t`,`ms`] mp_tac
             (Q.GENL [`x`,`ri`,`s1`,`ms`] x64_cmp_correct)
        \\ simp[] \\ strip_tac \\ simp[] \\ rpt strip_tac
        \\ irule (SIMP_RULE bool_ss [] (Q.INST [`test` |-> `F`] x64_flag_rel_x64_flags))
        \\ metis_tac[])
      \\ qexists_tac `x64_flag_rel (and_flags (t.regs n) (reg_imm r t))`
      \\ qspecl_then [`n`,`r`,`t`,`ms`] mp_tac
           (Q.GENL [`x`,`ri`,`s1`,`ms`] x64_test_correct)
      \\ simp[] \\ strip_tac \\ simp[] \\ rpt strip_tac
      \\ irule (SIMP_RULE bool_ss [] (Q.INST [`test` |-> `T`] x64_flag_rel_x64_flags))
      \\ metis_tac[])
    \\ `∃fl. ds' = ds with flags := fl`
         by (Cases_on `i` \\ gvs[sets_flags_def, x64_isem_def, AllCaseEqs()]
             \\ metis_tac[])
    \\ `asm_x64_enc i ≠ []`
         by (Cases_on `i`
             \\ gvs[sets_flags_def, asm_x64_enc_def, x64_enc_list_def]
             \\ CASE_TAC \\ simp[x64_dec_fail_def])
    \\ gvs[]
    \\ qspecl_then [`asm_x64_enc i`,`t`,`ms`,`R`,`mc`,`m`] mp_tac
         (Q.GENL [`bs`,`t`,`ms`,`R`,`mc`,`m`] x64_code_nops_evaluate)
    \\ impl_tac >- (simp[] \\ rpt strip_tac \\ res_tac \\ fs[])
    \\ strip_tac
    \\ qexistsl_tac [`n`, `t with pc := t.pc + n2w (LENGTH (asm_x64_enc i) + m)`,
                     `ms'`]
    \\ gvs[] \\ res_tac \\ fs[x64_flag_rel_def])
  \\ gvs[x64_isem_not_flags, asm_x64_enc_not_flags, asm_x64_ok_not_flags]
  \\ Q.ISPECL_THEN [`x64_target`] mp_tac (GEN_ALL inst_correct_asm)
  \\ simp[inst_correct_def, asm_instance_def, asm_assembler_def]
  \\ disch_then (qspecl_then [`mc`,`x64_to_asm i`,`m`,`ds`,`d`,`t`,`ms`,`p`,
                              `labs`,`ffi`] mp_tac)
  \\ impl_tac >- (gvs[] \\ simp[x64_target_def] \\ first_assum ACCEPT_TAC)
  \\ simp[]
QED

Theorem assembler_ok_x64:
  assembler_ok x64_config x64_assembler
Proof
  simp[lab_to_target_layoutProofTheory.assembler_ok_def, x64_config_def]
QED

(* -- the composition: assembling x64_unpack code with the x64 assembler
      implements the target-neutral semantics of code -- *)

Theorem tr_state_make_init:
  tr_state f cmp FEMPTY
    (make_init mc_conf ffi t m dm sdm ms code comp cbpos cbspace coracle) =
  make_init mc_conf ffi t m dm sdm ms (map_blocks f code) cmp cbpos cbspace
    ((I ## map_blocks f) o coracle)
Proof
  simp[tr_state_def, make_init_def]
  \\ Cases_on `code` \\ simp[map_blocks_def, start_pc_def]
  \\ rename1 `map_sec f sec` \\ Cases_on `sec` \\ simp[map_sec_def, start_pc_def]
QED

Theorem x64_semantics_compile:
  mc_conf_ok mc_conf ∧
  mc_conf.target = x64_target ∧
  (no_share_mem_inst (x64_unpack code) ⇒
     (∀k. no_share_mem_inst (x64_unpack (SND (coracle k)))) ∧
     (FST (coracle 0)).labels = c'.labels ∧
     (FST (coracle 0)).pos = LENGTH bytes ∧
     (FST (coracle 0)).ffi_names = SOME mc_conf.ffi_names) ∧
  c.labels = LN ∧ c.pos = 0 ∧
  assemble x64_assembler mc_conf.target.config c (x64_unpack code) =
    SOME (bytes,c') ∧
  c'.ffi_names = SOME mc_conf.ffi_names ∧
  good_init_state mc_conf ms bytes cbspace t m dm sdm ∧
  mmio_pcs_min_index mc_conf.ffi_names = SOME i ∧
  MAP (λrec. w2n (mc_conf.target.get_pc ms) + rec.entry_pc) c'.shmem_extra =
    DROP i (MAP w2n mc_conf.ffi_entry_pcs) ∧
  mc_conf.mmio_info = ZIP (GENLIST (λindex. index + i) (LENGTH c'.shmem_extra),
                            (MAP (λrec. (rec.nbytes, Addr rec.addr_reg rec.addr_off,
                              rec.reg, n2w rec.exit_pc + mc_conf.target.get_pc ms))
                                 c'.shmem_extra)) ∧
  no_install_or_no_share_mem (x64_unpack code) mc_conf.ffi_names ∧
  cbspace + LENGTH bytes + ffi_offset * (i + 5) < dimword (:64) ∧
  (∀ffis. c.ffi_names = SOME ffis ⇒ EVERY (λx. ∃s. x = ExtCall s) ffis) ⇒
  implements' T (machine_sem mc_conf (ffi:'ffi ffi_state) ms)
    {asm_semantics
       (make_init mc_conf ffi t m (dm ∩ byte_aligned) (sdm ∩ byte_aligned) ms code
          (λcfg p. assemble x64_assembler mc_conf.target.config cfg
                     (x64_unpack p))
          (mc_conf.target.get_pc ms + n2w (LENGTH bytes)) cbspace coracle)}
Proof
  strip_tac
  \\ `x64_unpack = map_blocks x64_block` by simp[FUN_EQ_THM, x64_unpack_def]
  \\ qmatch_goalsub_abbrev_tac `asm_semantics s0`
  \\ `asm_semantics s0 =
      semantics x64_instance
        (tr_state x64_block (assemble x64_assembler mc_conf.target.config)
           FEMPTY s0)`
       by (irule (GSYM semantics_tr)
           \\ simp[block_sim_x64, Abbr`s0`, make_init_def])
  \\ pop_assum SUBST1_TAC \\ qunabbrev_tac `s0`
  \\ REWRITE_TAC [tr_state_make_init]
  \\ qpat_x_assum `x64_unpack = _` (REWRITE_TAC o single o GSYM)
  \\ irule semantics_compile_gen
  \\ `assembler_ok x64_target.config x64_assembler`
       by simp[x64_target_def, assembler_ok_x64]
  \\ simp[]
  \\ conj_tac >- (qexistsl_tac [`c`,`c'`] \\ gvs[])
  \\ qexists_tac `x64_flag_rel` \\ simp[inst_correct_x64, cond_correct_x64]
QED
