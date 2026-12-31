(*
  Correctness of the arm7 instance of labLang: arm7_unpack preserves the
  semantics of a program of the target-neutral instance, and the arm7
  assembler, which places the literals of the literal loads in literal
  pools, implements the arm7 instance.
*)
Theory lab_arm7Proof
Ancestors
  labSem labProps lab_mapProps lab_arm7 asm_arm7 lab_to_target
  lab_to_target_layoutProof lab_to_targetProof arm7_target arm7_targetProof
  targetSem targetProps asmProps asmSem
Libs
  preamble blastLib

(* -- arm7_unpack preserves the semantics -- *)

Theorem inst_sim_arm7:
  inst_sim asm_instance arm7_instance asm_to_arm7
Proof
  rw[inst_sim_def, asm_instance_def, arm7_instance_def]
  \\ qexists_tac `fl`
  \\ Cases_on `i` \\ rw[asm_to_arm7_def, arm7_isem_def, asm_isem_flags]
  \\ simp[asm_isem_def, set_reg_def]
QED

Theorem block_label_arm7_block[simp]:
  block_label (arm7_block b) = block_label b
Proof
  Cases_on `b` \\ simp[arm7_block_def, block_label_def]
QED

Theorem block_sim_arm7:
  block_sim (:'ffi) asm_instance arm7_instance arm7_block cmp
Proof
  rw[block_sim_def] \\ qexists_tac `0` \\ simp[]
  \\ Cases_on `bl` \\ rename1 `Block lo body t c`
  \\ fs[arm7_block_def, step_block_def]
  \\ Cases_on `run_body arm7_instance (MAP (instr_map asm_to_arm7) body)
                 (tr_state arm7_block cmp FEMPTY s)`
  \\ rename1 `_ = (r0, t0)`
  \\ qspecl_then [`body`,`clear_flags s`,`FEMPTY`,`r0`,`t0`] mp_tac
       (MATCH_MP run_body_tr inst_sim_arm7 |> Q.GEN `f` |> Q.ISPEC `arm7_block`)
  \\ impl_tac >- simp[clear_flags_def]
  \\ strip_tac \\ gvs[]
  \\ Cases_on `r0` \\ gvs[]
  >- (
    drule_at (Pos last) (Q.ISPEC `asm_instance` (Q.GEN `IP` step_term_tr_cond))
    \\ simp[arm7_instance_def, asm_instance_def, asm_cond_flags]
    \\ metis_tac[])
  \\ metis_tac[]
QED

(* -- the literal load runs on the machine -- *)

(* The word of a literal load passes the machine semantics' check of
   the code: it is the last word of the encoding of a constant that has
   no immediate encoding. *)
Theorem LENGTH_arm7_ldr_lit[simp]:
  LENGTH (arm7_ldr_lit r off) = 4
Proof
  simp[arm7_ldr_lit_def, arm7_encode1_def] \\ CASE_TAC \\ simp[arm7_encode_fail_def]
QED

Theorem LENGTH_arm7_encode1[local]:
  LENGTH (arm7_encode1 c i) = 4
Proof
  simp[arm7_encode1_def] \\ CASE_TAC \\ simp[arm7_encode_fail_def]
QED

Theorem arm7_ldr_lit_encoded:
  asm_arm7_ok (ArmLoadLit r w) [off] ∧
  bytes_in_memory a (arm7_ldr_lit r off) m md ⇒
  encoded_bytes_in_mem arm7_config a m md
Proof
  strip_tac \\ drule arm7_ldr_lit_word \\ strip_tac \\ gvs[]
  \\ simp[encoded_bytes_in_mem_def, arm7_config_def]
  \\ qexistsl_tac [`Inst (Const 0 (w2i L))`, `2`]
  \\ gvs[arm7_imm_const_def, arm7_enc_def, integer_wordTheory.i2w_w2i,
         arm7_encode_def, arm7_lit_def, LENGTH_arm7_encode1, DROP_APPEND,
         DROP_LENGTH_TOO_LONG]
QED

Theorem arm7_ldr_lit_mreach:
  mc.target = arm7_target ∧ target_state_rel arm7_target t ms ∧
  t.mem_domain = mem_addresses mc ∧ asm_arm7_ok (ArmLoadLit r w) [off] ∧
  bytes_in_memory t.pc (arm7_ldr_lit r off) t.mem t.mem_domain ∧
  bytes_in_memory (t.pc + i2w off) (arm7_lit w) t.mem t.mem_domain ∧
  (∀k. k < 4 ⇒ ¬MEM (t.pc + n2w k) mc.ffi_entry_pcs) ⇒
  ∃n ms'. 0 < n ∧ mreach mc ffi ms n mc ffi ms' ∧
    target_state_rel arm7_target
      (t with <| regs := (r =+ w) t.regs; pc := t.pc + 4w |>) ms'
Proof
  strip_tac
  \\ drule_all arm7_ldr_lit_correct
  \\ disch_then (qx_choose_then `n` (qspec_then `K I` mp_tac))
  \\ simp[interference_ok_def] \\ strip_tac
  \\ qexists_tac `n + 1` \\ simp[mreach_def]
  \\ ho_match_mp_tac (GEN_ALL evaluate_EQ_evaluate_lemma)
  \\ qexistsl_tac [`t.pc`, `t.mem_domain`, `arm7_ldr_lit r off`]
  \\ `arm7_config.code_alignment = 2` by simp[arm7_config_def]
  \\ gvs[arm7_target_def, target_state_rel_def]
  \\ `t.pc ∈ mem_addresses mc`
       by (`t.pc + n2w 0 ∈ mem_addresses mc` suffices_by simp[]
           \\ irule bytes_in_memory_in_domain
           \\ qexistsl_tac [`arm7_ldr_lit r off`,`t.mem`] \\ fs[])
  \\ `¬MEM t.pc mc.ffi_entry_pcs`
       by (first_x_assum (qspec_then `0` mp_tac) \\ simp[])
  \\ sg `bytes_in_memory t.pc (arm7_ldr_lit r off) ms.MEM
           (mem_addresses mc DIFF set mc.ffi_entry_pcs)`
  >- (
    irule bytes_in_memory_DIFF
    \\ qexistsl_tac [`mem_addresses mc`, `set mc.ffi_entry_pcs`] \\ simp[]
    \\ conj_tac >- (simp[IN_DISJOINT] \\ metis_tac[])
    \\ irule bytes_in_memory_change_mem \\ qexists_tac `t.mem` \\ simp[]
    \\ rpt strip_tac
    \\ `t.pc + n2w n' ∈ mem_addresses mc`
         by (irule bytes_in_memory_in_domain
             \\ qexistsl_tac [`arm7_ldr_lit r off`,`t.mem`] \\ fs[])
    \\ metis_tac[wordsTheory.WORD_ADD_COMM])
  \\ simp[] \\ rpt strip_tac
  \\ irule arm7_ldr_lit_encoded \\ first_assum (irule_at (Pos hd))
  \\ irule bytes_in_memory_SUBSET \\ first_assum (irule_at Any) \\ simp[]
QED

(* -- the arm7 assembler implements the arm7 instance -- *)

Theorem inst_correct_arm7:
  inst_correct (:'ffi) arm7_target (λf ms. T) arm7_instance arm7_assembler
Proof
  rw[inst_correct_def, arm7_assembler_def, arm7_instance_def]
  \\ Cases_on `i`
  >- (
    gvs[arm7_isem_def, asm_arm7_enc_def, asm_arm7_ok_def, asm_arm7_lits_def]
    \\ `arm7_target.config = arm7_config ∧ arm7_config.encode = arm7_enc`
         by simp[arm7_target_def, arm7_config_def]
    \\ Q.ISPECL_THEN [`arm7_target`] mp_tac (GEN_ALL inst_correct_asm)
    \\ simp[inst_correct_def, asm_instance_def, checked_assembler_def,
            asm_assembler_def]
    \\ disch_then (qspecl_then [`mc`,`i'`,`m`,`ds`,`ds'`,`t`,`ms`,`p`,
                                `labs`,`ffi`] mp_tac)
    \\ impl_tac >- (gvs[] \\ first_assum ACCEPT_TAC)
    \\ gvs[])
  (* a literal load: ldr, then the nop padding *)
  \\ rename1 `ArmLoadLit r w`
  \\ gvs[arm7_isem_def, asm_arm7_ok_def, asm_arm7_lits_def, asm_arm7_enc_def]
  \\ qabbrev_tac `nop = arm7_target.config.encode (Inst Skip)`
  \\ `bytes_in_memory t.pc (arm7_ldr_lit r off) t.mem t.mem_domain ∧
      bytes_in_memory (t.pc + 4w) (FLAT (REPLICATE m nop)) t.mem t.mem_domain`
       by fs[bytes_in_memory_APPEND]
  \\ `bytes_in_memory (t.pc + i2w off) (arm7_lit w) t.mem t.mem_domain`
       by fs[WORD_ADD_COMM]
  \\ `∀k. k < 4 ⇒ ¬MEM (t.pc + n2w k) mc.ffi_entry_pcs`
       by (rpt strip_tac
           \\ qpat_x_assum `∀k. _ ⇒ ¬MEM _ _ ∧ _` (qspec_then `k` mp_tac)
           \\ fs[WORD_ADD_COMM])
  \\ `asm_arm7_ok (ArmLoadLit r w) [off]` by simp[asm_arm7_ok_def]
  \\ drule_all (Q.ISPEC `ffi:'ffi ffi_state` (Q.GEN `ffi` arm7_ldr_lit_mreach))
  \\ disch_then (qspec_then `ffi` strip_assume_tac)
  \\ qabbrev_tac `t1 = t with <| regs := (r =+ w) t.regs; pc := t.pc + 4w |>`
  \\ Q.ISPECL_THEN [`mc`,`m`,`t1`,`ms'`,`ffi`] mp_tac nops_mreach
  \\ impl_tac
  >- (
    gvs[Abbr`t1`, Abbr`nop`] \\ rpt strip_tac
    \\ qpat_x_assum `∀k. k < _ + 4 ⇒ _` (qspec_then `k + 4` mp_tac)
    \\ simp[GSYM word_add_n2w])
  \\ strip_tac
  \\ `dstate_rel p labs (set_reg r (Word w) ds) (upd_reg r w t)`
       by (irule dstate_rel_set_reg \\ simp[word_loc_val_def])
  \\ qexistsl_tac [`n + m'`, `t1 with pc := t1.pc + n2w (m * LENGTH nop)`, `ms''`]
  \\ `mreach mc ffi ms (n + m') mc ffi ms''` by metis_tac[mreach_trans]
  \\ gvs[mreach_def, Abbr`t1`, Abbr`nop`, GSYM word_add_n2w, upd_reg_def,
         set_reg_def, dstate_rel_def]
QED

Theorem cond_correct_arm7:
  cond_correct (:'ffi) arm7_target (λf ms. T) arm7_instance arm7_assembler
Proof
  `arm7_instance.cond = asm_instance.cond ∧
   arm7_assembler.cenc = (checked_assembler arm7_target.config).cenc ∧
   arm7_assembler.cok = (checked_assembler arm7_target.config).cok`
    by simp[arm7_instance_def, asm_instance_def, arm7_assembler_def,
            checked_assembler_def, asm_assembler_def, arm7_target_def]
  \\ mp_tac (Q.ISPEC `arm7_target` (Q.GEN `tg` cond_correct_asm))
  \\ simp[cond_correct_def]
QED

Theorem assembler_ok_arm7:
  assembler_ok arm7_config arm7_assembler
Proof
  `enc_ok arm7_target.config`
    by metis_tac[encoder_correct_def, target_ok_def, arm7_encoder_correct]
  \\ drule assembler_ok_asm
  \\ simp[assembler_ok_def, checked_assembler_def, asm_assembler_def,
          arm7_assembler_def, arm7_target_def, FORALL_PROD]
  \\ strip_tac \\ Cases \\ rw[asm_arm7_enc_def, asm_arm7_ok_def]
  \\ gvs[arm7_config_def]
QED

(* -- the composition: assembling arm7_unpack code with the arm7
      assembler implements the target-neutral semantics of code -- *)

Theorem arm7_semantics_compile:
  mc_conf_ok mc_conf ∧
  mc_conf.target = arm7_target ∧
  (no_share_mem_inst (arm7_unpack code) ⇒
     (∀k. no_share_mem_inst (arm7_unpack (SND (coracle k)))) ∧
     (FST (coracle 0)).labels = c'.labels ∧
     (FST (coracle 0)).pos = LENGTH bytes ∧
     (FST (coracle 0)).ffi_names = SOME mc_conf.ffi_names) ∧
  c.labels = FEMPTY ∧ c.pos = 0 ∧
  assemble arm7_assembler mc_conf.target.config c (arm7_unpack code) =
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
  no_install_or_no_share_mem (arm7_unpack code) mc_conf.ffi_names ∧
  cbspace + LENGTH bytes + ffi_offset * (i + 5) < dimword (:32) ∧
  (∀ffis. c.ffi_names = SOME ffis ⇒ EVERY (λx. ∃s. x = ExtCall s) ffis) ⇒
  implements' T (machine_sem mc_conf (ffi:'ffi ffi_state) ms)
    {asm_semantics
       (make_init mc_conf ffi t m (dm ∩ byte_aligned) (sdm ∩ byte_aligned) ms code
          (λcfg p. assemble arm7_assembler mc_conf.target.config cfg
                     (arm7_unpack p))
          (mc_conf.target.get_pc ms + n2w (LENGTH bytes)) cbspace coracle)}
Proof
  strip_tac
  \\ qmatch_goalsub_abbrev_tac `asm_semantics s0`
  \\ `asm_semantics s0 =
      semantics arm7_instance
        (tr_state arm7_block (assemble arm7_assembler mc_conf.target.config)
           FEMPTY s0)`
       by (irule (GSYM semantics_tr)
           \\ simp[block_sim_arm7, Abbr`s0`, make_init_def, arm7_unpack_def])
  \\ pop_assum SUBST1_TAC \\ qunabbrev_tac `s0`
  \\ REWRITE_TAC [tr_state_make_init]
  \\ irule semantics_compile_gen
  \\ `assembler_ok arm7_target.config arm7_assembler`
       by simp[arm7_target_def, assembler_ok_arm7]
  \\ gvs[arm7_unpack_def]
  \\ qexistsl_tac [`arm7_assembler`,`c`,`c'`,`λf ms. T`]
  \\ gvs[inst_correct_arm7, cond_correct_arm7]
QED
