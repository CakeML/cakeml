(*
  For MIPS, prove that the compiler configuration is well formed, and
  instantiate the compiler correctness theorem.
*)
Theory mips_configProof
Ancestors
  backendProof mips_config lab_to_targetProof[qualified]
  mips_targetProof
Libs
  preamble blastLib

Definition is_mips_machine_config_def:
  is_mips_machine_config mc ⇔
  mc.target = mips_target ∧
  mc.len_reg =5  ∧
  mc.ptr_reg = 4 ∧
  mc.len2_reg =7  ∧
  mc.ptr2_reg = 6 ∧
  mc.callee_saved_regs = [21;22;23]
End

val names_tac =
  simp[tlookup_bij_iff, mips_backend_config_def, mips_names_def,
       FRANGE_FUPDATE, DOMSUB_FUPDATE_THM] \\ EVAL_TAC
  \\ REWRITE_TAC[SUBSET_DEF] \\ EVAL_TAC
  \\ rpt strip_tac \\ rveq \\ EVAL_TAC

Theorem mips_backend_config_ok:
    backend_config_ok mips_config mips_backend_config
Proof
  simp[backend_config_ok_def]>>rw[]>>TRY(EVAL_TAC>>NO_TAC)
  >- (fs[mips_backend_config_def] \\ EVAL_TAC)
  >- (EVAL_TAC >> intLib.ARITH_TAC)
  >- names_tac
  >- (
    fs [stack_removeTheory.store_offset_def,
        stack_removeTheory.store_pos_def]
    \\ every_case_tac \\ fs [] THEN1 EVAL_TAC
    \\ fs [stack_removeTheory.store_list_def]
    \\ fs [INDEX_FIND_CONS_EQ_SOME,EVAL ``INDEX_FIND n f []``]
    \\ rveq \\ fs [] \\ EVAL_TAC)
  >- (
    fs [stack_removeTheory.store_offset_def,
        stack_removeTheory.store_pos_def]
    \\ every_case_tac \\ fs [] THEN1 EVAL_TAC
    \\ fs [stack_removeTheory.store_list_def]
    \\ fs [INDEX_FIND_CONS_EQ_SOME,EVAL ``INDEX_FIND n f []``]
    \\ rveq \\ fs [] \\ EVAL_TAC)
  \\ fs[stack_removeTheory.max_stack_alloc_def]
  \\ EVAL_TAC \\ intLib.ARITH_TAC
QED

Theorem mips_machine_config_ok:
   is_mips_machine_config mc ⇒ mc_conf_ok mc
Proof
  `enc_ok mips_target.config`
    by metis_tac[asmPropsTheory.encoder_correct_def,asmPropsTheory.target_ok_def,
                 mips_targetProofTheory.mips_encoder_correct]
  \\ rw[lab_to_targetProofTheory.mc_conf_ok_def,is_mips_machine_config_def,
        mips_targetProofTheory.mips_encoder_correct]
  \\ EVAL_TAC
QED

Theorem mips_init_ok:
   is_mips_machine_config mc ⇒
    mc_init_ok mips_config mips_backend_config mc
Proof
  rw[mc_init_ok_def] \\
  fs[is_mips_machine_config_def] \\
  EVAL_TAC
QED

val is_mips_machine_config_mc = mips_init_ok |> concl |> dest_imp |> #1

Theorem mips_compile_correct =
  compile_correct
  |> Q.GENL[`asm_conf`,`c`,`mc`]
  |> Q.ISPECL[`mips_config`, `mips_backend_config`, `^(rand is_mips_machine_config_mc)`]
  |> ADD_ASSUM is_mips_machine_config_mc
  |> SIMP_RULE (srw_ss()) [mips_backend_config_ok,UNDISCH mips_machine_config_ok,UNDISCH mips_init_ok]
  |> CONV_RULE (ONCE_DEPTH_CONV(EVAL o (assert(same_const``heap_regs``o fst o strip_comb))))
  |> DISCH_ALL
