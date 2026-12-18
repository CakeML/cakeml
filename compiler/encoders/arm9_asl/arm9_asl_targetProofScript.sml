(*
  Lift arm64-hol execution traces to the CakeML Armv9.4-A ASL target.
*)
Theory arm9_asl_targetProof
Ancestors
  arm9_asl_target arm8_target arm8_targetProof asm asmProps asmSem
  arm64Asl arm64Isa aslLemmas aslSim sail2_state_monad sail2_values
Libs
  preamble

Theorem arm9_asl_target_ok:
  target_ok arm9_asl_target
Proof
  `enc_ok arm8_config` by
    (mp_tac arm8_encoder_correct >>
     simp[encoder_correct_def, target_ok_def, arm8_target_def]) >>
  simp[target_ok_def, target_state_rel_def, arm9_asl_target_def,
       set_sepTheory.fun2set_eq] >>
  metis_tac[]
QED

Theorem arm9_asl_byte_asl_mem[local]:
  asl.memstate = asl_mem byte_mem ⇒ arm9_asl_byte asl = byte_mem
Proof
  rw[FUN_EQ_THM] >>
  `w2n (x : word64) < 18446744073709551616` by
    simp[wordsTheory.w2n_lt |> INST_TYPE [alpha |-> ``:64``] |> SIMP_RULE (srw_ss()) []] >>
  `∀bits. MAP (λb. b = B1) (MAP bitU_of_bool bits) = bits` by
    (Induct >> simp[sail2_valuesTheory.bitU_of_bool_def, bitU_cond_eq]) >>
  simp[arm9_asl_byte_def, FLOOKUP_asl_mem, bitstringTheory.v2w_w2v]
QED

Theorem arm9_asl_memstate[local]:
  arm9_asl_ok asl ⇒ asl.memstate = asl_mem (arm9_asl_byte asl)
Proof
  rw[arm9_asl_ok_def] >>
  imp_res_tac arm9_asl_byte_asl_mem >>
  fs[]
QED

Theorem arm9_asl_next_unique[local]:
  arm64_asl_next asl = {(Value (), asl')} ⇒ arm9_asl_target.next asl = asl'
Proof
  strip_tac >>
  simp[arm9_asl_target_def] >>
  irule SELECT_UNIQUE >>
  simp[pred_setTheory.EXTENSION] >>
  metis_tac[]
QED

(* Keep the model's registers but allow interference outside the memory domain. *)
Definition arm9_asl_state_rel_def:
  arm9_asl_state_rel addresses s asl ⇔
    arm9_asl_ok asl ∧
    arm64Asl$state_rel (s with mem := arm9_asl_byte asl) asl ∧
    ∀a. a ∈ addresses ⇒ arm9_asl_byte asl a = s.mem a
End

Definition arm9_asl_agrees_def:
  arm9_asl_agrees s (source : arm64_state) ⇔
    source.pc = s.pc ∧
    (∀a. a ∈ s.mem_domain ⇒ source.mem a = s.mem a) ∧
    (∀r. r < arm8_config.reg_count ∧ ¬MEM r arm8_config.avoid_regs ⇒
         source.regs (n2w r) = s.regs r) ∧
    (∀r. r < arm8_config.fp_reg_count ⇒
         w2w (source.vregs (n2w r)) = s.fp_regs r)
End

Theorem arm9_asl_agrees_target[local]:
  arm9_asl_state_rel s.mem_domain source asl ∧ arm9_asl_agrees s source ⇒
  target_state_rel arm9_asl_target s asl
Proof
  rw[arm9_asl_state_rel_def, arm9_asl_agrees_def, arm64AslTheory.state_rel_def,
     target_state_rel_def, arm9_asl_target_def, arm8_config] >>
  gvs[arm64AslTheory.gpr_rel_def, arm64AslTheory.vreg_rel_def] >>
  metis_tac[DECIDE ``n < 32 ∧ n ≠ 31 ⇒ n < 31``]
QED

Theorem arm9_asl_interference[local]:
  interference_ok env (arm9_asl_target.proj addresses) ∧
  arm9_asl_state_rel addresses s asl ⇒
  arm9_asl_state_rel addresses s (env k asl)
Proof
  strip_tac >>
  `arm9_asl_target.proj addresses (env k asl) =
   arm9_asl_target.proj addresses asl` by fs[interference_ok_def] >>
  gvs[arm9_asl_target_def, set_sepTheory.fun2set_eq, arm9_asl_state_rel_def,
      arm64AslTheory.state_rel_def, gpr_rel_def, vreg_rel_def, LET_THM] >>
  metis_tac[arm9_asl_memstate]
QED

(* The execute premise allows writable memory at the current instruction. *)
Definition arm9_asl_source_step_def:
  arm9_asl_source_step addresses (s : arm64_state) (s' : arm64_state) ⇔
    s.pc && 3w = 0w ∧ s'.pc && 3w = 0w ∧
    ∀mem. (∀a. a ∈ addresses ⇒ mem a = s.mem a) ⇒
      ∃opcode.
        encode opcode = SOME (fetch functional_storage (s with mem := mem)) ∧
        execute_with functional_storage opcode (s with mem := mem) =
          Next (s' with mem := (λa. if a ∈ addresses then s'.mem a else mem a))
End

Theorem arm9_asl_source_step[local]:
  arm9_asl_source_step addresses s s' ∧ arm9_asl_state_rel addresses s asl ⇒
  arm9_asl_state_rel addresses s' (arm9_asl_target.next asl) ∧
  ∀a. a ∉ addresses ⇒
      arm9_asl_byte (arm9_asl_target.next asl) a = arm9_asl_byte asl a
Proof
  simp[arm9_asl_source_step_def, arm9_asl_state_rel_def] >>
  strip_tac >>
  qpat_x_assum `∀mem. _ ⇒ _`
    (qspec_then `arm9_asl_byte asl` mp_tac) >>
  simp[] >>
  disch_then (qx_choose_then `opcode` strip_assume_tac) >>
  `arm64_asl_full asl` by fs[arm9_asl_ok_def] >>
  mp_tac (REWRITE_RULE [asl_sim_full_def] (Q.SPEC `opcode` asl_sim_all_full)) >>
  disch_then (qspecl_then
    [`s with mem := arm9_asl_byte asl`,
     `s' with mem := (λa. if a ∈ addresses then s'.mem a else arm9_asl_byte asl a)`,
     `asl`] mp_tac) >>
  simp[] >>
  disch_then (qx_choose_then `result` strip_assume_tac) >>
  drule arm9_asl_next_unique >> strip_tac >>
  `arm9_asl_byte result =
    (λa. if a ∈ addresses then s'.mem a else arm9_asl_byte asl a)` by
    (irule arm9_asl_byte_asl_mem >> fs[arm64AslTheory.state_rel_def]) >>
  gvs[arm9_asl_ok_def, arm64AslTheory.state_rel_def, arm64AslTheory.vreg_rel_def] >>
  metis_tac[]
QED

Theorem arm9_asl_get_byte[local]:
  arm9_asl_target.get_byte = arm9_asl_byte
Proof
  simp[arm9_asl_target_def]
QED

Theorem arm9_asl_asserts[local]:
  ∀n states env addresses asl property final budget.
    (∀k. k ≤ n ⇒ arm9_asl_source_step addresses (states k) (states (SUC k))) ∧
    (∀k mid. k < n ∧ arm9_asl_state_rel addresses (states (SUC k)) mid ⇒
             property mid) ∧
    (∀last. arm9_asl_state_rel addresses (states (SUC n)) last ⇒ final last) ∧
    interference_ok env (arm9_asl_target.proj addresses) ∧
    arm9_asl_state_rel addresses (states 0) asl ⇒
    asserts n (λk ms. env (budget - k) (arm9_asl_target.next ms))
      asl property final ∧
    asserts2 (SUC n) (λk. env (SUC budget - k)) arm9_asl_target.next asl
      (λms1 ms2. ∀a. a ∉ addresses ⇒
          arm9_asl_target.get_byte ms1 a = arm9_asl_target.get_byte ms2 a)
Proof
  Induct_on `n` >> rpt gen_tac >> strip_tac
  >- (
    `arm9_asl_source_step addresses (states 0) (states (SUC 0))` by simp[] >>
    drule_all arm9_asl_source_step >> strip_tac >>
    simp[asserts_def, Once asserts2_def] >>
    simp[Once asserts2_def, arm9_asl_get_byte] >>
    metis_tac[arm9_asl_interference]) >>
  `arm9_asl_source_step addresses (states 0) (states (SUC 0))` by simp[] >>
  drule_all arm9_asl_source_step >> strip_tac >>
  qabbrev_tac `mid = env (budget - SUC n) (arm9_asl_target.next asl)` >>
  `arm9_asl_state_rel addresses (states (SUC 0)) mid` by
    metis_tac[Abbr `mid`, arm9_asl_interference] >>
  `property mid` by metis_tac[prim_recTheory.LESS_0] >>
  first_x_assum (qspecl_then
    [`states o SUC`, `env`, `addresses`, `mid`,
     `property`, `final`, `budget`] mp_tac) >>
  impl_tac
  >- (fs[combinTheory.o_THM] >> metis_tac[arithmeticTheory.LESS_MONO_EQ,
                                           arithmeticTheory.LESS_EQ_MONO]) >>
  strip_tac >>
  fs[asserts_def, arm9_asl_get_byte, Abbr `mid`, LET_THM] >>
  simp[Once asserts2_def, arm9_asl_get_byte]
QED

Theorem arm9_asl_encoder_correct_non_fp:
  asm_step arm8_config s1 i s2 ∧ (∀fp. i ≠ Inst (FP fp)) ∧
  target_state_rel arm9_asl_target s1 asl ∧
  arm9_asl_state_rel s1.mem_domain (states 0) asl ∧
  arm9_asl_agrees s2 (states (SUC n)) ∧
  (∀k. k ≤ n ⇒
       arm9_asl_source_step s1.mem_domain (states k) (states (SUC k))) ∧
  (∀k. k < n ⇒
       (∀a. a ∈ all_pcs (LENGTH (arm8_enc i)) s1.pc 0 ⇒
            (states (SUC k)).mem a = s1.mem a) ∧
       (states (SUC k)).pc ∈
         all_pcs (LENGTH (arm8_enc i)) s1.pc arm8_config.code_alignment) ⇒
  ∃n. ∀env. interference_ok env (arm9_asl_target.proj s1.mem_domain) ⇒
    asserts n (λk ms. env (n - k) (arm9_asl_target.next ms)) asl
      (λms'. arm9_asl_target.state_ok ms' ∧
             (∀a. a ∈ all_pcs (LENGTH (arm8_enc i)) s1.pc 0 ⇒
                  arm9_asl_target.get_byte ms' a = arm9_asl_target.get_byte asl a) ∧
             arm9_asl_target.get_pc ms' ∈
               all_pcs (LENGTH (arm8_enc i)) s1.pc arm8_config.code_alignment)
      (target_state_rel arm9_asl_target s2) ∧
    asserts2 (n + 1) (λk. env (n + 1 - k)) arm9_asl_target.next asl
      (λms1 ms2. ∀a. a ∉ s1.mem_domain ⇒
          arm9_asl_target.get_byte ms1 a = arm9_asl_target.get_byte ms2 a)
Proof
  strip_tac >>
  `s2.mem_domain = s1.mem_domain` by gvs[asmSemTheory.asm_step_def] >>
  `all_pcs (LENGTH (arm8_enc i)) s1.pc 0 ⊆ s1.mem_domain` by
    (fs[asmSemTheory.asm_step_def, arm8_config] >>
     metis_tac[bytes_in_memory_all_pcs]) >>
  qexists_tac `n` >> gen_tac >> disch_tac >>
  REWRITE_TAC[GSYM ADD1] >>
  irule arm9_asl_asserts >> simp[] >>
  qexists_tac `states` >>
  simp[] >> conj_tac
  >- (
    rw[arm9_asl_state_rel_def, arm9_asl_target_def] >>
    fs[SUBSET_DEF] >>
    gvs[arm64AslTheory.state_rel_def, target_state_rel_def, arm9_asl_target_def] >>
    metis_tac[]) >>
  metis_tac[arm9_asl_agrees_target]
QED
