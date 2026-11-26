(*
  Properties about the target semantics
*)
Theory targetProps
Ancestors
  ffi targetSem asmSem asmProps
Libs
  preamble

Theorem bytes_in_memory_SUBSET:
  !p.
  dm SUBSET dm2 /\ bytes_in_memory p xs m dm ==>
  bytes_in_memory p xs m dm2
Proof
  Induct_on `xs` >>
  fs[bytes_in_memory_def] >>
  rpt strip_tac >>
  fs[SUBSET_DEF]
QED

Theorem bytes_in_memory_DIFF:
!p.
    (dm = dm2 DIFF pcs /\ bytes_in_memory p xs m dm2 /\
    DISJOINT pcs {p + n2w i | i | i < LENGTH xs}) ==>
    bytes_in_memory p xs m dm
Proof
  Induct_on `xs` >>
  gvs[bytes_in_memory_def,DISJOINT_DEF,INTER_DEF,EMPTY_DEF,EXTENSION,DIFF_DEF] >>
  rpt strip_tac
  >- (
    first_x_assum $ drule >>
    rw[] >>
    qexists `p + 1w` >>
    rw[] >>
    fs[]
    >- (
       first_x_assum $ qspec_then `x` assume_tac >>
       rw[addressTheory.word_arith_lemma1] >>
       fs[] >>
       `!i. x = p + (n2w (i + 1:num)) ==> ~(i < LENGTH xs)` by (
          rpt strip_tac >>
          first_x_assum $ qspec_then `i+1` drule >>
          disch_then assume_tac >>
          imp_res_tac LESS_MONO_ADD >>
          first_x_assum $ qspec_then `1` assume_tac >>
          fs[]) >>
       fs[]
    )
    >- (
      first_x_assum $ qspec_then `p` assume_tac >>
      rw[] >>
      first_x_assum $ qspec_then `0` assume_tac >>
      fs[]
    )
  )
  >- (
    last_x_assum $ qspec_then `p + 1w` irule >>
    rw[] >>
    first_x_assum $ qspec_then `x` assume_tac >>
    fs[] >>
    rw[addressTheory.word_arith_lemma1] >>
    fs[] >>
    `!i. x = p + (n2w (i + 1:num)) ==> ~(i < LENGTH xs)` by (
      rpt strip_tac >>
      first_x_assum $ qspec_then `i+1` drule >>
      disch_then assume_tac >>
      imp_res_tac LESS_MONO_ADD >>
      first_x_assum $ qspec_then `1` assume_tac >>
      fs[]) >>
    fs[]
  )
QED

Definition ffi_entry_pcs_disjoint_def:
  ffi_entry_pcs_disjoint mc s1 len =
    DISJOINT (set mc.ffi_entry_pcs) {s1.pc + n2w a | a < len}
End

(* A run of the machine through the bytes bs, as described by asserts,
   is a run of the machine semantics, provided that every aligned
   position in bs passes the machine semantics' encoding check. *)
Theorem evaluate_EQ_evaluate_lemma:
  !n ms1 c.
      c.target.get_pc ms1 IN (mem_addresses c DIFF (set c.ffi_entry_pcs)) /\
      c.target.state_ok ms1 /\
      (mem_addresses c = dm) ∧
      (!ms. R ms ==> c.target.state_ok ms) /\
      asserts n (\k s. c.target.next s) ms1
        (\ms'. c.target.state_ok ms' /\
               (∀pc. pc ∈ all_pcs (LENGTH bs) init_pc 0 ⇒
                c.target.get_byte ms' pc = c.target.get_byte ms1 pc) /\
               c.target.get_pc ms' ∈
                 all_pcs (LENGTH bs) init_pc c.target.config.code_alignment)
        R /\
      asserts2 (n + 1) (λk. I) c.target.next ms1
        (λms1 ms2. ∀x. x ∉ dm ⇒ c.target.get_byte ms1 x = c.target.get_byte ms2 x) ∧
      (∀m j. j * 2 ** c.target.config.code_alignment < LENGTH bs ∧
             bytes_in_memory init_pc bs m (mem_addresses c DIFF set c.ffi_entry_pcs) ⇒
             encoded_bytes_in_mem c.target.config
               (init_pc + n2w (j * 2 ** c.target.config.code_alignment)) m
               (mem_addresses c)) ∧
      (∃k.
        c.target.get_pc ms1 = init_pc + n2w (k * (2 ** c.target.config.code_alignment)) /\
        k * (2 ** c.target.config.code_alignment) < LENGTH bs /\
        bytes_in_memory init_pc bs
          (c.target.get_byte ms1) (mem_addresses c DIFF set c.ffi_entry_pcs)) ==>
      ?ms2.
        (!k. evaluate c io (k + (n + 1)) ms1 = evaluate c io k ms2) /\ R ms2
Proof
  Induct
  \\ rpt strip_tac
  \\ fs[asserts_def, Once asserts2_def]
  \\ `encoded_bytes_in_mem c.target.config (c.target.get_pc ms1)
        (c.target.get_byte ms1) (mem_addresses c)` by (
    qpat_x_assum `∀m j. _ ⇒ encoded_bytes_in_mem _ _ _ _`
      (qspecl_then [`c.target.get_byte ms1`,`k`] mp_tac)
    \\ simp[])
  >- (
    qexists_tac `c.target.next ms1`
    \\ `c.target.state_ok (c.target.next ms1)` by metis_tac[]
    \\ rw[]
    \\ simp[Once evaluate_def])
  \\ first_x_assum (qspecl_then [`c.target.next ms1`,`c`] mp_tac)
  \\ impl_tac
  >- (
    `all_pcs (LENGTH bs) init_pc
       c.target.config.code_alignment ⊆
     mem_addresses c DIFF set c.ffi_entry_pcs`
      by metis_tac[bytes_in_memory_all_pcs]
    \\ conj_tac >- fs[SUBSET_DEF]
    \\ conj_tac >- simp[]
    \\ conj_tac >- simp[]
    \\ conj_tac >- first_assum ACCEPT_TAC
    \\ conj_tac >- (
      qpat_x_assum `asserts n _ _ _ _` mp_tac
      \\ match_mp_tac asserts_WEAKEN
      \\ rw[] \\ fs[])
    \\ conj_tac >- (
      qpat_x_assum `asserts2 _ _ _ _ _` mp_tac
      \\ simp[Once asserts2_def])
    \\ conj_tac >- first_assum ACCEPT_TAC
    \\ qpat_x_assum `c.target.get_pc (c.target.next ms1) ∈ _`
         (strip_assume_tac o SIMP_RULE (srw_ss()) [all_pcs_thm])
    \\ rename1 `c.target.get_pc (c.target.next ms1) = init_pc + n2w (j * _)`
    \\ qexists_tac `j` \\ simp[]
    \\ irule bytes_in_memory_change_mem
    \\ qexists_tac `c.target.get_byte ms1`
    \\ gvs[all_pcs_thm, PULL_EXISTS])
  \\ strip_tac
  \\ qexists_tac `ms2` \\ simp[] \\ gen_tac
  \\ simp[Once evaluate_def]
  \\ fs[ADD1]
QED

Theorem enc_ok_not_empty[local]:
  enc_ok c /\ asm_ok w c ==> (c.encode w <> [])
Proof
  METIS_TAC [listTheory.LENGTH_NIL,enc_ok_def]
QED

Theorem asm_step_IMP_evaluate_step:
  !c s1 ms1 io i.
      encoder_correct c.target /\
      (mem_addresses c = s1.mem_domain) /\
      ffi_entry_pcs_disjoint c s1 (LENGTH $ c.target.config.encode i) /\
      asm_step c.target.config s1 i
        (asm i (s1.pc + n2w (LENGTH (c.target.config.encode i))) s1) /\
      target_state_rel c.target (s1:'a asm_state) (ms1:'state) ==>
      ?l ms2.
        (!k. evaluate c io (k + l) ms1 =
             evaluate c io k ms2) /\
        target_state_rel c.target
          (asm i (s1.pc + n2w (LENGTH (c.target.config.encode i))) s1) ms2 /\
        l <> 0
Proof
  fs[encoder_correct_def,target_ok_def,LET_DEF,ffi_entry_pcs_disjoint_def]
  \\ rw[]
  \\ first_x_assum drule
  \\ disch_then drule
  \\ strip_tac
  \\ qexists_tac`n+1` \\ fs[]
  \\ ho_match_mp_tac (GEN_ALL evaluate_EQ_evaluate_lemma)
  \\ qexistsl_tac [`s1.pc`, `s1.mem_domain`, `c.target.config.encode i`]
  \\ fs[]
  \\ conj_tac
  >- (
    fs[asm_step_def]
    \\ fs[target_state_rel_def]
    \\ imp_res_tac bytes_in_memory_all_pcs
    \\ fs[SUBSET_DEF,all_pcs_thm,PULL_EXISTS]
    \\ conj_tac >- (
      first_x_assum(qspec_then`1`mp_tac)
      \\ simp[]
      \\ disch_then(qspec_then`0`mp_tac)
      \\ simp[]
      \\ disch_then irule
      \\ Cases_on`c.target.config.encode i` \\ fs[]
      \\ pop_assum mp_tac \\ simp[]
      \\ match_mp_tac enc_ok_not_empty
      \\ fs[] )
    >- (
      fs[DISJOINT_DEF,INTER_DEF,EXTENSION,EMPTY_DEF]
      \\ qpat_x_assum `!x. ~(MEM x c.ffi_entry_pcs) \/ _` $ qspec_then `s1.pc`
        assume_tac
      \\ fs[]
      \\ first_x_assum $ qspec_then `0` assume_tac
      \\ gvs[]
      \\ drule enc_ok_not_empty
      \\ strip_tac
      \\ first_x_assum $ qspec_then `i` drule
      \\ fs[]
    ))
  \\ conj_tac >- fs[target_state_rel_def]
  \\ conj_tac >- fs[target_state_rel_def]
  \\ first_x_assum (qspec_then `K I` mp_tac)
  \\ impl_tac >- fs[interference_ok_def]
  \\ strip_tac
  \\ conj_tac >- (
    qpat_x_assum `asserts _ _ _ _ _` mp_tac
    \\ match_mp_tac asserts_WEAKEN
    \\ simp[] )
  \\ conj_tac >- fs[]
  \\ conj_tac >- (
    rpt strip_tac \\ simp[encoded_bytes_in_mem_def]
    \\ qexistsl [`i`, `j`] \\ simp[]
    \\ qmatch_goalsub_abbrev_tac `DROP mm ls`
    \\ Q.ISPECL_THEN [`TAKE mm ls`,`DROP mm ls`,`s1.pc`] mp_tac
         bytes_in_memory_APPEND
    \\ simp[]
    \\ metis_tac[DIFF_SUBSET,bytes_in_memory_SUBSET])
  \\ qexists_tac`0`
  \\ conj_tac >- fs[target_state_rel_def]
  \\ conj_tac >- (
    CCONTR_TAC \\ fs[]
    \\ pop_assum mp_tac
    \\ simp[]
    \\ match_mp_tac enc_ok_not_empty
    \\ fs[asm_step_def] )
  \\ fs[asm_step_def]
  \\ irule bytes_in_memory_change_mem
  \\ qexists `s1.mem`
  \\ conj_tac >- (
    fs[target_state_rel_def]
    \\ rw[]
    \\ first_x_assum (irule o GSYM)
    \\ drule (GEN_ALL bytes_in_memory_all_pcs)
    \\ simp[SUBSET_DEF, all_pcs_thm, PULL_EXISTS]
    \\ disch_then(qspec_then`0`mp_tac) \\ simp[]
  )
  >- (
    irule bytes_in_memory_DIFF
    \\ qexistsl [`s1.mem_domain`, `set c.ffi_entry_pcs`]
    \\ gvs[]
  )
QED

(* -- machine runs: ms reaches ms' in n steps -- *)

(* the machine runs from ms for n steps and reaches ms' *)
Definition mreach_def:
  mreach (mc:('a,'state,'b) machine_config) ffi ms n
         (mc':('a,'state,'b) machine_config) ffi' ms' ⇔
    ∀k. evaluate mc ffi (k + n) ms = evaluate mc' ffi' k ms'
End

Theorem mreach_refl[simp]:
  mreach mc ffi ms 0 mc ffi ms
Proof
  simp[mreach_def]
QED

Theorem mreach_trans:
  mreach mc ffi ms n1 mc1 ffi1 ms1 ∧ mreach mc1 ffi1 ms1 n2 mc2 ffi2 ms2 ⇒
  mreach mc ffi ms (n1 + n2) mc2 ffi2 ms2
Proof
  rw[mreach_def] \\ last_x_assum (qspec_then `k + n2` mp_tac)
  \\ simp[]
QED

Theorem mreach_evaluate:
  mreach mc ffi ms n mc1 ffi1 ms1 ∧
  evaluate mc1 ffi1 k1 ms1 = res ∧ c0 ≤ k1 + n ⇒
  ∃k'. evaluate mc ffi (c0 + k') ms = res
Proof
  rw[mreach_def] \\ qexists_tac `k1 + n - c0`
  \\ first_x_assum (qspec_then `k1` mp_tac) \\ simp[]
QED

Theorem mreach_evaluate_res:
  evaluate mc1 ffi1 c1 ms1 = (r,ms2,ffi2) ⇒
  mreach mc ffi ms n mc1 ffi1 ms1 ⇒ c0 ≤ n + c1 ⇒
  ∃k ms'. evaluate mc ffi (k + c0) ms = (r,ms',ffi2)
Proof
  rw[mreach_def] \\ qexistsl_tac [`c1 + n - c0`, `ms2`]
  \\ first_x_assum (qspec_then `c1` mp_tac) \\ simp[]
QED

Theorem asm_step_mreach:
  ∀mc t ms ffi a.
  encoder_correct mc.target ∧ t.mem_domain = mem_addresses mc ∧
  target_state_rel mc.target t ms ∧
  t.be = mc.target.config.big_endian ∧
  t.align = mc.target.config.code_alignment ∧
  (case mc.target.config.link_reg of NONE => T | SOME r => t.lr = r) ∧
  bytes_in_memory t.pc (mc.target.config.encode a) t.mem t.mem_domain ∧
  (∀k. k < LENGTH (mc.target.config.encode a) ⇒
       ¬MEM (t.pc + n2w k) mc.ffi_entry_pcs) ∧
  asm_ok a mc.target.config ∧
  ¬(asm a (t.pc + n2w (LENGTH (mc.target.config.encode a))) t).failed ⇒
  ∃n ms'. 0 < n ∧ mreach mc ffi ms n mc ffi ms' ∧
    target_state_rel mc.target
      (asm a (t.pc + n2w (LENGTH (mc.target.config.encode a))) t) ms'
Proof
  rpt strip_tac
  \\ Q.ISPECL_THEN [`mc`,`t`,`ms`,`ffi`,`a`] mp_tac asm_step_IMP_evaluate_step
  \\ `ffi_entry_pcs_disjoint mc t (LENGTH (mc.target.config.encode a))`
       by (fs[ffi_entry_pcs_disjoint_def, IN_DISJOINT] \\ metis_tac[])
  \\ simp[asm_step_def]
  \\ strip_tac \\ qexistsl_tac [`l`,`ms2`] \\ simp[mreach_def]
QED

Theorem nops_mreach:
  ∀mc n t ms ffi.
    encoder_correct mc.target ∧ t.mem_domain = mem_addresses mc ∧
    target_state_rel mc.target t ms ∧ ¬t.failed ∧
    t.be = mc.target.config.big_endian ∧
    t.align = mc.target.config.code_alignment ∧
    (case mc.target.config.link_reg of NONE => T | SOME r => t.lr = r) ∧
    bytes_in_memory t.pc
      (FLAT (REPLICATE n (mc.target.config.encode (Inst Skip)))) t.mem t.mem_domain ∧
    (∀k. k < n * LENGTH (mc.target.config.encode (Inst Skip)) ⇒
         ¬MEM (t.pc + n2w k) mc.ffi_entry_pcs) ⇒
    ∃m ms'. mreach mc ffi ms m mc ffi ms' ∧
      target_state_rel mc.target
        (t with pc := t.pc + n2w (n * LENGTH (mc.target.config.encode (Inst Skip))))
        ms'
Proof
  gen_tac \\ Induct
  >- (rpt strip_tac \\ qexistsl_tac [`0`,`ms`] \\ simp[mreach_def])
  \\ rpt strip_tac
  \\ qpat_x_assum `bytes_in_memory _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [REPLICATE, FLAT, bytes_in_memory_APPEND])
  \\ Q.ISPECL_THEN [`mc`,`t`,`ms`,`ffi`,`Inst Skip`] mp_tac asm_step_mreach
  \\ simp[asmTheory.asm_ok_def, asmTheory.inst_ok_def, asm_def, inst_def, upd_pc_def]
  \\ impl_tac
  >- (
    fs[MULT_SUC] \\ rpt strip_tac \\ first_x_assum irule \\ simp[])
  \\ disch_then (qx_choosel_then [`n1`,`ms1`] strip_assume_tac)
  \\ first_x_assum (qspecl_then
       [`t with pc := n2w (LENGTH (mc.target.config.encode (Inst Skip))) + t.pc`,
        `ms1`,`ffi`] mp_tac)
  \\ simp[]
  \\ impl_tac
  >- (
    conj_tac >- gvs[]
    \\ fs[MULT_SUC] \\ rpt strip_tac
    \\ first_x_assum (qspec_then
         `LENGTH (mc.target.config.encode (Inst Skip)) + k` mp_tac)
    \\ fs[word_add_n2w])
  \\ disch_then (qx_choosel_then [`m`,`ms2`] strip_assume_tac)
  \\ qexistsl_tac [`n1 + m`,`ms2`] \\ conj_tac >- metis_tac[mreach_trans]
  \\ fs[MULT_SUC, word_add_n2w]
QED

(* basic properties *)

Theorem evaluate_add_clock:
   ∀mc_conf ffi k ms k1 r ms1 st1.
    evaluate mc_conf ffi k ms = (r,ms1,st1) /\ r <> TimeOut ==>
    evaluate mc_conf ffi (k + k1) ms = (r,ms1,st1)
Proof
  ho_match_mp_tac evaluate_ind >> srw_tac[][] >>
  qhdtm_x_assum`evaluate` mp_tac >>
  simp[Once evaluate_def] >>
  IF_CASES_TAC >> full_simp_tac(srw_ss())[] >>
  simp[Once evaluate_def,SimpR``$==>``] >>
  IF_CASES_TAC >> full_simp_tac(srw_ss())[apply_oracle_def] >- (
    IF_CASES_TAC >> full_simp_tac(srw_ss())[] >>
    IF_CASES_TAC >> full_simp_tac(srw_ss())[] >>
    first_x_assum(qspec_then`k1`mp_tac) >> simp[] ) >>
  IF_CASES_TAC >> full_simp_tac(srw_ss())[] >>
  IF_CASES_TAC >> fs[] \\
  rpt (TOP_CASE_TAC \\ fs[])
QED

Theorem evaluate_io_events_mono:
   ∀mc_conf ffi k ms.
     ffi.io_events ≼ (SND(SND(evaluate mc_conf ffi k ms))).io_events
Proof
  ho_match_mp_tac evaluate_ind >>
  rpt gen_tac >> strip_tac >>
  simp[Once evaluate_def] >>
  IF_CASES_TAC >> full_simp_tac(srw_ss())[] >>
  qabbrev_tac `pc_cond = (mc_conf.target.get_pc ms ∈ mem_addresses mc_conf ∧
                          (¬MEM (mc_conf.target.get_pc ms) mc_conf.ffi_entry_pcs))` >>
  IF_CASES_TAC >> fs[apply_oracle_def] >- (
  IF_CASES_TAC >> fs[] >>
  IF_CASES_TAC >> fs[] >>
  IF_CASES_TAC >> fs[] >>
  IF_CASES_TAC >> fs[] >>
  TOP_CASE_TAC >> fs[] >>
  IF_CASES_TAC >> fs[ELIM_UNCURRY] \\
  Cases_on `(mc_conf.mmio_info x)` \\
  PairCases_on `r` \\
  rpt (TOP_CASE_TAC >> fs[])) \\
  IF_CASES_TAC >> full_simp_tac(srw_ss())[] >>
  IF_CASES_TAC >> full_simp_tac(srw_ss())[ELIM_UNCURRY]
  >- (unabbrev_all_tac >> rpt (TOP_CASE_TAC >> fs[])) >>
  rpt (TOP_CASE_TAC >> fs[]) >>
  gvs[call_FFI_def,bool_case_eq] \\
  rpt (FULL_CASE_TAC >> gvs[]) >>
  irule IS_PREFIX_TRANS>>
  first_assum $ irule_at Any>>fs[IS_PREFIX_APPEND]
QED

Theorem evaluate_add_clock_io_events_mono:
   ∀mc_conf ffi k ms k'.
   k ≤ k' ⇒
   (SND(SND(evaluate mc_conf ffi k ms))).io_events ≼
   (SND(SND(evaluate mc_conf ffi k' ms))).io_events
Proof
  ho_match_mp_tac evaluate_ind >>
  rpt gen_tac >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  simp_tac(srw_ss())[Once evaluate_def] >>
  IF_CASES_TAC >> full_simp_tac(srw_ss())[]
  >- METIS_TAC[evaluate_io_events_mono] >>
  `k <= k' + 1` by decide_tac >>
  rpt (TOP_CASE_TAC >> fs[apply_oracle_def]) >>
  res_tac >>
  CONV_TAC (RAND_CONV (SIMP_CONV std_ss [Once evaluate_def])) >>
  fs [apply_oracle_def]
  >- (
    TOP_CASE_TAC >> fs[] >>
    METIS_TAC[evaluate_io_events_mono]
  ) >>
  namedCases_on `mc_conf.mmio_info x` ["r0 r1 r2 r3"] >>
  gvs[] >>
  rpt (TOP_CASE_TAC >> fs[])
QED

Theorem machine_sem_total:
   ∃b. machine_sem mc st ms b
Proof
  Cases_on`∃k t. FST (evaluate mc st k ms) = Halt t`
  >- (
    fs[]
    \\ qexists_tac`Terminate t (SND(SND(evaluate mc st k ms))).io_events`
    \\ simp[targetSemTheory.machine_sem_def]
    \\ Cases_on`evaluate mc st k ms`
    \\ qexists_tac`k` \\ fs[]
    \\ Cases_on`r` \\ fs[] )
  \\ Cases_on`∃k. FST (evaluate mc st k ms) = Error`
  >- ( qexists_tac`Fail` \\ simp[targetSemTheory.machine_sem_def] )
  \\ qexists_tac`Diverge (lprefix_lub$build_lprefix_lub (IMAGE (λk. fromList (SND(SND(evaluate mc st k ms))).io_events) UNIV))`
  \\ simp[targetSemTheory.machine_sem_def]
  \\ conj_tac
  >- (
    rw[]
    \\ Cases_on`evaluate mc st k ms`
    \\ fs[GSYM EXISTS_PROD]
    \\ metis_tac[targetSemTheory.machine_result_nchotomy, FST] )
  \\ irule build_lprefix_lub_thm
  \\ simp[IMAGE_COMPOSE, GSYM o_DEF]
  \\ irule prefix_chain_lprefix_chain
  \\ simp[prefix_chain_def, PULL_EXISTS]
  \\ qx_genl_tac[`k1`,`k2`]
  \\ metis_tac[LESS_EQ_CASES,evaluate_add_clock_io_events_mono]
QED

Theorem machine_sem_unique:
  machine_sem mc ffi ms b1 ∧ machine_sem mc ffi ms b2 ⇒ b1 = b2
Proof
  rw[DefnBase.one_line_ify NONE machine_sem_def] >>
  Cases_on `b1` >> gvs[] >> Cases_on `b2` >> gvs[]
  >- imp_res_tac unique_lprefix_lub
  >- (last_x_assum $ qspec_then `k` assume_tac >> gvs[])
  >- (last_x_assum $ qspec_then `k` assume_tac >> gvs[])
  >- (last_x_assum $ qspec_then `k` assume_tac >> gvs[])
  >- (
    Cases_on `k < k'` >> gvs[LESS_OR_EQ, NOT_LESS] >>
    imp_res_tac LESS_ADD >> gvs[] >> imp_res_tac evaluate_add_clock >> gvs[]
    )
  >- (
    qmatch_asmsub_abbrev_tac `FST ev = Error` >> PairCases_on `ev` >> gvs[] >>
    Cases_on `k < k'` >> gvs[LESS_OR_EQ, NOT_LESS] >>
    imp_res_tac LESS_ADD >> gvs[] >> imp_res_tac evaluate_add_clock >> gvs[]
    )
  >- (last_x_assum $ qspec_then `k` assume_tac >> gvs[])
  >- (
    qmatch_asmsub_abbrev_tac `FST ev = Error` >> PairCases_on `ev` >> gvs[] >>
    Cases_on `k < k'` >> gvs[LESS_OR_EQ, NOT_LESS] >>
    imp_res_tac LESS_ADD >> gvs[] >> imp_res_tac evaluate_add_clock >> gvs[]
    )
QED

Theorem machine_sem_sing:
  ∃b. machine_sem mc st ms = {b}
Proof
  qspecl_then [‘st’,‘ms’,‘mc’] strip_assume_tac (GEN_ALL machine_sem_total)
  \\ qexists_tac ‘b’
  \\ rw [EXTENSION, IN_DEF]
  \\ metis_tac [machine_sem_unique]
QED

Theorem read_ffi_bytearray_IMP_SUBSET_mem_addresses:
   (read_ffi_bytearray mc a l ms = SOME bytes) ==>
    all_words (mc.target.get_reg ms a) (LENGTH bytes) SUBSET
      mem_addresses mc
Proof
  fs [targetSemTheory.read_ffi_bytearray_def]
  \\ qspec_tac (`mc.target.get_reg ms a`,`x`)
  \\ qspec_tac (`(w2n (mc.target.get_reg ms l))`,`n`)
  \\ qspec_tac (`bytes`,`res`)
  \\ Induct_on `n` \\ fs [read_bytearray_def,all_words_def]
  \\ rw [] \\ fs[option_case_eq] \\ rveq \\ fs []
  \\ fs [all_words_def]
QED

Theorem encoder_correct_asm_step_target_state_rel:
   encoder_correct t ∧
   target_state_rel t s1 ms ∧
   asm_step t.config s1 i s2
   ⇒
   ∃n.
   target_state_rel t s2 (FUNPOW t.next n ms) ∧
   (∀j. j < n ⇒
     (∀pc. pc ∈ all_pcs (LENGTH (t.config.encode i)) s1.pc 0 ⇒
             (t.get_byte (FUNPOW t.next j ms) pc = t.get_byte ms pc)) ∧
     (t.get_pc (FUNPOW t.next j ms) ∈
       all_pcs (LENGTH (t.config.encode i)) s1.pc t.config.code_alignment) ∧
     (t.state_ok (FUNPOW t.next j ms))) ∧
   (∀j x. j ≤ n ∧ x ∉ s1.mem_domain ⇒ (t.get_byte (FUNPOW t.next j ms) x = t.get_byte ms x))
Proof
  rw[asmPropsTheory.encoder_correct_def]
  \\ first_x_assum drule
  \\ disch_then drule
  \\ strip_tac
  \\ first_x_assum(qspec_then`K I`mp_tac)
  \\ impl_tac >- ( EVAL_TAC \\ rw[] )
  \\ srw_tac[ETA_ss][]
  \\ imp_res_tac asmPropsTheory.asserts_IMP_FOLDR_COUNT_LIST
  \\ fs[FOLDR_FUNPOW, LENGTH_COUNT_LIST]
  \\ qexists_tac`SUC n`
  \\ simp[FUNPOW]
  \\ simp[GSYM FORALL_AND_THM]
  \\ gen_tac
  \\ Cases_on`j` \\ fs[]
  >- (
    fs[asmSemTheory.asm_step_def, asmPropsTheory.target_state_rel_def]
    \\ `t.config.encode i <> []`
    by ( fs[asmPropsTheory.target_ok_def, asmPropsTheory.enc_ok_def] )
    \\ Cases_on`t.config.encode i` \\ fs[bytes_in_memory_def]
    \\ fs[asmPropsTheory.all_pcs_thm]
    \\ qexists_tac`0` \\ fs[])
  \\ conj_tac
  >- (
    strip_tac
    \\ drule asmPropsTheory.asserts_IMP_FOLDR_COUNT_LIST_LESS
    \\ disch_then drule
    \\ simp[FOLDR_FUNPOW] )
  \\ ntac 2 strip_tac
  \\ drule asmPropsTheory.asserts2_every
  \\ strip_tac
  \\ qmatch_goalsub_rename_tac`SUC m`
  \\ qho_match_abbrev_tac`P ms (FUNPOW t.next (SUC m) ms)`
  \\ irule FUNPOW_refl_trans_chain
  \\ fs[ADD1,Abbr`P`]
  \\ simp[reflexive_def,transitive_def]
QED

Theorem encoder_correct_RTC_asm_step_target_state_rel:
   encoder_correct t ∧
   target_state_rel t s1 ms ∧
   RTC (λs1 s2. ∃i. asm_step t.config s1 i s2) s1 s2
   ⇒
   ∃n. target_state_rel t s2 (FUNPOW t.next n ms)
Proof
  strip_tac
  \\ first_assum(mp_then (Pat`RTC`) mp_tac (GEN_ALL RTC_lifts_invariants))
  \\ disch_then ho_match_mp_tac
  \\ reverse conj_tac
  >- ( qexists_tac`0` \\ rw[] )
  \\ rw[]
  \\ drule (GEN_ALL encoder_correct_asm_step_target_state_rel)
  \\ disch_then drule
  \\ disch_then drule
  \\ rw[GSYM FUNPOW_ADD]
  \\ asm_exists_tac \\ rw[]
QED

(* -- interface lemmas for the interference contracts -- *)

Theorem ffi_interfer_ok_post_ffi_asm:
  ffi_interfer_ok pc mc_conf ∧
  index < LENGTH mc_conf.ffi_names ∧
  mmio_pcs_min_index mc_conf.ffi_names = SOME i ∧
  index < i ∧
  mc_conf.prog_addresses ∪ malloc_bytes mst = t1.mem_domain ∧
  malloc_domain mst ⊆ mc_conf.malloc_arena ∧
  read_ffi_bytearrays (mc_conf with malloc_state := mst) ms2 =
    (SOME bytes, SOME bytes2) ∧
  LENGTH new_bytes = LENGTH bytes2 ∧
  (EL index mc_conf.ffi_names = ExtCall «» ⇒ new_bytes = bytes2) ∧
  target_state_rel mc_conf.target
    (t1 with pc := -n2w ((5 + index) * ffi_offset) + pc) ms2 ∧
  aligned mc_conf.target.config.code_alignment
    (t1.regs (case mc_conf.target.config.link_reg of NONE => 0 | SOME n => n))
  ⇒
  target_state_rel mc_conf.target
    (post_ffi_asm mc_conf t1 new_bytes
       (mc_conf.ffi_interfer k (index,new_bytes,ms2)))
    (mc_conf.ffi_interfer k (index,new_bytes,ms2))
Proof
  rw[ffi_interfer_ok_def]
  \\ first_x_assum (qspecl_then
       [‘ms2’,‘k’,‘index’,‘new_bytes’,‘t1’,‘bytes’,‘bytes2’,‘i’,‘mst’] mp_tac)
  \\ simp[]
  \\ strip_tac
  \\ gvs[target_state_rel_def, post_ffi_asm_def]
  \\ rw[] \\ gvs[]
QED

Theorem install_interfer_ok_post_install_asm:
  install_interfer_ok pc cbspace mc_conf ∧
  mc_conf.prog_addresses ∪ malloc_bytes mst = t1.mem_domain ∧
  read_ffi_bytearray (mc_conf with malloc_state := mst)
    mc_conf.ptr_reg mc_conf.len_reg ms2 = SOME bytes ∧
  LENGTH bytes ≤ cbspace ∧
  target_state_rel mc_conf.target
    (t1 with pc := -n2w (2 * ffi_offset) + pc) ms2 ∧
  aligned mc_conf.target.config.code_alignment
    (t1.regs (case mc_conf.target.config.link_reg of NONE => 0 | SOME n => n))
  ⇒
  target_state_rel mc_conf.target
    (post_install_asm mc_conf t1 bytes (mc_conf.install_interfer k (bytes,ms2)))
    (mc_conf.install_interfer k (bytes,ms2))
Proof
  rw[install_interfer_ok_def]
  \\ first_x_assum (qspecl_then [‘ms2’,‘t1’,‘k’,‘bytes’,‘mst’] mp_tac)
  \\ simp[]
  \\ strip_tac
  \\ gvs[target_state_rel_def, post_install_asm_def, post_ffi_asm_def]
  \\ rw[] \\ gvs[APPLY_UPDATE_THM]
  \\ first_x_assum (qspec_then ‘i’ mp_tac)
  \\ Cases_on ‘i = mc_conf.ptr_reg’ \\ gvs[]
  \\ Cases_on ‘MEM i mc_conf.callee_saved_regs’ \\ gvs[]
QED


Theorem good_init_state_DISJOINT_arena:
  good_init_state mc ms bytes cbspace t m dm sdm ⇒
  mc.malloc_state = ∅ ∧ DISJOINT (dm ∩ byte_aligned) mc.malloc_arena
Proof
  strip_tac
  \\ fs[targetSemTheory.good_init_state_def,
        targetSemTheory.target_configured_def]
  \\ rw[IN_DISJOINT] \\ CCONTR_TAC \\ fs[]
  \\ `byte_align x = x` by
       fs[IN_DEF, alignmentTheory.byte_aligned_def,
          alignmentTheory.byte_align_def, alignmentTheory.aligned_def]
  \\ `x ∈ mc.prog_addresses` by metis_tac[SUBSET_DEF]
  \\ metis_tac[]
QED
