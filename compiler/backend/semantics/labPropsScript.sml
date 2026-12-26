(*
  Properties of labLang and its semantics.
*)
Theory labProps
Ancestors
  labSem
Libs
  preamble

(* Straight-line code composes: the basis for optimisations that merge,
   split or rewrite instructions inside a block. *)
Theorem run_body_append:
  ∀xs s.
    run_body isa (xs ++ ys) s =
    case run_body isa xs s of
    | (NONE, s1) => run_body isa ys s1
    | res => res
Proof
  Induct \\ rw[run_body_def]
  \\ Cases_on `exec_instr isa h s` \\ rename1 `_ = (r0, s0)`
  \\ Cases_on `r0` \\ simp[]
QED

(* A block entered by run_blocks runs as its position, after the flags
   are forgotten. *)
Theorem cut_regs_NONE[simp]:
  cut_regs NONE s = s
Proof
  simp[cut_regs_def]
QED

Theorem cut_regs_simps[simp]:
  (cut_regs c s).clock = s.clock ∧ (cut_regs c s).ffi = s.ffi ∧
  (cut_regs c s).code = s.code ∧ (cut_regs c s).compile = s.compile ∧
  (cut_regs c s).pc = s.pc ∧ (cut_regs c s).ds.flags = s.ds.flags
Proof
  Cases_on `c` \\ simp[cut_regs_def]
QED

Theorem run_blocks_Block:
  run_blocks isa (Block lo b t c :: bs) s =
  run_from isa (b, t, c, bs) (clear_flags s)
Proof
  simp[run_blocks_def, step_block_def, run_from_def]
  \\ Cases_on `run_body isa b (clear_flags s)` \\ rename1 `_ = (r0, s0)`
  \\ Cases_on `r0` \\ simp[]
QED

(* -- adding clock does not change a run that does not time out -- *)

(* the shared-memory operations and calls neither read nor change the
   clock *)
Theorem with_clock_frame[local]:
  (share_mem_op op r a s = (res, s1) ⇒
   s1.clock = s.clock ∧
   share_mem_op op r a (s with clock := c) = (res, s1 with clock := c)) ∧
  (call_ffi name s = (res, s1) ⇒
   s1.clock = s.clock ∧
   call_ffi name (s with clock := c) = (res, s1 with clock := c)) ∧
  (install s = (res, s1) ⇒
   s1.clock = s.clock ∧
   install (s with clock := c) = (res, s1 with clock := c)) ∧
  (malloc s = (res, s1) ⇒
   s1.clock = s.clock ∧
   malloc (s with clock := c) = (res, s1 with clock := c)) ∧
  (free s = (res, s1) ⇒
   s1.clock = s.clock ∧
   free (s with clock := c) = (res, s1 with clock := c))
Proof
  rpt conj_tac
  >- (
    Cases_on `op`
    \\ rw[share_mem_op_def, share_mem_load_def, share_mem_store_def,
          sh_mem_ok_def]
    \\ gvs[AllCaseEqs()])
  >- (rw[call_ffi_def, call_regs_def] \\ gvs[AllCaseEqs()])
  >- (
    rw[install_def, call_regs_def] \\ Cases_on `s.compile_oracle 0`
    \\ gvs[AllCaseEqs()])
  >- (
    rw[malloc_def, call_regs_def] \\ Cases_on `s.malloc_oracle 0`
    \\ gvs[AllCaseEqs()])
  \\ rw[free_def, call_regs_def] \\ gvs[AllCaseEqs()]
QED

Theorem exec_instr_add_clock:
  exec_instr isa i s = (res, s1) ∧ res ≠ SOME TimeOut ⇒
  exec_instr isa i (s with clock := s.clock + k) =
    (res, s1 with clock := s1.clock + k)
Proof
  Cases_on `i`
  >~ [`Asm j`] >- (rw[exec_instr_def] \\ gvs[AllCaseEqs()])
  >~ [`LocValue r l`] >- (
    Cases_on `l` \\ rw[exec_instr_def] \\ simp[clear_flags_def])
  >~ [`ShareMem op r a`] >- (
    rw[exec_instr_def, dec_clock_def] \\ imp_res_tac with_clock_frame
    \\ gvs[])
  \\ rw[exec_instr_def] \\ imp_res_tac with_clock_frame \\ gvs[]
QED

Theorem run_body_add_clock:
  ∀is s res s1.
    run_body isa is s = (res, s1) ∧ res ≠ SOME TimeOut ⇒
    run_body isa is (s with clock := s.clock + k) =
      (res, s1 with clock := s1.clock + k)
Proof
  Induct \\ simp[run_body_def]
  \\ rpt gen_tac
  \\ Cases_on `exec_instr isa h s`
  \\ rename1 `exec_instr isa h s = (r0, s0)`
  \\ strip_tac
  \\ `exec_instr isa h (s with clock := s.clock + k) =
      (r0, s0 with clock := s0.clock + k)`
       by (irule exec_instr_add_clock \\ Cases_on `r0` \\ gvs[])
  \\ Cases_on `r0` \\ gvs[]
  \\ first_x_assum irule \\ simp[]
QED

Theorem step_block_add_clock:
  step_block isa b s = (nx, s1) ∧ nx ≠ SOME (Stop TimeOut) ⇒
  step_block isa b (s with clock := s.clock + k) =
    (nx, s1 with clock := s1.clock + k)
Proof
  Cases_on `b` \\ rename1 `Block lo body t c`
  \\ simp[step_block_def]
  \\ Cases_on `run_body isa body (clear_flags s)`
  \\ rename1 `run_body isa body (clear_flags s) = (r0, s0)`
  \\ strip_tac
  \\ `run_body isa body (clear_flags s with clock := s.clock + k) =
      (r0, s0 with clock := s0.clock + k)`
       by (drule run_body_add_clock \\ Cases_on `r0` \\ gvs[])
  \\ Cases_on `r0` \\ gvs[]
  \\ Cases_on `t` \\ Cases_on `c`
  \\ gvs[step_term_def, goto_def, dec_clock_def, cut_regs_def, AllCaseEqs()]
QED

Theorem run_blocks_add_clock:
  ∀bs s nx s1.
    run_blocks isa bs s = (nx, s1) ∧ nx ≠ Stop TimeOut ⇒
    run_blocks isa bs (s with clock := s.clock + k) =
      (nx, s1 with clock := s1.clock + k)
Proof
  Induct \\ simp[run_blocks_def]
  \\ rpt gen_tac
  \\ Cases_on `step_block isa h s`
  \\ rename1 `step_block isa h s = (r0, s0)`
  \\ strip_tac
  \\ `step_block isa h (s with clock := s.clock + k) =
      (r0, s0 with clock := s0.clock + k)`
       by (irule step_block_add_clock \\ Cases_on `r0` \\ gvs[])
  \\ Cases_on `r0` \\ gvs[]
QED

Theorem evaluate_add_clock:
  ∀isa s r s1.
    evaluate isa s = (r, s1) ∧ r ≠ TimeOut ⇒
    evaluate isa (s with clock := s.clock + k) =
      (r, s1 with clock := s1.clock + k)
Proof
  recInduct evaluate_ind \\ rpt gen_tac \\ strip_tac \\ rpt gen_tac
  \\ once_rewrite_tac [evaluate_def] \\ simp[]
  \\ Cases_on `fetch s.pc s.code` \\ simp[]
  \\ rename1 `fetch s.pc s.code = SOME bs`
  \\ Cases_on `run_blocks isa bs s`
  \\ rename1 `run_blocks isa bs s = (nx, s0)`
  \\ strip_tac
  \\ `run_blocks isa bs (s with clock := s.clock + k) =
      (nx, s0 with clock := s0.clock + k)`
       by (irule run_blocks_add_clock \\ Cases_on `nx` \\ gvs[])
  \\ Cases_on `nx` \\ gvs[]
  \\ first_x_assum drule_all \\ simp[]
QED

(* -- the io events only grow, also when the clock grows -- *)

Theorem call_FFI_io_prefix[local]:
  call_FFI st n conf bytes = FFI_return st' bytes' ⇒ st.io_events ≼ st'.io_events
Proof
  rw[ffiTheory.call_FFI_def, AllCaseEqs()] \\ simp[]
QED

Theorem exec_instr_io_mono[local]:
  exec_instr isa i s = (r,s1) ⇒ s.ffi.io_events ≼ s1.ffi.io_events
Proof
  Cases_on `i`
  >~ [`LocValue r l`] >- (Cases_on `l` \\ rw[exec_instr_def] \\ simp[clear_flags_def])
  >~ [`ShareMem op r a`] >- (
    rw[exec_instr_def] \\ gvs[]
    \\ Cases_on `op`
    \\ gvs[share_mem_op_def, share_mem_load_def, share_mem_store_def, AllCaseEqs(),
           clear_flags_def, dec_clock_def]
    \\ imp_res_tac call_FFI_io_prefix)
  >~ [`CallFFI nm`] >- (
    rw[exec_instr_def, call_ffi_def] \\ gvs[AllCaseEqs(), clear_flags_def]
    \\ imp_res_tac call_FFI_io_prefix)
  >~ [`Install`] >- (
    rw[exec_instr_def, install_def]
    \\ Cases_on `(clear_flags s).compile_oracle 0`
    \\ gvs[AllCaseEqs(), clear_flags_def])
  >~ [`Malloc`] >- (
    rw[exec_instr_def, malloc_def]
    \\ Cases_on `(clear_flags s).malloc_oracle 0`
    \\ gvs[AllCaseEqs(), clear_flags_def])
  >~ [`Free`] >- (rw[exec_instr_def, free_def] \\ gvs[AllCaseEqs(), clear_flags_def])
  \\ rw[exec_instr_def] \\ gvs[AllCaseEqs()]
QED

Theorem exec_instr_timeout[local]:
  exec_instr isa i s = (SOME TimeOut,s1) ⇒ s1.ffi = s.ffi
Proof
  Cases_on `i`
  >~ [`LocValue r l`] >- (Cases_on `l` \\ rw[exec_instr_def])
  >~ [`ShareMem op r a`] >- (
    rw[exec_instr_def] \\ gvs[]
    \\ Cases_on `op`
    \\ gvs[share_mem_op_def, share_mem_load_def, share_mem_store_def, AllCaseEqs()])
  >~ [`CallFFI nm`] >- (rw[exec_instr_def, call_ffi_def] \\ gvs[AllCaseEqs()])
  >~ [`Install`] >- (
    rw[exec_instr_def, install_def]
    \\ Cases_on `(clear_flags s).compile_oracle 0` \\ gvs[AllCaseEqs()])
  >~ [`Malloc`] >- (
    rw[exec_instr_def, malloc_def]
    \\ Cases_on `(clear_flags s).malloc_oracle 0` \\ gvs[AllCaseEqs()])
  >~ [`Free`] >- (rw[exec_instr_def, free_def] \\ gvs[AllCaseEqs()])
  \\ rw[exec_instr_def] \\ gvs[AllCaseEqs()]
QED

Theorem run_body_io_mono[local]:
  ∀xs s r s1. run_body isa xs s = (r,s1) ⇒ s.ffi.io_events ≼ s1.ffi.io_events
Proof
  Induct \\ simp[run_body_def] \\ rpt gen_tac
  \\ Cases_on `exec_instr isa h s` \\ rename1 `_ = (r0,s0)`
  \\ Cases_on `r0` \\ rw[] \\ imp_res_tac exec_instr_io_mono
  \\ res_tac \\ metis_tac[IS_PREFIX_TRANS]
QED

Theorem step_term_ffi[local]:
  step_term isa t c s = (r,s1) ⇒ s1.ffi = s.ffi
Proof
  Cases_on `t` \\ Cases_on `c`
  \\ rw[step_term_def, goto_def, dec_clock_def, cut_regs_def] \\ gvs[AllCaseEqs()]
QED

Theorem step_block_io_mono[local]:
  step_block isa b s = (r,s1) ⇒ s.ffi.io_events ≼ s1.ffi.io_events
Proof
  Cases_on `b` \\ rw[step_block_def] \\ gvs[AllCaseEqs()]
  \\ imp_res_tac run_body_io_mono \\ imp_res_tac step_term_ffi
  \\ fs[clear_flags_def]
QED

Theorem run_blocks_io_mono[local]:
  ∀bs s r s1. run_blocks isa bs s = (r,s1) ⇒ s.ffi.io_events ≼ s1.ffi.io_events
Proof
  Induct \\ simp[run_blocks_def] \\ rpt gen_tac
  \\ Cases_on `step_block isa h s` \\ rename1 `_ = (r0,s0)`
  \\ Cases_on `r0` \\ rw[] \\ imp_res_tac step_block_io_mono
  \\ res_tac \\ metis_tac[IS_PREFIX_TRANS]
QED

Theorem evaluate_io_mono[local]:
  ∀isa s r s1. labSem$evaluate isa s = (r,s1) ⇒ s.ffi.io_events ≼ s1.ffi.io_events
Proof
  recInduct labSemTheory.evaluate_ind \\ rpt gen_tac \\ strip_tac \\ rpt gen_tac
  \\ once_rewrite_tac [labSemTheory.evaluate_def]
  \\ Cases_on `fetch s.pc s.code` \\ simp[]
  \\ rename1 `fetch s.pc s.code = SOME bs`
  \\ Cases_on `run_blocks isa bs s` \\ rename1 `_ = (nx, s0)`
  \\ imp_res_tac run_blocks_io_mono
  \\ Cases_on `nx` \\ rw[] \\ fs[]
  \\ first_x_assum drule_all \\ strip_tac
  \\ metis_tac[IS_PREFIX_TRANS]
QED

Theorem run_body_timeout_io[local]:
  ∀xs s s1. run_body isa xs s = (SOME TimeOut, s1) ⇒
    s1.ffi.io_events ≼
    (SND (run_body isa xs (s with clock := s.clock + k))).ffi.io_events
Proof
  Induct \\ simp[run_body_def] \\ rpt gen_tac
  \\ Cases_on `exec_instr isa h s` \\ rename1 `_ = (r0,s0)`
  \\ Cases_on `r0` \\ simp[]
  >- (
    strip_tac
    \\ `exec_instr isa h (s with clock := s.clock + k) =
        (NONE, s0 with clock := s0.clock + k)` by (irule exec_instr_add_clock \\ fs[])
    \\ fs[] \\ first_x_assum drule \\ simp[])
  \\ strip_tac \\ gvs[]
  \\ imp_res_tac exec_instr_timeout
  \\ Cases_on `exec_instr isa h (s with clock := s.clock + k)` \\ rename1 `_ = (r1,s2)`
  \\ imp_res_tac exec_instr_io_mono \\ fs[]
  \\ Cases_on `r1` \\ simp[]
  \\ Cases_on `run_body isa xs s2` \\ imp_res_tac run_body_io_mono \\ fs[]
  \\ metis_tac[IS_PREFIX_TRANS]
QED

Theorem step_block_timeout_io[local]:
  step_block isa b s = (SOME (Stop TimeOut), s1) ⇒
  s1.ffi.io_events ≼
  (SND (step_block isa b (s with clock := s.clock + k))).ffi.io_events
Proof
  Cases_on `b` \\ rename1 `Block lo body t c` \\ simp[step_block_def]
  \\ Cases_on `run_body isa body (clear_flags s)` \\ rename1 `_ = (r0,s0)`
  \\ Cases_on `r0` \\ simp[]
  >- (
    strip_tac
    \\ `run_body isa body (clear_flags s with clock := s.clock + k) =
        (NONE, s0 with clock := s0.clock + k)`
         by (drule run_body_add_clock \\ fs[])
    \\ fs[]
    \\ imp_res_tac step_term_ffi
    \\ Cases_on `step_term isa t c (s0 with clock := s0.clock + k)`
    \\ imp_res_tac step_term_ffi \\ fs[])
  \\ strip_tac \\ gvs[]
  \\ drule run_body_timeout_io \\ disch_then (qspec_then `k` assume_tac) \\ fs[]
  \\ Cases_on `run_body isa body (clear_flags s with clock := s.clock + k)`
  \\ rename1 `_ = (r1,s2)` \\ fs[]
  \\ Cases_on `r1` \\ simp[]
  \\ Cases_on `step_term isa t c s2` \\ imp_res_tac step_term_ffi \\ fs[]
QED

Theorem run_blocks_timeout_io[local]:
  ∀bs s s1. run_blocks isa bs s = (Stop TimeOut, s1) ⇒
    s1.ffi.io_events ≼
    (SND (run_blocks isa bs (s with clock := s.clock + k))).ffi.io_events
Proof
  Induct \\ simp[run_blocks_def] \\ rpt gen_tac
  \\ Cases_on `step_block isa h s` \\ rename1 `_ = (r0,s0)`
  \\ Cases_on `r0` \\ simp[]
  >- (
    strip_tac
    \\ `step_block isa h (s with clock := s.clock + k) =
        (NONE, s0 with clock := s0.clock + k)` by (irule step_block_add_clock \\ fs[])
    \\ fs[] \\ first_x_assum drule \\ simp[])
  \\ strip_tac \\ gvs[]
  \\ drule step_block_timeout_io \\ disch_then (qspec_then `k` assume_tac)
  \\ Cases_on `step_block isa h (s with clock := s.clock + k)` \\ rename1 `_ = (r1,s2)`
  \\ fs[] \\ Cases_on `r1` \\ simp[]
  \\ Cases_on `run_blocks isa bs s2` \\ imp_res_tac run_blocks_io_mono \\ fs[]
  \\ metis_tac[IS_PREFIX_TRANS]
QED

Theorem evaluate_clock_io[local]:
  ∀isa s k.
    (SND (labSem$evaluate isa s)).ffi.io_events ≼
    (SND (labSem$evaluate isa (s with clock := s.clock + k))).ffi.io_events
Proof
  recInduct labSemTheory.evaluate_ind \\ rpt strip_tac
  \\ once_rewrite_tac [labSemTheory.evaluate_def] \\ simp[]
  \\ Cases_on `fetch s.pc s.code` \\ simp[]
  \\ rename1 `fetch s.pc s.code = SOME bs`
  \\ Cases_on `run_blocks isa bs s` \\ rename1 `_ = (nx, s0)`
  \\ Cases_on `nx = Stop TimeOut`
  >- (
    gvs[] \\ drule run_blocks_timeout_io \\ disch_then (qspec_then `k` assume_tac)
    \\ Cases_on `run_blocks isa bs (s with clock := s.clock + k)`
    \\ rename1 `_ = (nx1, s2)` \\ fs[]
    \\ Cases_on `nx1` \\ simp[]
    \\ Cases_on `labSem$evaluate isa (s2 with pc := l)`
    \\ imp_res_tac evaluate_io_mono \\ fs[]
    \\ metis_tac[IS_PREFIX_TRANS])
  \\ `run_blocks isa bs (s with clock := s.clock + k) =
      (nx, s0 with clock := s0.clock + k)` by (irule run_blocks_add_clock \\ fs[])
  \\ fs[] \\ Cases_on `nx` \\ fs[]
  \\ first_x_assum drule \\ disch_then (qspec_then `k` mp_tac) \\ simp[]
QED

Theorem lab_evaluate_io_events_mono:
  ∀k k'.
    (SND (labSem$evaluate isa (s with clock := k))).ffi.io_events ≼
    (SND (labSem$evaluate isa (s with clock := k + k'))).ffi.io_events
Proof
  rpt gen_tac
  \\ `s with clock := k + k' =
      (s with clock := k) with clock := (s with clock := k).clock + k'` by simp[]
  \\ pop_assum SUBST1_TAC \\ MATCH_ACCEPT_TAC evaluate_clock_io
QED

Theorem lab_evaluate_det:
  labSem$evaluate isa (s with clock := k1) = (r1,s1) ∧ r1 ≠ TimeOut ∧
  labSem$evaluate isa (s with clock := k2) = (r2,s2) ∧ r2 ≠ TimeOut ⇒
  r1 = r2 ∧ s1.ffi = s2.ffi
Proof
  strip_tac
  \\ wlog_tac `k1 ≤ k2` [`k1`,`k2`,`r1`,`r2`,`s1`,`s2`] >- metis_tac[NOT_LESS_EQUAL, LESS_IMP_LESS_OR_EQ]
  \\ qpat_x_assum `labSem$evaluate isa (s with clock := k1) = _` mp_tac
  \\ strip_tac
  \\ drule evaluate_add_clock \\ simp[]
  \\ disch_then (qspec_then `k2 - k1` mp_tac) \\ simp[]
  \\ strip_tac \\ gvs[]
QED

(* -- syntactic properties of programs -- *)

Definition block_label_def[simp]:
  block_label (Block lo _ _ _) = lo
End

(* the labels defined by a list of blocks *)
Definition extract_labels_def:
  extract_labels bs =
    FLAT (MAP (λb. case block_label b of NONE => [] | SOME l => [l]) bs)
End

Theorem extract_labels_simps[simp]:
  extract_labels [] = [] ∧
  extract_labels (Block NONE xs t _ :: bs) = extract_labels bs ∧
  extract_labels (Block (SOME l) xs t _ :: bs) = l :: extract_labels bs
Proof
  simp[extract_labels_def]
QED

Theorem extract_labels_append:
  extract_labels (bs1 ++ bs2) = extract_labels bs1 ++ extract_labels bs2
Proof
  simp[extract_labels_def]
QED

(* the labels that instructions and terminators refer to *)
Definition instr_labels_def[simp]:
  instr_labels (LocValue _ (Lab n1 n2)) = {(n1,n2)} ∧
  instr_labels _ = {}
End

Definition term_labels_def[simp]:
  term_labels (Goto (Lab n1 n2)) = {(n1,n2)} ∧
  term_labels (CondGoto _ (Lab n1 n2)) = {(n1,n2)} ∧
  term_labels _ = {}
End

Definition block_get_labels_def[simp]:
  block_get_labels (Block _ xs t _) =
    BIGUNION (IMAGE instr_labels (set xs)) ∪ term_labels t
End

Definition sec_get_labels_def[simp]:
  sec_get_labels (Section _ bs _) = BIGUNION (IMAGE block_get_labels (set bs))
End

Definition get_labels_def:
  get_labels code = BIGUNION (IMAGE sec_get_labels (set code))
End

Theorem get_labels_cons:
  get_labels (x::xs) = sec_get_labels x ∪ get_labels xs
Proof
  rw[get_labels_def]
QED

(* the labels that a program defines; label 0 names the entry of a
   section *)
Definition sec_get_code_labels_def[simp]:
  sec_get_code_labels (Section n bs _) =
    (n,0) INSERT IMAGE (λl. (n,l)) (set (extract_labels bs))
End

Definition get_code_labels_def:
  get_code_labels code = BIGUNION (IMAGE sec_get_code_labels (set code))
End

Theorem get_code_labels_nil[simp]:
  get_code_labels [] = {}
Proof
  rw[get_code_labels_def]
QED

Theorem get_code_labels_cons:
  get_code_labels (s::secs) = sec_get_code_labels s ∪ get_code_labels secs
Proof
  rw[get_code_labels_def]
QED

Theorem IMAGE_FST_get_code_labels:
  IMAGE FST (get_code_labels code) = set (MAP Section_num code)
Proof
  Induct_on `code` \\ simp[get_code_labels_cons]
  \\ Cases \\ simp[IMAGE_IMAGE, o_DEF]
  \\ rw[EXTENSION] \\ eq_tac \\ rw[] \\ simp[]
QED

(* label 0 names the first block of a section, and only that block *)
Definition sec_labels_ok_def[simp]:
  sec_labels_ok (Section k bs _) ⇔
    ∃b rest. bs = b :: rest ∧ block_label b = SOME 0 ∧
             ¬MEM 0 (extract_labels rest)
End

Definition no_share_mem_inst_def:
  no_share_mem_inst code ⇔
    EVERY (λs. EVERY (λb. case b of Block _ xs _ _ =>
                 EVERY (λi. ∀op r a. i ≠ ShareMem op r a) xs)
               (Section_blocks s)) code
End

Definition no_install_def:
  no_install code ⇔
    EVERY (λs. EVERY (λb. case b of Block _ xs _ _ => ¬MEM Install xs)
               (Section_blocks s)) code
End

(* all asm instructions are ok for the target configuration *)
Definition asm_insts_ok_def:
  asm_insts_ok c code ⇔
    EVERY (λs. EVERY (λb. case b of Block _ xs _ _ =>
                 EVERY (λi. ∀j. i = Asm j ⇒ inst_ok j c) xs)
               (Section_blocks s)) code
End
