(*
  Transformations of labLang programs that rewrite every block, possibly
  changing the instance: a generic simulation theorem.

  A pass f maps the blocks of a program for instance IP to blocks for
  instance IQ and keeps every block's label. If every transformed block
  is simulated by the original block (block_sim), then the transformed
  program has the same semantics as the original one.
*)
Theory lab_mapProps
Ancestors
  labLang labSem labProps lprefix_lub
Libs
  preamble

(* -- mapping the blocks of a program -- *)

Definition map_sec_def:
  map_sec f (Section n bs md) = Section n (MAP f bs) md
End

Definition map_blocks_def:
  map_blocks f code = MAP (map_sec f) code
End

(* the state of the transformed program: the code and the code oracle are
   mapped, the flags are fl, and the compile function is cmp *)
Definition tr_state_def:
  tr_state f cmp fl (s:('a,'c,'ffi,'i,'j) labSem$state) =
    <| ds := s.ds with flags := fl
     ; pc := s.pc
     ; code := map_blocks f s.code
     ; clock := s.clock
     ; ffi := s.ffi
     ; shared_mem_domain := s.shared_mem_domain
     ; ffi_save_regs := s.ffi_save_regs
     ; ptr_reg := s.ptr_reg
     ; len_reg := s.len_reg
     ; ptr2_reg := s.ptr2_reg
     ; len2_reg := s.len2_reg
     ; link_reg := s.link_reg
     ; malloc_oracle := s.malloc_oracle
     ; malloc_state := s.malloc_state
     ; malloc_arena := s.malloc_arena
     ; code_buffer := s.code_buffer
     ; compile := cmp
     ; compile_oracle := (I ## map_blocks f) o s.compile_oracle
     |> : ('a,'c,'ffi,'k,'l) labSem$state
End

Theorem tr_state_simps[simp]:
  (tr_state f cmp fl s).clock = s.clock ∧
  (tr_state f cmp fl s).pc = s.pc ∧
  (tr_state f cmp fl s).ffi = s.ffi ∧
  (tr_state f cmp fl s).code = map_blocks f s.code ∧
  tr_state f cmp fl (s with clock := k) = tr_state f cmp fl s with clock := k ∧
  tr_state f cmp fl (s with pc := l) = tr_state f cmp fl s with pc := l ∧
  (tr_state f cmp fl s).ds = s.ds with flags := fl ∧
  (tr_state f cmp fl s).shared_mem_domain = s.shared_mem_domain ∧
  (tr_state f cmp fl s).ffi_save_regs = s.ffi_save_regs ∧
  (tr_state f cmp fl s).ptr_reg = s.ptr_reg ∧
  (tr_state f cmp fl s).len_reg = s.len_reg ∧
  (tr_state f cmp fl s).ptr2_reg = s.ptr2_reg ∧
  (tr_state f cmp fl s).len2_reg = s.len2_reg ∧
  (tr_state f cmp fl s).link_reg = s.link_reg ∧
  (tr_state f cmp fl s).malloc_oracle = s.malloc_oracle ∧
  (tr_state f cmp fl s).malloc_state = s.malloc_state ∧
  (tr_state f cmp fl s).malloc_arena = s.malloc_arena ∧
  (tr_state f cmp fl s).code_buffer = s.code_buffer ∧
  (tr_state f cmp fl s).compile = cmp ∧
  (tr_state f cmp fl s).compile_oracle = (I ## map_blocks f) o s.compile_oracle ∧
  tr_state f cmp fl s with ds := d = tr_state f cmp d.flags (s with ds := d) ∧
  tr_state f cmp fl (s with ds := d with flags := fl') =
  tr_state f cmp fl (s with ds := d)
Proof
  simp[tr_state_def]
QED

(* -- the obligation of a pass: one block at a time -- *)

(* A transformed block runs as the original block, which may need d more
   clock. Results agree, also errors; when the result is not an error,
   the final states correspond again. The flags are arbitrary, because
   every block forgets them on entry. The original program compiles new
   code by transforming it and then compiling it with cmp. *)
Definition block_sim_def:
  block_sim (:'ffi) IP IQ f cmp ⇔
    ∀bl (s:('a,'c,'ffi,'i,'j) labSem$state) fl res (t1:('a,'c,'ffi,'k,'l) labSem$state).
      s.compile = (λc p. cmp c (map_blocks f p)) ∧
      step_block IQ (f bl) (tr_state f cmp fl s) = (res, t1) ⇒
      ∃d s1. step_block IP bl (s with clock := s.clock + d) = (res, s1) ∧
             (res ≠ SOME (Stop Error) ⇒ ∃fl1. tr_state f cmp fl1 s1 = t1)
End

(* -- code lookup commutes with the transformation -- *)

Theorem find_block_MAP:
  (∀b. block_label (f b) = block_label b) ⇒
  ∀bs. find_block m (MAP f bs) = OPTION_MAP (MAP f) (find_block m bs)
Proof
  strip_tac \\ Induct \\ simp[find_block_def]
  \\ rpt gen_tac
  \\ `∃lo b t c. h = Block lo b t c` by (Cases_on `h` \\ simp[])
  \\ `∃lo' b' t' c'. f h = Block lo' b' t' c'` by (Cases_on `f h` \\ simp[])
  \\ first_x_assum (qspec_then `h` mp_tac)
  \\ rw[find_block_def] \\ gvs[]
QED

Theorem fetch_map_blocks:
  (∀b. block_label (f b) = block_label b) ⇒
  fetch l (map_blocks f code) = OPTION_MAP (MAP f) (fetch l code)
Proof
  strip_tac \\ Cases_on `l` \\ simp[fetch_def, map_blocks_def]
  \\ `∀code. find_section n (MAP (map_sec f) code) =
             OPTION_MAP (MAP f) (find_section n code)` by (
    Induct \\ simp[find_section_def]
    \\ Cases \\ rw[find_section_def, map_sec_def])
  \\ simp[] \\ Cases_on `find_section n code` \\ simp[]
  \\ drule find_block_MAP \\ simp[]
QED

(* -- the compile function never changes -- *)

Theorem exec_instr_compile[local]:
  exec_instr isa i s = (res, s1) ⇒ s1.compile = s.compile
Proof
  Cases_on `i`
  >~ [`ShareMem m _ _`]
  >- (
    Cases_on `m`
    \\ simp[exec_instr_def, share_mem_op_def, share_mem_load_def,
            share_mem_store_def, dec_clock_def, clear_flags_def, AllCaseEqs()]
    \\ rw[] \\ simp[])
  >~ [`Install`]
  >- (
    simp[exec_instr_def, install_def, clear_flags_def]
    \\ Cases_on `s.compile_oracle 0` \\ simp[AllCaseEqs()] \\ rw[] \\ simp[])
  >~ [`Malloc`]
  >- (
    simp[exec_instr_def, malloc_def, clear_flags_def]
    \\ Cases_on `s.malloc_oracle 0` \\ simp[AllCaseEqs()] \\ rw[] \\ simp[])
  >~ [`LocValue _ l`]
  >- (
    Cases_on `l` \\ simp[exec_instr_def, clear_flags_def]
    \\ rpt strip_tac \\ gvs[])
  \\ simp[exec_instr_def, call_ffi_def, free_def, clear_flags_def, AllCaseEqs()]
  \\ rpt strip_tac \\ gvs[]
QED

Theorem run_body_compile[local]:
  ∀is s r s1. run_body isa is s = (r, s1) ⇒ s1.compile = s.compile
Proof
  Induct \\ simp[run_body_def]
  \\ rpt gen_tac
  \\ Cases_on `exec_instr isa h s` \\ rename1 `_ = (r0, s0)`
  \\ drule exec_instr_compile
  \\ Cases_on `r0` \\ rw[] \\ res_tac \\ simp[]
QED

Theorem step_block_compile[local]:
  step_block isa b s = (r, s1) ⇒ s1.compile = s.compile
Proof
  Cases_on `b` \\ rename1 `Block lo body t c`
  \\ simp[step_block_def]
  \\ Cases_on `run_body isa body (clear_flags s)` \\ rename1 `_ = (r0, s0)`
  \\ drule run_body_compile \\ simp[clear_flags_def]
  \\ Cases_on `r0` \\ rw[] \\ gvs[]
  \\ Cases_on `t` \\ Cases_on `c`
  \\ gvs[step_term_def, goto_def, dec_clock_def, cut_regs_def, AllCaseEqs()]
QED

Theorem run_blocks_compile[local]:
  ∀bs s r s1. run_blocks isa bs s = (r, s1) ⇒ s1.compile = s.compile
Proof
  Induct \\ simp[run_blocks_def]
  \\ rpt gen_tac
  \\ Cases_on `step_block isa h s` \\ rename1 `_ = (r0, s0)`
  \\ drule step_block_compile
  \\ Cases_on `r0` \\ rw[] \\ res_tac \\ simp[]
QED

(* -- passes that map instance instructions and conditions -- *)

Definition instr_map_def:
  instr_map g (Asm i) = Asm (g i) ∧
  instr_map g (LocValue r l) = LocValue r l ∧
  instr_map g (ShareMem m r a) = ShareMem m r a ∧
  instr_map g (CallFFI s) = CallFFI s ∧
  instr_map g Install = Install ∧
  instr_map g Malloc = Malloc ∧
  instr_map g Free = Free
End

Definition term_map_def:
  term_map h (Goto l) = Goto l ∧
  term_map h (CondGoto j l) = CondGoto (h j) l ∧
  term_map h FallThrough = FallThrough ∧
  term_map h (GotoReg r) = GotoReg r ∧
  term_map h Exit = Exit
End

(* an instance instruction g i runs as i, apart from the flags *)
Definition inst_sim_def:
  inst_sim IP IQ g ⇔
    ∀i (ds:'a dstate) fl.
      ∃fl1. IQ.inst (g i) (ds with flags := fl) =
            OPTION_MAP (λd. d with flags := fl1) (IP.inst i ds)
End

(* the target-neutral instance ignores the flags *)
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

Theorem asm_cond_flags:
  asm_cond j (ds with flags := fl) = asm_cond j (ds:'a dstate)
Proof
  PairCases_on `j`
  \\ `∀ri. ri_val ri (ds with flags := fl) = ri_val ri ds`
       by (Cases \\ simp[ri_val_def])
  \\ simp[asm_cond_def, get_reg_def]
QED

Theorem tr_state_clear_flags[simp]:
  clear_flags (tr_state f cmp fl s) = tr_state f cmp FEMPTY s ∧
  tr_state f cmp fl (clear_flags s) = tr_state f cmp fl s
Proof
  simp[tr_state_def, clear_flags_def]
QED

Theorem exec_instr_tr:
  inst_sim IP IQ g ∧ s.compile = (λc p. cmp c (map_blocks f p)) ∧
  exec_instr IQ (instr_map g i) (tr_state f cmp fl s) = (res, t1) ⇒
  ∃s1 fl1. exec_instr IP i (s:('a,'c,'ffi,'i,'j) labSem$state) = (res, s1) ∧
           t1 = tr_state f cmp fl1 s1
Proof
  Cases_on `i`
  >~ [`Asm j`]
  >- (
    rw[exec_instr_def, instr_map_def, inst_sim_def]
    \\ first_x_assum (qspecl_then [`j`,`s.ds`,`fl`] strip_assume_tac)
    \\ Cases_on `IP.inst j s.ds` \\ gvs[] \\ metis_tac[])
  >~ [`LocValue _ l`]
  >- (
    Cases_on `l` \\ rw[exec_instr_def, instr_map_def]
    \\ qexists_tac `FEMPTY` \\ simp[tr_state_def, set_reg_def])
  >~ [`ShareMem m _ _`]
  >- (
    Cases_on `m`
    \\ simp[exec_instr_def, instr_map_def, share_mem_op_def, share_mem_load_def,
            share_mem_store_def, dec_clock_def, clear_flags_def, sh_mem_ok_def,
            eff_addr_def, get_word_def, set_reg_def]
    \\ rw[] \\ gvs[AllCaseEqs()]
    \\ simp[tr_state_def, dstate_component_equality])
  >~ [`Install`]
  >- (
    simp[exec_instr_def, instr_map_def, clear_flags_def, install_def,
         call_regs_def]
    \\ Cases_on `s.compile_oracle 0` \\ rename1 `_ = (cfg, nc)`
    \\ Cases_on `nc` \\ simp[map_blocks_def]
    >- (
      rw[] \\ gvs[AllCaseEqs()]
      \\ simp[tr_state_def, dstate_component_equality])
    \\ rename1 `map_sec f sec` \\ Cases_on `sec` \\ simp[map_sec_def]
    \\ rw[] \\ gvs[AllCaseEqs(), shift_seq_def]
    \\ simp[tr_state_def, dstate_component_equality, map_blocks_def, map_sec_def,
            shift_seq_def, FUN_EQ_THM])
  >~ [`Malloc`]
  >- (
    simp[exec_instr_def, instr_map_def, clear_flags_def, malloc_def,
         call_regs_def, get_word_def]
    \\ Cases_on `s.malloc_oracle 0`
    \\ rw[] \\ gvs[AllCaseEqs()]
    \\ simp[tr_state_def, dstate_component_equality])
  >~ [`CallFFI _`]
  >- (
    simp[exec_instr_def, instr_map_def, clear_flags_def, call_ffi_def,
         call_regs_def, get_word_def]
    \\ rw[] \\ gvs[AllCaseEqs()]
    \\ simp[tr_state_def, dstate_component_equality])
  \\ simp[exec_instr_def, instr_map_def, clear_flags_def, free_def,
          call_regs_def, get_word_def]
  \\ rw[] \\ gvs[AllCaseEqs()]
  \\ simp[tr_state_def, dstate_component_equality]
QED

Theorem run_body_tr:
  inst_sim IP IQ g ⇒
  ∀body (s:('a,'c,'ffi,'i,'j) labSem$state) fl res t1.
    s.compile = (λc p. cmp c (map_blocks f p)) ∧
    run_body IQ (MAP (instr_map g) body) (tr_state f cmp fl s) = (res, t1) ⇒
    ∃s1 fl1. run_body IP body s = (res, s1) ∧ t1 = tr_state f cmp fl1 s1
Proof
  strip_tac \\ Induct
  >- (simp[run_body_def] \\ metis_tac[])
  \\ rpt gen_tac \\ simp[run_body_def]
  \\ Cases_on `exec_instr IQ (instr_map g h) (tr_state f cmp fl s)`
  \\ rename1 `_ = (r0, t0)`
  \\ strip_tac
  \\ drule_all exec_instr_tr \\ strip_tac
  \\ Cases_on `r0` \\ gvs[]
  >- (
    `s1.compile = s.compile` by (imp_res_tac exec_instr_compile \\ fs[])
    \\ first_x_assum (qspecl_then [`s1`,`fl1`,`res`,`t1`] mp_tac) \\ simp[])
  \\ metis_tac[]
QED

Theorem step_term_tr:
  (∀j l. t ≠ CondGoto j l) ∧
  step_term IQ (term_map h t) c (tr_state f cmp fl s) = (res, t1) ⇒
  ∃s1. step_term IP t c (s:('a,'c,'ffi,'i,'j) labSem$state) = (res, s1) ∧
       t1 = tr_state f cmp fl s1
Proof
  Cases_on `t` \\ Cases_on `c`
  \\ rw[term_map_def, step_term_def, goto_def, dec_clock_def, get_reg_def,
        get_word_def, cut_regs_def]
  \\ gvs[tr_state_def, AllCaseEqs()]
QED

(* a terminator of a pass that keeps the conditions, which mean the same
   whatever the flags *)
Theorem step_term_tr_cond:
  (∀j ds fl. IQ.cond j (ds with flags := fl) = IP.cond j ds) ∧
  step_term IQ t c (tr_state f cmp fl s) = (res, t1) ⇒
  ∃s1. step_term IP t c (s:('a,'c,'ffi,'i,'j) labSem$state) = (res, s1) ∧
       t1 = tr_state f cmp fl s1
Proof
  Cases_on `t` \\ Cases_on `c`
  \\ rw[step_term_def, goto_def, dec_clock_def, get_reg_def, get_word_def,
        cut_regs_def]
  \\ gvs[tr_state_def, AllCaseEqs()]
QED

(* -- the simulation, lifted to runs of blocks and to whole runs -- *)

Theorem run_blocks_tr:
  block_sim (:'ffi) IP IQ f cmp ⇒
  ∀bs (s:('a,'c,'ffi,'i,'j) labSem$state) fl nx (t1:('a,'c,'ffi,'k,'l) labSem$state).
    s.compile = (λc p. cmp c (map_blocks f p)) ∧
    run_blocks IQ (MAP f bs) (tr_state f cmp fl s) = (nx, t1) ⇒
    ∃d s1. run_blocks IP bs (s with clock := s.clock + d) = (nx, s1) ∧
           (nx ≠ Stop Error ⇒ ∃fl1. tr_state f cmp fl1 s1 = t1)
Proof
  strip_tac \\ Induct
  >- (rw[run_blocks_def] \\ qexists_tac `0` \\ simp[run_blocks_def])
  \\ rpt gen_tac \\ simp[run_blocks_def]
  \\ Cases_on `step_block IQ (f h) (tr_state f cmp fl s)`
  \\ rename1 `step_block IQ (f h) _ = (r0, t0)`
  \\ strip_tac
  \\ qpat_assum `block_sim _ _ _ _ _` (drule_all o REWRITE_RULE [block_sim_def])
  \\ strip_tac
  \\ Cases_on `r0` \\ simp[]
  >- (
    rpt strip_tac \\ gvs[]
    \\ `s1.compile = s.compile` by (imp_res_tac step_block_compile \\ fs[])
    \\ first_x_assum (qspecl_then [`s1`,`fl1`,`nx`,`t1`] mp_tac)
    \\ simp[] \\ strip_tac
    \\ rename1 `run_blocks IP bs (s1 with clock := d1 + s1.clock) = (nx,s2)`
    \\ qexistsl_tac [`d + d1`, `s2`]
    \\ qpat_x_assum `step_block IP h _ = (NONE,s1)` assume_tac
    \\ drule (Q.INST [`k` |-> `d1`] step_block_add_clock) \\ simp[])
  \\ rw[] \\ qexistsl_tac [`d`,`s1`] \\ gvs[]
QED

Theorem evaluate_tr:
  block_sim (:'ffi) IP IQ f cmp ∧ (∀b. block_label (f b) = block_label b) ⇒
  ∀k (s:('a,'c,'ffi,'i,'j) labSem$state) fl r (t1:('a,'c,'ffi,'k,'l) labSem$state).
    s.clock = k ∧ s.compile = (λc p. cmp c (map_blocks f p)) ∧
    evaluate IQ (tr_state f cmp fl s) = (r, t1) ⇒
    ∃d s1. evaluate IP (s with clock := s.clock + d) = (r, s1) ∧
           (r ≠ Error ⇒ ∃fl1. tr_state f cmp fl1 s1 = t1)
Proof
  strip_tac \\ completeInduct_on `k` \\ rpt strip_tac
  \\ qpat_x_assum `evaluate IQ _ = _` mp_tac
  \\ drule fetch_map_blocks \\ strip_tac
  \\ once_rewrite_tac [evaluate_def] \\ simp[]
  \\ Cases_on `fetch s.pc s.code` \\ simp[]
  \\ rename1 `fetch _ _ = SOME bs`
  \\ Cases_on `run_blocks IQ (MAP f bs) (tr_state f cmp fl s)`
  \\ rename1 `_ = (nx, t0)`
  \\ drule_all run_blocks_tr \\ strip_tac
  \\ Cases_on `nx` \\ simp[]
  >- (
    strip_tac \\ gvs[]
    \\ `s1.clock < s.clock` by (
      qpat_x_assum `run_blocks IQ _ _ = _` (mp_tac o MATCH_MP run_blocks_clock)
      \\ simp[])
    \\ `s1.compile = s.compile` by (imp_res_tac run_blocks_compile \\ fs[])
    \\ first_x_assum (qspec_then `s1.clock` mp_tac) \\ simp[]
    \\ disch_then (qspecl_then [`s1 with pc := l`,`fl1`,`r`,`t1`] mp_tac)
    \\ simp[] \\ strip_tac
    \\ rename1 `evaluate IP (s1 with <|pc := l; clock := d1 + s1.clock|>) = (r,s2)`
    \\ qexistsl_tac [`d + d1`, `s2`]
    \\ qpat_x_assum `run_blocks IP bs _ = _` assume_tac
    \\ drule (Q.INST [`k` |-> `d1`] run_blocks_add_clock) \\ simp[])
  \\ rw[] \\ qexistsl_tac [`d`,`s1`] \\ gvs[]
QED

(* -- semantics -- *)

Theorem lprefix_chain_evaluate[local]:
  lprefix_chain
    (IMAGE (λk. fromList (SND (labSem$evaluate isa (s with clock := k))).ffi.io_events)
       UNIV)
Proof
  simp[Once (GSYM o_DEF), IMAGE_COMPOSE]
  \\ irule prefix_chain_lprefix_chain
  \\ simp[prefix_chain_def, PULL_EXISTS]
  \\ metis_tac[LESS_EQ_CASES, LESS_EQ_EXISTS, lab_evaluate_io_events_mono]
QED

(* If every run of sQ is matched by a run of sP with more clock and the
   same result (and the same ffi state, unless it is an error), then the
   two have the same semantics. *)
Theorem semantics_eq_backward:
  (∀k r t1. evaluate IQ (sQ with clock := k) = (r,t1) ⇒
     ∃d s1. evaluate IP (sP with clock := k + d) = (r,s1) ∧
            (r ≠ Error ⇒ s1.ffi = t1.ffi)) ⇒
  semantics IQ sQ = semantics IP sP
Proof
  strip_tac
  \\ `∀k r t1. evaluate IP (sP with clock := k) = (r,t1) ∧ r ≠ TimeOut ⇒
        ∃t2. evaluate IQ (sQ with clock := k) = (r,t2) ∧
             (r ≠ Error ⇒ t2.ffi = t1.ffi)` by (
    rpt strip_tac
    \\ Cases_on `evaluate IQ (sQ with clock := k)` \\ rename1 `_ = (r2,t2)`
    \\ first_x_assum drule \\ strip_tac
    \\ qpat_x_assum `evaluate IP (sP with clock := k) = _` assume_tac
    \\ drule (Q.INST [`k` |-> `d`] evaluate_add_clock) \\ simp[]
    \\ strip_tac \\ gvs[])
  \\ simp[semantics_def]
  \\ IF_CASES_TAC
  >- (
    IF_CASES_TAC \\ simp[]
    \\ gvs[] \\ rename1 `FST (evaluate IQ (sQ with clock := k)) = Error`
    \\ Cases_on `evaluate IQ (sQ with clock := k)` \\ gvs[]
    \\ qpat_x_assum `∀k r t1. evaluate IQ _ = _ ⇒ _` drule \\ strip_tac
    \\ qpat_x_assum `∀k. FST (evaluate IP _) ≠ Error` (qspec_then `k + d` mp_tac)
    \\ simp[])
  \\ IF_CASES_TAC
  >- (
    gvs[] \\ rename1 `FST (evaluate IP (sP with clock := k)) = Error`
    \\ Cases_on `evaluate IP (sP with clock := k)` \\ gvs[]
    \\ qpat_x_assum `∀k r t1. evaluate IP _ = _ ∧ _ ⇒ _` drule \\ simp[]
    \\ strip_tac
    \\ qpat_x_assum `∀k. FST (evaluate IQ _) ≠ Error` (qspec_then `k` mp_tac)
    \\ simp[])
  \\ DEEP_INTRO_TAC some_intro \\ simp[] \\ conj_tac
  >- (
    rpt strip_tac \\ gvs[]
    \\ qpat_assum `∀k r t1. evaluate IQ _ = _ ⇒ _` drule \\ strip_tac
    \\ DEEP_INTRO_TAC some_intro \\ simp[] \\ conj_tac
    >- (
      rpt strip_tac \\ gvs[]
      \\ qpat_x_assum `∀k r t1. evaluate IP _ = _ ∧ _ ⇒ _` drule \\ simp[]
      \\ strip_tac \\ gvs[]
      \\ `Halt outcome = Halt outcome' ∧ t.ffi = t2.ffi` by (
        irule lab_evaluate_det \\ simp[] \\ rpt (first_assum (irule_at Any)))
      \\ gvs[])
    \\ metis_tac[])
  \\ strip_tac \\ DEEP_INTRO_TAC some_intro \\ simp[] \\ conj_tac
  >- (
    rpt strip_tac \\ gvs[]
    \\ qpat_x_assum `∀k r t1. evaluate IP _ = _ ∧ _ ⇒ _` drule \\ simp[]
    \\ metis_tac[])
  \\ strip_tac \\ irule IMP_build_lprefix_lub_EQ
  \\ simp[lprefix_chain_evaluate]
  \\ simp[lprefix_rel_def, PULL_EXISTS, LPREFIX_fromList, from_toList]
  \\ conj_tac
  \\ gen_tac \\ Cases_on `evaluate IQ (sQ with clock := k)`
  \\ qpat_assum `∀k r t1. evaluate IQ _ = _ ⇒ _` drule \\ strip_tac
  \\ `q ≠ Error` by (strip_tac \\ metis_tac[FST])
  \\ gvs[]
  >- (qexists_tac `k + d` \\ simp[])
  \\ qexists_tac `k`
  \\ `(SND (evaluate IP (sP with clock := k))).ffi.io_events ≼
      (SND (evaluate IP (sP with clock := k + d))).ffi.io_events`
       by simp[lab_evaluate_io_events_mono]
  \\ gvs[]
QED


Theorem semantics_tr:
  block_sim (:'ffi) IP IQ f cmp ∧ (∀b. block_label (f b) = block_label b) ∧
  s.compile = (λc p. cmp c (map_blocks f p)) ⇒
  semantics IQ (tr_state f cmp fl s) =
  semantics IP (s:('a,'c,'ffi,'i,'j) labSem$state)
Proof
  strip_tac \\ irule semantics_eq_backward \\ rpt strip_tac
  \\ drule evaluate_tr
  \\ disch_then (qspecl_then [`k`,`s with clock := k`,`fl`,`r`,`t1`] mp_tac)
  \\ simp[] \\ strip_tac
  \\ qexistsl_tac [`d`,`s1`] \\ rw[] \\ gvs[]
QED
