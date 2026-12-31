(*
  Properties about dataLang and its semantics
*)
Theory dataProps
Ancestors
  dataLang dataSem semanticsProps backendProps
Libs
  preamble

val _ = temp_delsimps ["NORMEQ_CONV"]
val _ = diminish_srw_ss ["ABBREV"]

Theorem OPTION_CASE_OPTION_MAP[local]:
  (option_CASE (OPTION_MAP f a) e g) = option_CASE a e (g o f)
Proof
  Cases_on `a`
  >> fs[]
QED

val s = ``s:('c,'ffi) dataSem$state``

Theorem initial_state_simp[simp]:
  (initial_state f c co cc pe aw k).clock = k ∧
  (initial_state f c co cc pe aw k).arch_width = aw ∧
  (initial_state f c co cc pe aw k).locals = LN ∧
  (initial_state f c co cc pe aw k).code = c ∧
  (initial_state f c co cc pe aw k).ffi = f ∧
  (initial_state f c co cc pe aw k).compile_oracle = co ∧
  (initial_state f c co cc pe aw k).compile = cc ∧
  (initial_state f c co cc pe aw k).stack = []
Proof
  srw_tac[][initial_state_def]
QED

Theorem initial_state_with_simp[simp]:
   (initial_state f c co cc pe aw k with clock := k' = initial_state f c co cc pe aw k') ∧
   (initial_state f c co cc pe aw k with stack := [] = initial_state f c co cc pe aw k) ∧
   (initial_state f c co cc pe aw k with locals := LN = initial_state f c co cc pe aw k)
Proof
  srw_tac[][initial_state_def]
QED

Theorem Boolv_11[simp]:
  dataSem$Boolv b1 = Boolv b2 ⇔ b1 = b2
Proof
  EVAL_TAC>>srw_tac[][]
QED

Theorem with_same_locals:
  (s with locals := s.locals) = s
Proof
  full_simp_tac(srw_ss())[state_component_equality]
QED

Definition var_corr_def:
  var_corr env corr t <=>
    EVERY2 (\v x. get_var v t = SOME x) corr env
End

Theorem get_vars_thm:
   !vs a t2. var_corr a vs t2 ==> (get_vars vs t2 = SOME a)
Proof
  Induct \\ Cases_on `a` \\ FULL_SIMP_TAC std_ss [get_vars_def]
  \\ FULL_SIMP_TAC (srw_ss()) [var_corr_def] \\ REPEAT STRIP_TAC
  \\ RES_TAC \\ FULL_SIMP_TAC std_ss []
QED

Theorem get_vars_append:
   ∀l1 l2 s. get_vars (l1 ++ l2) s = OPTION_BIND (get_vars l1 s)(λy1. OPTION_BIND (get_vars l2 s)(λy2. SOME(y1 ++ y2)))
Proof
  Induct >> simp[get_vars_def,OPTION_BIND_SOME,ETA_AX] >> srw_tac[][] >>
  BasicProvers.EVERY_CASE_TAC >> full_simp_tac(srw_ss())[]
QED

Theorem get_vars_reverse:
   ∀ls s ys. get_vars ls s = SOME ys ⇒ get_vars (REVERSE ls) s = SOME (REVERSE ys)
Proof
  Induct >> simp[get_vars_def] >> srw_tac[][get_vars_append] >>
  BasicProvers.EVERY_CASE_TAC >> full_simp_tac(srw_ss())[] >>
  srw_tac[][get_vars_def]
QED

Theorem EVERY_get_vars:
   !args s1 s2.
      EVERY (\a. lookup a s1 = lookup a s2) args ==>
      (get_vars args s1 = get_vars args s2)
Proof
  Induct \\ full_simp_tac(srw_ss())[get_vars_def,get_var_def] \\ REPEAT STRIP_TAC
  \\ RES_TAC \\ FULL_SIMP_TAC std_ss []
QED

Theorem get_vars_IMP_domain:
   !args x s vs. MEM x args /\ (get_vars args s = SOME vs) ==>
                  x IN domain s
Proof
  Induct \\ full_simp_tac(srw_ss())[get_vars_def,get_var_def] \\ REPEAT STRIP_TAC
  \\ every_case_tac \\ full_simp_tac(srw_ss())[] \\ SRW_TAC [] []
  \\ full_simp_tac(srw_ss())[domain_lookup]
QED

Theorem cut_state_opt_with_const:
  (cut_state_opt x (y with stack := z) = OPTION_MAP (λs. s with stack := z) (cut_state_opt x y)) ∧
  (cut_state_opt x (y with clock := k) = OPTION_MAP (λs. s with clock := k) (cut_state_opt x y)) ∧
  (cut_state_opt x (y with ptr_eq_oracle := pe) = OPTION_MAP (λs. s with ptr_eq_oracle := pe) (cut_state_opt x y))
Proof
  EVAL_TAC >> every_case_tac >> simp[]
QED

(* INFO: only used in bvi_to_dataProof *)
Theorem consume_space_add_space:
  consume_space k (add_space (t with locals := env1) k) =
  SOME (t with <| locals := env1 ; space := 0 |>)
Proof
  full_simp_tac(srw_ss())[consume_space_def,add_space_def,state_component_equality]
QED

(* -------------------------------------------------------------------------
   do_app_aux only reads and writes the refs, global, ffi and ptr_eq_oracle
   fields (and reads code and arch_width); do_app additionally reads and
   writes space (do_space), code and compile_oracle (Install). Both are
   independent of everything else, e.g. the locals, stack and clock.
   ------------------------------------------------------------------------- *)

(* fr only changes fields that do_app_aux neither reads nor writes *)
Definition aux_frame_def:
  aux_frame (fr : ('c,'ffi) dataSem$state -> ('c,'ffi) dataSem$state) ⇔
    ∀s r g f p.
      (fr s).refs = s.refs ∧ (fr s).global = s.global ∧ (fr s).ffi = s.ffi ∧
      (fr s).code = s.code ∧ (fr s).ptr_eq_oracle = s.ptr_eq_oracle ∧
      (fr s).arch_width = s.arch_width ∧
      fr s with refs := r = fr (s with refs := r) ∧
      fr s with global := g = fr (s with global := g) ∧
      fr s with ffi := f = fr (s with ffi := f) ∧
      fr s with ptr_eq_oracle := p = fr (s with ptr_eq_oracle := p)
End

(* fr only changes fields that do_app neither reads nor writes *)
Definition app_frame_def:
  app_frame (fr : ('c,'ffi) dataSem$state -> ('c,'ffi) dataSem$state) ⇔
    aux_frame fr ∧
    ∀s sp c co.
      (fr s).space = s.space ∧ (fr s).compile = s.compile ∧
      (fr s).compile_oracle = s.compile_oracle ∧
      fr s with space := sp = fr (s with space := sp) ∧
      fr s with code := c = fr (s with code := c) ∧
      fr s with compile_oracle := co = fr (s with compile_oracle := co)
End

Theorem do_app_aux_frame[local]:
  ∀fr op vs s. aux_frame fr ⇒
  do_app_aux op vs (fr s) = map_result (λ(x,y). (x,fr y)) I (do_app_aux op vs s)
Proof
  rw [aux_frame_def] \\ Cases_on ‘op’ \\ simp [do_app_aux_def]
  >~ [‘do_ffi’] >- (simp [do_ffi_def] \\ rpt (TOP_CASE_TAC \\ simp []))
  >~ [‘do_int_op i’] >- (
    Cases_on ‘i’ \\ simp [do_int_op_def] \\ rpt (TOP_CASE_TAC \\ simp []))
  >~ [‘do_block_op b’] >- (
    Cases_on ‘b’ \\ simp [do_block_op_def] \\ rpt (TOP_CASE_TAC \\ simp []))
  >~ [‘do_glob_op g’] >- (
    Cases_on ‘g’ \\ simp [do_glob_op_def] \\ rpt (TOP_CASE_TAC \\ simp []))
  >~ [‘do_mem_op m’] >- (
    Cases_on ‘m’
    >~ [‘CopyWord b’] >- (
      Cases_on ‘b’ \\ simp [do_mem_op_def] \\ rpt (TOP_CASE_TAC \\ simp []))
    >~ [‘CopyByte b’] >- (
      Cases_on ‘b’ \\ simp [do_mem_op_def] \\ rpt (TOP_CASE_TAC \\ simp []))
    \\ simp [do_mem_op_def] \\ rpt (TOP_CASE_TAC \\ simp []))
  >~ [‘do_thunk_op t’] >- (
    Cases_on ‘t’ \\ simp [do_thunk_op_def] \\ rpt (TOP_CASE_TAC \\ simp []))
  \\ rpt (TOP_CASE_TAC \\ simp [])
QED

Theorem do_app_frame[local]:
  ∀fr op vs s. app_frame fr ⇒
  do_app op vs (fr s) = map_result (λ(x,y). (x,fr y)) I (do_app op vs s)
Proof
  rw [app_frame_def] \\ drule do_app_aux_frame
  \\ fs [aux_frame_def] \\ strip_tac
  \\ rw [do_app_def]
  >- (simp [do_install_def, UNCURRY] \\ rpt (TOP_CASE_TAC \\ simp []))
  \\ ‘do_space op vs (fr s) = OPTION_MAP fr (do_space op vs s)’
    by rw [do_space_def, consume_space_def]
  \\ Cases_on ‘do_space op vs s’ \\ simp []
QED

Theorem do_app_with_stack:
  do_app op vs (s with stack := z) =
  map_result (λ(x,y). (x,y with stack := z)) I (do_app op vs s)
Proof
  qspec_then ‘λs. s with stack := z’ mp_tac do_app_frame
  \\ simp [app_frame_def, aux_frame_def]
QED

Theorem do_app_with_locals:
  do_app op vs (s with locals := z) =
  map_result (λ(x,y). (x,y with locals := z)) I (do_app op vs s)
Proof
  qspec_then ‘λs. s with locals := z’ mp_tac do_app_frame
  \\ simp [app_frame_def, aux_frame_def]
QED

Theorem do_app_with_clock:
  do_app op vs (s with clock := z) =
  map_result (λ(x,y). (x,y with clock := z)) I (do_app op vs s)
Proof
  qspec_then ‘λs. s with clock := z’ mp_tac do_app_frame
  \\ simp [app_frame_def, aux_frame_def]
QED

Theorem do_app_aux_with_space:
  do_app_aux op vs (s with space := z) =
  map_result (λ(x,y). (x,y with space := z)) I (do_app_aux op vs s)
Proof
  qspec_then ‘λs. s with space := z’ mp_tac do_app_aux_frame
  \\ simp [app_frame_def, aux_frame_def]
QED

Theorem do_app_aux_with_locals:
  do_app_aux op vs (s with locals := z) =
  map_result (λ(x,y). (x,y with locals := z)) I (do_app_aux op vs s)
Proof
  qspec_then ‘λs. s with locals := z’ mp_tac do_app_aux_frame
  \\ simp [app_frame_def, aux_frame_def]
QED

(* what a successful do_app_aux leaves unchanged *)
Theorem do_app_aux_Rval[local]:
  do_app_aux op vs x = Rval (y,z) ⇒
    z.stack = x.stack ∧ z.handler = x.handler ∧ z.locals = x.locals ∧
    z.clock = x.clock ∧ z.compile = x.compile ∧ z.space = x.space ∧
    z.code = x.code ∧ z.compile_oracle = x.compile_oracle ∧
    (op ≠ BlockOp PtrEqual ⇒ z.ptr_eq_oracle = x.ptr_eq_oracle) ∧
    x.ffi.io_events ≼ z.ffi.io_events
Proof
  Cases_on ‘op’ \\ simp [do_app_aux_def, AllCaseEqs()] \\ strip_tac \\ gvs []
  >~ [‘do_ffi’] >- gvs [do_ffi_def, AllCaseEqs(), ffiTheory.call_FFI_def]
  >~ [‘do_int_op i’] >- (Cases_on ‘i’ \\ gvs [do_int_op_def, AllCaseEqs()])
  >~ [‘do_block_op b’] >- (Cases_on ‘b’ \\ gvs [do_block_op_def, AllCaseEqs()])
  >~ [‘do_glob_op g’] >- (Cases_on ‘g’ \\ gvs [do_glob_op_def, AllCaseEqs()])
  >~ [‘do_mem_op m’] >- (
    Cases_on ‘m’
    >~ [‘CopyWord b’] >- (Cases_on ‘b’ \\ gvs [do_mem_op_def, AllCaseEqs()])
    >~ [‘CopyByte b’] >- (Cases_on ‘b’ \\ gvs [do_mem_op_def, AllCaseEqs()])
    \\ gvs [do_mem_op_def, AllCaseEqs()])
  >~ [‘do_thunk_op t’] >- (Cases_on ‘t’ \\ gvs [do_thunk_op_def, AllCaseEqs()])
QED

Theorem do_app_aux_const:
    do_app_aux op vs x = Rval (y,z) ⇒
    z.stack = x.stack ∧ z.handler = x.handler ∧ z.locals = x.locals ∧
    z.clock = x.clock ∧ z.compile = x.compile
Proof
  strip_tac \\ drule do_app_aux_Rval \\ simp []
QED

Theorem do_app_Rval[local]:
  do_app op vs x = Rval (y,z) ⇒
    z.stack = x.stack ∧ z.handler = x.handler ∧ z.locals = x.locals ∧
    z.clock = x.clock ∧ z.compile = x.compile ∧
    (op ≠ BlockOp PtrEqual ∧ op ≠ Install ⇒ z.ptr_eq_oracle = x.ptr_eq_oracle) ∧
    x.ffi.io_events ≼ z.ffi.io_events
Proof
  strip_tac \\ Cases_on ‘op = Install’ \\ gvs [do_app_def]
  >- (gvs [do_install_def, AllCaseEqs()] \\ pairarg_tac \\ gvs [AllCaseEqs()])
  \\ gvs [do_space_def, consume_space_def, AllCaseEqs()]
  \\ drule do_app_aux_Rval \\ simp []
QED

Theorem do_app_const:
   do_app op vs x = Rval (y,z) ⇒
    z.stack = x.stack ∧ z.handler = x.handler ∧ z.locals = x.locals ∧
    z.clock = x.clock ∧ z.compile = x.compile
Proof
  strip_tac \\ drule do_app_Rval \\ simp []
QED

Theorem do_app_ptr_eq_oracle:
  op ≠ BlockOp PtrEqual ∧ op ≠ Install ∧ do_app op vs s = Rval (v,s1) ⇒
  s1.ptr_eq_oracle = s.ptr_eq_oracle
Proof
  strip_tac \\ drule do_app_Rval \\ simp []
QED

Theorem do_app_io_events_mono:
   do_app x y z = Rval (a,b) ⇒
   z.ffi.io_events ≼ b.ffi.io_events
Proof
  strip_tac \\ drule do_app_Rval \\ simp []
QED

Theorem do_app_aux_err:
   do_app_aux op vs s = Rerr e ⇒ (e = Rabort Rtype_error)
                             \/
                             (?i x. op = FFI i /\ e = Rabort (Rffi_error x))
Proof
  Cases_on ‘op’ \\ simp [do_app_aux_def, AllCaseEqs()] \\ strip_tac \\ gvs []
  >~ [‘do_ffi’] >- gvs [do_ffi_def, AllCaseEqs()]
  >~ [‘do_int_op i’] >- (Cases_on ‘i’ \\ gvs [do_int_op_def, AllCaseEqs()])
  >~ [‘do_block_op b’] >- (Cases_on ‘b’ \\ gvs [do_block_op_def, AllCaseEqs()])
  >~ [‘do_glob_op g’] >- (Cases_on ‘g’ \\ gvs [do_glob_op_def, AllCaseEqs()])
  >~ [‘do_mem_op m’] >- (
    Cases_on ‘m’
    >~ [‘CopyWord b’] >- (Cases_on ‘b’ \\ gvs [do_mem_op_def, AllCaseEqs()])
    >~ [‘CopyByte b’] >- (Cases_on ‘b’ \\ gvs [do_mem_op_def, AllCaseEqs()])
    \\ gvs [do_mem_op_def, AllCaseEqs()])
  >~ [‘do_thunk_op t’] >- (Cases_on ‘t’ \\ gvs [do_thunk_op_def, AllCaseEqs()])
QED

Theorem do_app_err:
   do_app op vs s = Rerr e ⇒ (e = Rabort Rtype_error)
                             \/
                             (?i x. op = FFI i /\ e = Rabort (Rffi_error x))
Proof
  strip_tac \\ Cases_on ‘op = Install’ \\ gvs [do_app_def]
  >- (gvs [do_install_def, AllCaseEqs()] \\ pairarg_tac \\ gvs [AllCaseEqs()])
  \\ gvs [do_space_def, consume_space_def, AllCaseEqs()]
  \\ drule do_app_aux_err \\ simp []
QED

Theorem do_app_Rerr:
   dataSem$do_app op vs s = Rerr e ⇒ (e = Rabort Rtype_error)
                             \/
                             (?i x. op = FFI i /\ e = Rabort (Rffi_error x))
Proof
  strip_tac \\ imp_res_tac do_app_err \\ fs []
QED

Theorem do_app_locals:
   (do_app op x s = Rval (q,r)) ==>
   (do_app op x (s with locals := extra) = Rval (q,r with locals := extra))
Proof
   simp[do_app_with_locals]
QED

Theorem do_app_change_clock:
  (do_app op args s1 = Rval (res,s2)) ==>
   (do_app op args (s1 with clock := ck) = Rval (res,s2 with clock := ck))
Proof
  simp [do_app_with_clock]
QED

Theorem do_app_change_clock_err:
  (do_app op args s1 = Rerr e) ==>
  (do_app op args (s1 with clock := ck) = Rerr e)
Proof
  simp [do_app_with_clock]
QED

Theorem do_space_alt:
  do_space op vs s =
      if op_space_reset op
      then SOME (s with space := 0)
      else consume_space (op_space_req op (LENGTH vs)) s
Proof
  rw [do_space_def, consume_space_def, state_component_equality]
QED

Theorem Seq_Skip:
  evaluate (Seq c Skip,s) = evaluate (c,s)
Proof
  full_simp_tac(srw_ss())[evaluate_def]
  \\ Cases_on `evaluate (c,s)` \\ full_simp_tac(srw_ss())[LET_DEF] \\ SRW_TAC [] []
QED

Theorem jump_exc_swap[local]:
  s1.handler = s.handler ∧ s1.stack = s.stack ⇒
  (∀env.
     jump_exc (s1 with locals := env) =
     OPTION_MAP (λr. s1 with <|locals := r.locals; stack := r.stack;
                               handler := r.handler|>)
       (jump_exc s)) ∧
  (∀env xs.
     jump_exc (s1 with <|locals := env; stack := xs|>) =
     OPTION_MAP (λr. s1 with <|locals := r.locals; stack := r.stack;
                               handler := r.handler|>)
       (jump_exc (s with stack := xs)))
Proof
  rw [jump_exc_def] \\ every_case_tac \\ gvs []
QED

Theorem evaluate_stack_swap:
  !c ^s.
     case evaluate (c,s) of
          | (SOME (Rerr(Rabort Rtype_error)),s1) => T
          | (SOME (Rerr(Rabort a)),s1) => (s1.stack = [])
              /\ (!xs. (LENGTH s.stack = LENGTH xs) ==>
                       evaluate (c,s with stack := xs) =
                         (SOME (Rerr(Rabort a)),s1))
          | (SOME (Rerr (Rraise (Exn t))),s1) =>
                (?s2. (jump_exc s = SOME s2) /\ (s2.locals = s1.locals) /\
                      (s2.stack = s1.stack)  /\ (s2.handler = s1.handler) /\
                      (!xs s7. (jump_exc (s with stack := xs) = SOME s7) /\
                               (LENGTH s.stack = LENGTH xs) ==>
                               (evaluate (c,s with stack := xs) =
                                  (SOME (Rerr (Rraise (Exn t))),
                                   s1 with <| stack := s7.stack ;
                                              handler := s7.handler ;
                                              locals := s7.locals |>))))
          | (res,s1) => (s1.stack = s.stack) /\ (s1.handler = s.handler) /\
                        (!xs. (LENGTH s.stack = LENGTH xs) ==>
                                evaluate (c,s with stack := xs) =
                                  (res, s1 with stack := xs))
Proof
  recInduct evaluate_ind \\ rpt strip_tac
  >~ [`Join`]
  >- suspend "Join"
  >~ [`Exit`]
  >- suspend "Exit"
  >- suspend "Skip"
  >- suspend "Move"
  >- suspend "Assign"
  >- suspend "Tick"
  >- suspend "MakeSpace"
  >- suspend "Raise"
  >- suspend "Return"
  >- suspend "Seq"
  >- suspend "If"
  >- suspend "Force"
  \\ suspend "Call"
QED

Resume evaluate_stack_swap[Skip]:
  simp [evaluate_def]
QED

Resume evaluate_stack_swap[Move]:
  simp [evaluate_def] \\ rpt (TOP_CASE_TAC \\ gvs [set_var_def])
QED

Resume evaluate_stack_swap[Assign]:
  simp [evaluate_def]
  \\ Cases_on ‘op_requires_names op ⇔ names_opt = NONE’ \\ simp []
  \\ Cases_on ‘get_vars args s.locals’ \\ simp []
  \\ Cases_on ‘cut_state_opt names_opt s’ \\ simp [cut_state_opt_with_const]
  \\ rename1 ‘cut_state_opt names_opt s = SOME s1’
  \\ ‘s1.stack = s.stack ∧ s1.handler = s.handler’
    by gvs [cut_state_opt_def, cut_state_def, AllCaseEqs()]
  \\ Cases_on ‘do_app op x s1’ \\ simp [do_app_with_stack]
  >- (PairCases_on ‘a’ \\ imp_res_tac do_app_const \\ gvs [set_var_def])
  \\ imp_res_tac do_app_err \\ gvs [flush_state_def]
QED

Resume evaluate_stack_swap[Tick]:
  simp [evaluate_def] \\ rpt (TOP_CASE_TAC \\ gvs [dec_clock_def, flush_state_def])
QED

Resume evaluate_stack_swap[MakeSpace]:
  simp [evaluate_def] \\ rpt (TOP_CASE_TAC \\ gvs [add_space_def])
QED

Resume evaluate_stack_swap[Raise]:
  simp [evaluate_def] \\ rpt (TOP_CASE_TAC \\ gvs [jump_exc_def, AllCaseEqs()])
  \\ rw [] \\ simp [state_component_equality]
QED

Resume evaluate_stack_swap[Return]:
  simp [evaluate_def] \\ rpt (TOP_CASE_TAC \\ gvs [flush_state_def])
QED

Resume evaluate_stack_swap[Seq]:
  simp [evaluate_def]
  \\ Cases_on ‘evaluate (c1,s)’ \\ rename1 ‘evaluate (c1,s) = (r1,s1)’
  \\ Cases_on ‘r1’ \\ gvs []
  >- (rpt (TOP_CASE_TAC \\ gvs []) \\ gvs [jump_exc_def, AllCaseEqs(), PULL_EXISTS])
  \\ Cases_on ‘x’ \\ gvs [] \\ rpt (TOP_CASE_TAC \\ gvs []) \\ rw [] \\ gvs []
  \\ qpat_x_assum ‘∀xs s7. _’ drule \\ simp []
QED

Resume evaluate_stack_swap[If]:
  simp [evaluate_def] \\ Cases_on ‘get_var n s.locals’ \\ gvs [] \\ rw [] \\ gvs []
QED

Resume evaluate_stack_swap[Force]:
  simp [evaluate_def]
  \\ Cases_on ‘get_var src s.locals’ \\ simp []
  \\ rename1 ‘get_var src s.locals = SOME tv’
  \\ Cases_on ‘dest_thunk tv s.refs’ \\ simp []
  \\ rename1 ‘dest_thunk tv s.refs = IsThunk m fv’
  \\ Cases_on ‘m’ \\ simp []
  >- (rpt (TOP_CASE_TAC \\ gvs [flush_state_def, set_var_def]))
  \\ Cases_on ‘find_code (SOME loc) [tv; fv] s.code’ \\ simp []
  \\ rename1 ‘find_code (SOME loc) [tv; fv] s.code = SOME fc’
  \\ PairCases_on ‘fc’ \\ simp []
  \\ namedCases_on ‘ret’ ["", "rp"] \\ gvs []
  >- (
    Cases_on ‘s.clock = 0’ \\ gvs []
    \\ rpt (TOP_CASE_TAC \\ gvs [])
    \\ gvs [call_env_def, dec_clock_def, jump_exc_def, AllCaseEqs(), PULL_EXISTS])
  \\ PairCases_on ‘rp’ \\ gvs []
  \\ Cases_on ‘cut_env rp1 s.locals’ \\ gvs []
  \\ rename1 ‘cut_env rp1 s.locals = SOME env’
  \\ Cases_on ‘s.clock = 0’ \\ gvs []
  >- gvs [call_env_def, push_env_def, dec_clock_def]
  \\ qabbrev_tac ‘s1 = call_env fc0 (push_env env F (dec_clock s))’
  \\ ‘s1.stack = Env env :: s.stack ∧ s1.handler = s.handler ∧
      ∀xs. call_env fc0 (push_env env F (dec_clock (s with stack := xs))) =
           s1 with stack := Env env :: xs’ by
    simp [Abbr ‘s1’, call_env_def, push_env_def, dec_clock_def]
  \\ gvs []
  \\ Cases_on ‘evaluate (fc1,s1)’ \\ rename1 ‘evaluate (fc1,s1) = (r2,s2)’
  \\ Cases_on ‘r2’ \\ gvs [] \\ Cases_on ‘x’ \\ gvs []
  >- (Cases_on ‘LENGTH a = 1’ \\ gvs [pop_env_def, set_var_def])
  \\ reverse (Cases_on ‘e’) \\ gvs [] \\ Cases_on ‘a’ \\ gvs []
  \\ gvs [jump_exc_def, AllCaseEqs(), PULL_EXISTS, LASTN_ALT]
QED

Resume evaluate_stack_swap[Call]:
  simp [evaluate_def]
  \\ Cases_on ‘get_vars args s.locals’ \\ simp []
  \\ rename1 ‘get_vars args s.locals = SOME vs’
  \\ Cases_on ‘find_code dest vs s.code’ \\ simp []
  \\ rename1 ‘find_code dest vs s.code = SOME fc’
  \\ PairCases_on ‘fc’ \\ simp []
  \\ namedCases_on ‘ret’ ["", "rp"] \\ simp []
  >- (
    Cases_on ‘handler’ \\ gvs []
    \\ Cases_on ‘s.clock = 0’ \\ gvs [flush_state_def]
    \\ rpt (TOP_CASE_TAC \\ gvs [])
    \\ gvs [call_env_def, dec_clock_def, jump_exc_def, AllCaseEqs(), PULL_EXISTS])
  \\ PairCases_on ‘rp’ \\ gvs []
  \\ Cases_on ‘ALL_DISTINCT rp0’ \\ gvs []
  \\ Cases_on ‘cut_env rp1 s.locals’ \\ gvs []
  \\ rename1 ‘cut_env rp1 s.locals = SOME env’
  \\ Cases_on ‘s.clock = 0’ \\ gvs []
  >- (rw [] \\ Cases_on ‘handler’ \\ gvs [call_env_def, push_env_def, dec_clock_def])
  \\ Cases_on ‘handler’ \\ gvs []
  >- (
    qabbrev_tac ‘s1 = call_env fc0 (push_env env F (dec_clock s))’
    \\ ‘s1.stack = Env env :: s.stack ∧ s1.handler = s.handler ∧
        ∀xs. call_env fc0 (push_env env F (dec_clock (s with stack := xs))) =
             s1 with stack := Env env :: xs’ by
      simp [Abbr ‘s1’, call_env_def, push_env_def, dec_clock_def]
    \\ gvs []
    \\ Cases_on ‘evaluate (fc1,s1)’ \\ rename1 ‘evaluate (fc1,s1) = (r2,s2)’
    \\ Cases_on ‘r2’ \\ gvs [] \\ Cases_on ‘x’ \\ gvs []
    >- (Cases_on ‘LENGTH a = LENGTH rp0’ \\ gvs [pop_env_def, set_vars_def])
    \\ reverse (Cases_on ‘e’) \\ gvs [] \\ Cases_on ‘a’ \\ gvs []
    \\ gvs [jump_exc_def, AllCaseEqs(), PULL_EXISTS, LASTN_ALT])
  \\ PairCases_on ‘x’
  \\ qabbrev_tac ‘s1 = call_env fc0 (push_env env T (dec_clock s))’
  \\ ‘s1.stack = Exc env s.handler :: s.stack ∧ s1.handler = LENGTH s.stack ∧
      ∀xs. LENGTH xs = LENGTH s.stack ⇒
           call_env fc0 (push_env env T (dec_clock (s with stack := xs))) =
           s1 with stack := Exc env s.handler :: xs’ by
    simp [Abbr ‘s1’, call_env_def, push_env_def, dec_clock_def]
  \\ gvs []
  \\ Cases_on ‘evaluate (fc1,s1)’ \\ rename1 ‘evaluate (fc1,s1) = (r2,s2)’
  \\ Cases_on ‘r2’ \\ gvs [] \\ Cases_on ‘x’ \\ gvs []
  >- (Cases_on ‘LENGTH a = LENGTH rp0’ \\ gvs [pop_env_def, set_vars_def])
  \\ reverse (Cases_on ‘e’) \\ gvs []
  >- (Cases_on ‘a’ \\ gvs [])
  \\ namedCases_on ‘a’ ["v", "k ws"] \\ gvs []
  \\ qpat_x_assum ‘jump_exc s1 = _’ mp_tac
  \\ simp [jump_exc_def, LASTN_ALT] \\ strip_tac \\ gvs []
  \\ ‘∀xs. LENGTH xs = LENGTH s2.stack ⇒
           evaluate (fc1, s1 with stack := HD s1.stack :: xs) =
           (SOME (Rerr (Rraise (Exn v))), s2 with stack := xs)’ by
    (rw []
     \\ qpat_x_assum ‘∀xs s7. _’ (qspecl_then [‘HD s1.stack :: xs’,
           ‘s1 with <|locals := s2.locals; stack := xs; handler := s2.handler|>’] mp_tac)
     \\ simp [jump_exc_def, LASTN_ALT, state_component_equality])
  \\ gvs [set_var_def] \\ rpt (TOP_CASE_TAC \\ gvs [])
  \\ gvs [jump_exc_def, AllCaseEqs(), PULL_EXISTS]
QED

Resume evaluate_stack_swap[Join]:
  fs [evaluate_def]
  \\ Cases_on `cut_env names0 s.locals` \\ gvs []
  \\ rename1 `cut_env names0 s.locals = SOME env0`
  \\ Cases_on `evaluate (c1,s with locals := env0)`
  \\ rename1 `evaluate (c1,_) = (res1,s1)`
  \\ `∀env. jump_exc (s with locals := env) = jump_exc s` by simp [jump_exc_def]
  \\ `∀env xs. jump_exc (s with <|locals := env; stack := xs|>) =
               jump_exc (s with stack := xs)`
    by simp [jump_exc_def]
  \\ fs []
  \\ Cases_on `∃vs env1. res1 = SOME (Rerr (Rraise (ExitTo 0 vs))) ∧
                         cut_env names1 s1.locals = SOME env1`
  >- (
    gvs []
    \\ Cases_on `evaluate (c2,s1 with locals := env1)`
    \\ rename1 `evaluate (c2,_) = (res2,s2)`
    \\ drule_all jump_exc_swap \\ strip_tac
    \\ Cases_on `cut_env names2 s2.locals` \\ Cases_on `res2` \\ gvs []
    \\ rpt (TOP_CASE_TAC \\ gvs [])
    \\ gvs [PULL_EXISTS]
    \\ rpt strip_tac \\ first_x_assum drule_all \\ simp [])
  \\ last_x_assum kall_tac
  \\ rpt (TOP_CASE_TAC \\ gvs [])
  \\ gvs [AllCaseEqs()]
  \\ rpt strip_tac \\ first_x_assum drule_all \\ simp []
QED

Resume evaluate_stack_swap[Exit]:
  simp [evaluate_def]
QED

Finalise evaluate_stack_swap;

Theorem evaluate_stack:
   !c ^s.
      case evaluate (c,s) of
      | (SOME (Rerr(Rabort Rtype_error)),s1) => T
      | (SOME (Rerr(Rabort _)),s1) => (s1.stack = [])
      | (SOME (Rerr (Rraise (Exn _))),s1) =>
            (?s2. (jump_exc s = SOME s2) /\ (s2.locals = s1.locals) /\
                  (s2.stack = s1.stack) /\ (s2.handler = s1.handler))
      | (_,s1) => (s1.stack = s.stack) /\ (s1.handler = s.handler)
Proof
  REPEAT STRIP_TAC \\ ASSUME_TAC (SPEC_ALL evaluate_stack_swap)
  \\ every_case_tac \\ fs[LET_DEF]
QED

Theorem evaluate_NONE_jump_exc:
  (evaluate (c,^s) = (NONE,u1)) /\ (jump_exc u1 = SOME x) ==>
    (jump_exc s = SOME (s with <| stack := x.stack ;
                                  handler := x.handler ;
                                  locals := x.locals |>))
Proof
  REPEAT STRIP_TAC \\ MP_TAC (Q.SPECL [`c`,`s`] evaluate_stack) \\ full_simp_tac(srw_ss())[]
  \\ full_simp_tac(srw_ss())[jump_exc_def] \\ REPEAT STRIP_TAC \\ full_simp_tac(srw_ss())[]
  \\ every_case_tac >> full_simp_tac(srw_ss())[]
  \\ SRW_TAC [] []
QED

Theorem evaluate_NONE_jump_exc_ALT:
   (evaluate (c,^s) = (NONE,u1)) /\ (jump_exc s = SOME x) ==>
    (jump_exc u1 = SOME (u1 with <| stack := x.stack ;
                                    handler := x.handler ;
                                    locals := x.locals |>))
Proof
  REPEAT STRIP_TAC \\ MP_TAC (Q.SPECL [`c`,`s`] evaluate_stack) \\ full_simp_tac(srw_ss())[]
  \\ full_simp_tac(srw_ss())[jump_exc_def] \\ REPEAT STRIP_TAC \\ full_simp_tac(srw_ss())[]
  \\ every_case_tac >> full_simp_tac(srw_ss())[]
  \\ SRW_TAC [] []
QED

Theorem evaluate_locals_LN_lemma[local]:
  !c ^s.
      FST (evaluate (c,s)) <> NONE /\
      FST (evaluate (c,s)) <> SOME (Rerr(Rabort Rtype_error)) ==>
      ((SND (evaluate (c,s))).locals = LN) \/
      ?t. FST (evaluate (c,s)) = SOME (Rerr(Rraise t))
Proof
  recInduct evaluate_ind \\ REPEAT STRIP_TAC \\ full_simp_tac(srw_ss())[evaluate_def]
  \\ every_case_tac \\ full_simp_tac(srw_ss())[call_env_def,flush_state_def,fromList_def]
  \\ imp_res_tac do_app_err >> full_simp_tac(srw_ss())[] >> rev_full_simp_tac(srw_ss())[]
  \\ SRW_TAC [] [] \\ full_simp_tac(srw_ss())[LET_DEF] \\ SRW_TAC [] [] \\ full_simp_tac(srw_ss())[]
  \\ rpt(TOP_CASE_TAC >> fs[] >> rveq)
  \\ fs[markerTheory.Abbrev_def]
  \\ rpt(TOP_CASE_TAC >> fs[] >> rveq)
QED

Theorem evaluate_locals_LN:
   !c ^s res t.
      (evaluate (c,s) = (res,t)) /\ res <> NONE /\ res <> SOME (Rerr(Rabort Rtype_error)) ==>
      (t.locals = LN) \/ ?t. res = SOME (Rerr(Rraise t))
Proof
  REPEAT STRIP_TAC \\ MP_TAC (SPEC_ALL evaluate_locals_LN_lemma) \\ full_simp_tac(srw_ss())[]
QED

Definition locals_ok_def:
  locals_ok l1 l2 =
    !v x. (sptree$lookup v l1 = SOME x) ==> (sptree$lookup v l2 = SOME x)
End

Theorem locals_ok_IMP:
   locals_ok l1 l2 ==> domain l1 SUBSET domain l2
Proof
  full_simp_tac(srw_ss())[locals_ok_def,SUBSET_DEF,domain_lookup] \\ METIS_TAC []
QED

Theorem locals_ok_refl:
   !l. locals_ok l l
Proof
  full_simp_tac(srw_ss())[locals_ok_def]
QED

Theorem locals_ok_cut_env:
   locals_ok l1 l2 /\
    (cut_env names l1 = SOME x) ==>
    (cut_env names l2 = SOME x)
Proof
  full_simp_tac(srw_ss())[cut_env_def] \\ SRW_TAC [] []
  THEN1 (IMP_RES_TAC locals_ok_IMP \\ IMP_RES_TAC SUBSET_TRANS)
  \\ full_simp_tac(srw_ss())[lookup_inter_alt] \\ SRW_TAC [] []
  \\ full_simp_tac(srw_ss())[locals_ok_def,domain_lookup,SUBSET_DEF,PULL_EXISTS]
  \\ full_simp_tac(srw_ss())[oneTheory.one] \\ RES_TAC \\ RES_TAC \\ full_simp_tac(srw_ss())[]
QED

Theorem locals_ok_get_var:
   locals_ok s l /\
    (get_var x s = SOME w) ==>
    (get_var x l = SOME w)
Proof
  full_simp_tac(srw_ss())[locals_ok_def,get_var_def]
QED

Theorem locals_ok_get_vars:
   !x w.
      locals_ok s l /\
      (get_vars x s = SOME w) ==>
      (get_vars x l = SOME w)
Proof
  Induct \\ full_simp_tac(srw_ss())[get_vars_def] \\ REPEAT STRIP_TAC
  \\ Cases_on `get_var h s` \\ full_simp_tac(srw_ss())[]
  \\ Cases_on `get_vars x s` \\ full_simp_tac(srw_ss())[]
  \\ IMP_RES_TAC locals_ok_get_var \\ full_simp_tac(srw_ss())[]
QED

Theorem locals_ok_insert[local]:
  locals_ok a b ⇒ locals_ok (insert k v a) (insert k v b)
Proof
  rw[locals_ok_def, lookup_insert] \\ every_case_tac \\ gvs[]
QED

(* Under locals_ok, the narrow cut in evaluate(Assign) succeeds on the larger
   locals and yields a state equal up to (and locals_ok on) its locals. *)
Theorem cut_state_opt_locals_ok[local]:
  locals_ok s.locals l ∧ cut_state_opt names_opt s = SOME s1 ⇒
  ∃l'. cut_state_opt names_opt (s with locals := l) = SOME (s1 with locals := l') ∧
       locals_ok s1.locals l'
Proof
  Cases_on `names_opt` \\ rw[cut_state_opt_def, cut_state_def]
  >- (qexists_tac `l` \\ fs[state_component_equality])
  \\ gvs[AllCaseEqs()]
  \\ rename1 `cut_env nm s.locals = SOME env`
  \\ drule_all locals_ok_cut_env \\ rw[]
  \\ qexists_tac `env` \\ fs[state_component_equality, locals_ok_refl]
QED

Theorem evaluate_locals:
  !c s res s2 vars l.
      res <> SOME (Rerr(Rabort Rtype_error)) /\ (evaluate (c,s) = (res,s2)) /\
      locals_ok s.locals l ==>
      ?w. (evaluate (c, s with locals := l) =
             (res,if res = NONE ∨ ∃k vs. res = SOME (Rerr (Rraise (ExitTo k vs)))
                  then s2 with locals := w else s2)) /\
          locals_ok s2.locals w
Proof
  recInduct evaluate_ind \\ REPEAT STRIP_TAC \\ full_simp_tac(srw_ss())[evaluate_def]
  >- suspend "Skip"
  >- suspend "Move"
  >- suspend "Assign"
  >- suspend "Tick"
  >- suspend "MakeSpace"
  >- suspend "Raise"
  >- suspend "Return"
  >- suspend "Seq"
  >- suspend "If"
  >- suspend "Force"
  >- suspend "Join"
  >- suspend "Exit"
  \\ suspend "Call"
QED

Resume evaluate_locals[Skip]:
  rw [state_component_equality, locals_ok_refl]
QED

Resume evaluate_locals[Move]:
  Cases_on `get_var src s.locals` \\ full_simp_tac(srw_ss())[] \\ SRW_TAC [] []
  \\ IMP_RES_TAC locals_ok_get_var \\ full_simp_tac(srw_ss())[]
  \\ full_simp_tac(srw_ss())[get_var_def,lookup_union,set_var_def,locals_ok_def]
  \\ Q.EXISTS_TAC `insert dest x l`
  \\ fs[lookup_insert,state_component_equality]
  \\ METIS_TAC []
QED

Resume evaluate_locals[Assign]:
  Cases_on `op_requires_names op ⇔ names_opt = NONE` \\ fs[]
  \\ Cases_on `get_vars args s.locals` \\ fs[]
  \\ rename1 `get_vars args s.locals = SOME xs`
  \\ drule_all locals_ok_get_vars \\ disch_then assume_tac
  \\ Cases_on `cut_state_opt names_opt s` \\ fs[]
  \\ rename1 `cut_state_opt names_opt s = SOME s1`
  \\ drule_all cut_state_opt_locals_ok \\ strip_tac
  \\ simp[]
  \\ Cases_on `do_app op xs s1` \\ simp[]
  >- (
    rename1 `do_app op xs s1 = Rval p` \\ Cases_on `p`
    \\ simp[do_app_with_locals] \\ rveq \\ fs[]
    \\ imp_res_tac do_app_const
    \\ gvs[set_var_def, state_component_equality]
    \\ metis_tac[locals_ok_insert])
  \\ simp[do_app_with_locals] \\ gvs[flush_state_def]
  \\ metis_tac [locals_ok_refl]
QED

Resume evaluate_locals[Tick]:
  Cases_on `s.clock = 0` \\ full_simp_tac(srw_ss())[] \\ SRW_TAC [] []
  \\ fs[locals_ok_def,dec_clock_def, flush_state_def]
  \\ rw [state_component_equality]
QED

Resume evaluate_locals[MakeSpace]:
  Cases_on `cut_env names s.locals` \\ full_simp_tac(srw_ss())[]
  \\ IMP_RES_TAC locals_ok_cut_env
  \\ full_simp_tac(srw_ss())[add_space_def,state_component_equality,locals_ok_def]
QED

Resume evaluate_locals[Raise]:
  Cases_on `get_var n s.locals` \\ full_simp_tac(srw_ss())[] \\ SRW_TAC [] []
  \\ `jump_exc (s with locals := l) = jump_exc s`
     by full_simp_tac(srw_ss())[jump_exc_def]
  \\ Cases_on `jump_exc s` \\ full_simp_tac(srw_ss())[]
  \\ `get_var n l = SOME x` by
       full_simp_tac(srw_ss())[locals_ok_def,get_var_def] \\ full_simp_tac(srw_ss())[]
  \\ gvs [] \\ metis_tac [locals_ok_refl]
QED

Resume evaluate_locals[Return]:
  Cases_on `get_vars ns s.locals` \\ full_simp_tac(srw_ss())[] \\ SRW_TAC [] []
  \\ `get_vars ns l = SOME x` by metis_tac[locals_ok_get_vars]
  \\ simp[flush_state_def] \\ metis_tac [locals_ok_refl]
QED

Resume evaluate_locals[Seq]:
  Cases_on ‘evaluate (c1,s)’ \\ gvs []
  \\ Cases_on ‘q = SOME (Rerr(Rabort Rtype_error))’ \\ gvs []
  \\ qpat_x_assum ‘∀l'. locals_ok _ _ ⇒ _’ (qspec_then ‘l’ mp_tac)
  \\ simp [] \\ strip_tac \\ simp []
  \\ Cases_on ‘q’ \\ gvs []
  \\ metis_tac []
QED

Resume evaluate_locals[If]:
  Cases_on `get_var n s.locals` \\ full_simp_tac(srw_ss())[]
  \\ IMP_RES_TAC locals_ok_get_var \\ full_simp_tac(srw_ss())[]
  \\ Cases_on `isBool T x` \\ full_simp_tac(srw_ss())[]
  \\ Cases_on `isBool F x` \\ full_simp_tac(srw_ss())[]
QED

Resume evaluate_locals[Force]:
  Cases_on ‘get_var src s.locals’ \\ gvs []
  \\ Cases_on ‘dest_thunk x s.refs’ \\ gvs []
  \\ Cases_on ‘t’ \\ gvs []
  >- (
    imp_res_tac locals_ok_get_var \\ gvs []
    \\ Cases_on ‘ret’ \\ gvs []
    >- gvs [flush_state_def, state_component_equality, locals_ok_def]
    \\ Cases_on ‘x'’ \\ gvs [set_var_def]
    \\ Cases_on ‘cut_env r s.locals’ \\ gvs []
    \\ imp_res_tac locals_ok_cut_env \\ gvs []
    \\ gvs [state_component_equality, locals_ok_def])
  \\ imp_res_tac locals_ok_get_var \\ gvs []
  \\ Cases_on ‘find_code (SOME loc) [x; v] s.code’ \\ gvs []
  \\ Cases_on ‘x'’ \\ gvs []
  \\ Cases_on ‘ret’ \\ gvs []
  >- (
    IF_CASES_TAC \\ gvs []
    >- simp [state_component_equality, locals_ok_def]
    \\ ‘call_env q (dec_clock (s with locals := l)) = call_env q (dec_clock s)’
       by fs[state_component_equality, dec_clock_def, call_env_def]
    \\ gvs []
    \\ qexists_tac ‘s2.locals’ \\ simp [with_same_locals, locals_ok_refl])
  \\ Cases_on ‘x'’ \\ gvs []
  \\ Cases_on ‘cut_env r' s.locals’ \\ gvs []
  \\ imp_res_tac locals_ok_cut_env \\ gvs []
  \\ ‘call_env q (push_env x' F (dec_clock (s with locals := l))) =
      call_env q (push_env x' F (dec_clock s))’
     by fs [state_component_equality, dec_clock_def, call_env_def, push_env_def]
  \\ gvs []
  \\ qexists_tac ‘s2.locals’ \\ simp [with_same_locals, locals_ok_refl]
QED

Resume evaluate_locals[Call]:
  Cases_on `get_vars args s.locals` \\ fs []
  \\ IMP_RES_TAC locals_ok_get_vars \\ fs []
  \\ Cases_on `find_code dest x s.code` \\ fs []
  \\ Cases_on `x'` \\ fs []
  \\ Cases_on `ret` \\ fs []
  >- (
    Cases_on `handler` \\ fs []
    \\ Cases_on `s.clock = 0` \\ fs [] \\ SRW_TAC [] []
    >- fs [flush_state_def, state_component_equality, locals_ok_def]
    \\ `call_env q (dec_clock (s with locals := l)) = call_env q (dec_clock s)`
       by fs[state_component_equality,dec_clock_def,call_env_def]
    \\ gvs []
    \\ qexists_tac ‘s2.locals’ \\ simp [with_same_locals, locals_ok_refl])
  \\ Cases_on `x'` \\ fs []
  \\ IF_CASES_TAC >- fs []
  \\ Cases_on `cut_env r' s.locals` \\ full_simp_tac(srw_ss())[]
  \\ IMP_RES_TAC locals_ok_cut_env \\ full_simp_tac(srw_ss())[]
  \\ `call_env q (push_env x' (IS_SOME handler) (dec_clock (s with locals := l))) =
      call_env q (push_env x' (IS_SOME handler) (dec_clock s))`
     by (Cases_on `handler`
         \\ fs[state_component_equality,dec_clock_def,call_env_def,push_env_def])
  \\ gvs []
  \\ qexists_tac ‘s2.locals’ \\ simp [with_same_locals, locals_ok_refl]
QED

Resume evaluate_locals[Join]:
  Cases_on `cut_env names0 s.locals` \\ gvs []
  \\ drule_all locals_ok_cut_env \\ strip_tac \\ gvs []
  \\ qexists_tac `s2.locals` \\ simp [with_same_locals, locals_ok_refl]
QED

Resume evaluate_locals[Exit]:
  gvs [] \\ simp [state_component_equality]
QED

Finalise evaluate_locals;

Theorem funpow_dec_clock_clock:
   !n s. FUNPOW dataSem$dec_clock n s = (s with clock := s.clock - n)
Proof
  Induct_on `n` >>
  srw_tac[][FUNPOW, state_component_equality, dataSemTheory.dec_clock_def, ADD1] >>
  decide_tac
QED

Theorem evaluate_mk_ticks:
   !p s n.
    evaluate (mk_ticks n p, s)
    =
    if s.clock < n then
      (SOME (Rerr(Rabort Rtimeout_error)),
       s with <| clock := 0; locals := fromList []; stack := [] |>)
    else
      evaluate (p, FUNPOW dec_clock n s)
Proof
  Induct_on `n` >>
  srw_tac[][ mk_ticks_def, FUNPOW] >>
  full_simp_tac(srw_ss())[mk_ticks_def, evaluate_def] >>
  srw_tac[][funpow_dec_clock_clock, dec_clock_def] >>
  simp [call_env_def,flush_state_def] >>
  `s.clock - n = 0` by decide_tac >>
  `s.clock - (n+1) = 0` by decide_tac >>
  srw_tac[][] >>
  full_simp_tac(srw_ss())[ADD1, LESS_OR_EQ] >>
  full_simp_tac (srw_ss()++ARITH_ss) [] >>
  rw[fromList_def]
QED

Theorem FUNPOW_dec_clock_code[simp]:
    ((FUNPOW dec_clock n t).code = t.code) /\
    ((FUNPOW dec_clock n t).stack = t.stack) /\
    ((FUNPOW dec_clock n t).handler = t.handler) /\
    ((FUNPOW dec_clock n t).refs = t.refs) /\
    ((FUNPOW dec_clock n t).ffi = t.ffi) /\
    ((FUNPOW dec_clock n t).global = t.global) /\
    ((FUNPOW dec_clock n t).locals = t.locals) /\
    ((FUNPOW dec_clock n t).compile = t.compile) /\
    ((FUNPOW dec_clock n t).compile_oracle = t.compile_oracle) /\
    ((FUNPOW dec_clock n t).ptr_eq_oracle = t.ptr_eq_oracle) /\
    ((FUNPOW dec_clock n t).clock = t.clock - n)
Proof
  Induct_on `n` \\ full_simp_tac(srw_ss())[FUNPOW_SUC,dec_clock_def] \\ DECIDE_TAC
QED

Theorem jump_exc_NONE:
    (jump_exc (t with locals := x) = NONE <=> jump_exc t = NONE) /\
    (jump_exc (t with clock := c) = NONE <=> jump_exc t = NONE)
Proof
  FULL_SIMP_TAC (srw_ss()) [jump_exc_def] \\ REPEAT STRIP_TAC
  \\ every_case_tac \\ FULL_SIMP_TAC std_ss []
QED

Theorem jump_exc_IMP:
   (jump_exc s = SOME t) ==>
    s.handler < LENGTH s.stack /\
    ?n e xs. (LASTN (s.handler + 1) s.stack = Exc e n::xs) /\
             (t = s with <|handler := n; locals := e; stack := xs|>)
Proof
  SIMP_TAC std_ss [jump_exc_def]
  \\ Cases_on `LASTN (s.handler + 1) s.stack` \\ full_simp_tac(srw_ss())[]
  \\ Cases_on `h` \\ full_simp_tac(srw_ss())[]
QED

Theorem cut_state_eq_some:
  cut_state names s = SOME y ⇔ ∃z. cut_env names s.locals = SOME z ∧ y = s with locals := z
Proof
  srw_tac[][cut_state_def] >> every_case_tac >> full_simp_tac(srw_ss())[EQ_IMP_THM]
QED

Theorem set_var_const[simp]:
   (set_var x y z).ffi = z.ffi ∧
   (set_var x y z).clock = z.clock ∧
   (set_var x y z).ptr_eq_oracle = z.ptr_eq_oracle
Proof
  EVAL_TAC
QED

Theorem set_var_with_const:
  (set_var x y (z with clock := k)) = set_var x y z with clock := k
Proof
  EVAL_TAC
QED

Theorem set_vars_const[simp]:
   (set_vars xs ys z).ffi = z.ffi ∧
   (set_vars xs ys z).clock = z.clock ∧
   (set_vars xs ys z).ptr_eq_oracle = z.ptr_eq_oracle
Proof
  EVAL_TAC
QED

Theorem set_vars_with_const[simp]:
  (set_vars xs ys (z with clock := k)) = set_vars xs ys z with clock := k
Proof
  EVAL_TAC
QED

Theorem call_env_const[simp]:
   (call_env x y).ffi = y.ffi ∧
   (call_env x y).clock = y.clock ∧
   (call_env x y).ptr_eq_oracle = y.ptr_eq_oracle
Proof
  EVAL_TAC
QED

Theorem call_env_with_const:
   (call_env x (y with clock := z)) = call_env x y with clock := z
Proof
  EVAL_TAC
QED

Theorem push_env_const[simp]:
   (push_env x y z).ffi = z.ffi ∧
   (push_env x y z).clock = z.clock ∧
   (push_env x y z).code = z.code ∧
   (push_env x y z).compile_oracle = z.compile_oracle ∧
   (push_env x y z).compile = z.compile ∧
   (push_env x y z).refs = z.refs ∧
   (push_env x y z).global = z.global ∧
   (push_env x y z).ptr_eq_oracle = z.ptr_eq_oracle
Proof
  Cases_on`y`>> EVAL_TAC
QED

Theorem push_env_with_const:
   (push_env x y (z with clock := k)) = (push_env x y z) with clock := k
Proof
  Cases_on`y`>>EVAL_TAC
QED

Theorem pop_env_with_const:
   (pop_env (z with clock := k)) = OPTION_MAP (\z. z with clock := k) (pop_env z)
Proof
  Cases_on `pop_env z` >>
  fs[oneline pop_env_def,AllCaseEqs()] >>
  rveq >> simp[]
QED

Theorem pop_env_const:
   pop_env a = SOME b ⇒
   b.ffi = a.ffi /\
   b.clock = a.clock /\
   b.ptr_eq_oracle = a.ptr_eq_oracle
Proof
   EVAL_TAC >>
   every_case_tac >> EVAL_TAC >>
   srw_tac[][] >> srw_tac[][]
QED

Theorem cut_state_eq_none:
  cut_state names s = NONE ⇔ cut_env names s.locals = NONE
Proof
  srw_tac[][cut_state_def] >> every_case_tac >> full_simp_tac(srw_ss())[EQ_IMP_THM]
QED

Theorem with_same_clock[simp]:
  ^s with clock := s.clock = s
Proof
  srw_tac[][state_component_equality]
QED

Theorem jump_exc_with_const:
   jump_exc (s with clock := k) = OPTION_MAP (\s. s with clock := k) (jump_exc s)
Proof
  Cases_on `jump_exc s` >>
  fs[jump_exc_def,AllCaseEqs()] >>
  rveq >> simp[]
QED

Theorem evaluate_add_clock:
  ∀exps s1 res s2.
    evaluate (exps,s1) = (res, s2) ∧
    res ≠ SOME(Rerr(Rabort Rtimeout_error))
    ⇒
    ∀ck. evaluate (exps,s1 with clock := s1.clock + ck) = (res, s2 with clock := s2.clock + ck)
Proof
  recInduct evaluate_ind \\ rpt strip_tac
  >~ [`Join`]
  >- suspend "Join"
  >~ [`Exit`]
  >- suspend "Exit"
  >- suspend "Skip"
  >- suspend "Move"
  >- suspend "Assign"
  >- suspend "Tick"
  >- suspend "MakeSpace"
  >- suspend "Raise"
  >- suspend "Return"
  >- suspend "Seq"
  >- suspend "If"
  >- suspend "Force"
  \\ suspend "Call"
QED

Resume evaluate_add_clock[Skip]:
  gvs [evaluate_def]
QED

Resume evaluate_add_clock[Move]:
  gvs [evaluate_def, AllCaseEqs(), get_var_def, set_var_def]
QED

Resume evaluate_add_clock[Assign]:
  simp [evaluate_def, cut_state_opt_with_const, do_app_with_clock]
  \\ gvs [evaluate_def, AllCaseEqs()]
  \\ rename1 ‘cut_state_opt names_opt s = SOME s1’
  \\ imp_res_tac do_app_const
  \\ ‘s1.clock = s.clock’ by gvs [cut_state_opt_def, cut_state_def, AllCaseEqs()]
  \\ simp [set_var_def, flush_state_def, do_app_with_clock]
QED

Resume evaluate_add_clock[Tick]:
  gvs [evaluate_def, AllCaseEqs(), flush_state_def, dec_clock_def]
QED

Resume evaluate_add_clock[MakeSpace]:
  gvs [evaluate_def, AllCaseEqs(), add_space_def]
QED

Resume evaluate_add_clock[Raise]:
  gvs [evaluate_def, AllCaseEqs(), jump_exc_with_const]
  \\ gvs [jump_exc_def, AllCaseEqs()]
QED

Resume evaluate_add_clock[Return]:
  gvs [evaluate_def, AllCaseEqs(), flush_state_def]
QED

Resume evaluate_add_clock[Seq]:
  gvs [evaluate_def]
  \\ Cases_on ‘evaluate (c1,s)’ \\ rename1 ‘evaluate (c1,s) = (r1,t1)’ \\ gvs []
  \\ Cases_on ‘r1 = SOME (Rerr (Rabort Rtimeout_error))’ \\ gvs []
  \\ Cases_on ‘r1’ \\ gvs []
QED

Resume evaluate_add_clock[If]:
  gvs [evaluate_def, AllCaseEqs()]
QED

Resume evaluate_add_clock[Force]:
  gvs [evaluate_def, AllCaseEqs(), PULL_EXISTS]
  \\ gvs [flush_state_def, set_var_def, call_env_def, dec_clock_def,
          push_env_def, pop_env_def]
  \\ gvs [AllCaseEqs(), PULL_EXISTS]
QED

Resume evaluate_add_clock[Call]:
  qpat_x_assum ‘evaluate _ = _’ mp_tac
  \\ simp [evaluate_def]
  \\ Cases_on ‘get_vars args s.locals’ \\ simp []
  \\ rename1 ‘get_vars args s.locals = SOME vs’
  \\ Cases_on ‘find_code dest vs s.code’ \\ simp []
  \\ rename1 ‘find_code dest vs s.code = SOME fc’
  \\ PairCases_on ‘fc’ \\ simp []
  \\ Cases_on ‘s.clock = 0’ \\ simp []
  >- (rpt (TOP_CASE_TAC \\ gvs []) \\ rw [] \\ gvs [])
  \\ ‘call_env fc0 (dec_clock (s with clock := ck + s.clock)) =
      call_env fc0 (dec_clock s) with clock := (call_env fc0 (dec_clock s)).clock + ck ∧
      ∀b env. call_env fc0 (push_env env b (dec_clock (s with clock := ck + s.clock))) =
              call_env fc0 (push_env env b (dec_clock s)) with
                clock := (call_env fc0 (push_env env b (dec_clock s))).clock + ck’ by
    (rw [call_env_def, dec_clock_def, state_component_equality]
     \\ Cases_on ‘b’ \\ simp [push_env_def])
  \\ simp []
  \\ namedCases_on ‘ret’ ["", "rp"] \\ gvs []
  >- (
    Cases_on ‘handler’ \\ gvs []
    \\ Cases_on ‘evaluate (fc1,call_env fc0 (dec_clock s))’
    \\ rename1 ‘evaluate (fc1,call_env fc0 (dec_clock s)) = (r2,t2)’
    \\ Cases_on ‘r2’ \\ gvs [] \\ rw [] \\ gvs [AllCaseEqs()])
  \\ PairCases_on ‘rp’ \\ gvs []
  \\ Cases_on ‘ALL_DISTINCT rp0’ \\ gvs []
  \\ Cases_on ‘cut_env rp1 s.locals’ \\ gvs []
  \\ rename1 ‘cut_env rp1 s.locals = SOME env’
  \\ qabbrev_tac ‘s1 = call_env fc0 (push_env env (IS_SOME handler) (dec_clock s))’
  \\ Cases_on ‘evaluate (fc1,s1)’ \\ rename1 ‘evaluate (fc1,s1) = (r2,t2)’
  \\ Cases_on ‘r2 = SOME (Rerr (Rabort Rtimeout_error))’ \\ gvs []
  \\ rw [] \\ gvs [AllCaseEqs(), pop_env_def, set_vars_def, set_var_def]
QED

Resume evaluate_add_clock[Join]:
  gvs [evaluate_def, AllCaseEqs(), PULL_EXISTS]
QED

Resume evaluate_add_clock[Exit]:
  gvs [evaluate_def]
QED

Finalise evaluate_add_clock;

Theorem cut_state_opt_const:
  cut_state_opt x y = SOME z ⇒
   z.ffi = y.ffi ∧
   z.global = y.global ∧
   z.ptr_eq_oracle = y.ptr_eq_oracle
Proof
   EVAL_TAC >>
   every_case_tac >> EVAL_TAC >>
   srw_tac[][] >> srw_tac[][]
QED

Theorem dec_clock_const[simp]:
   (dec_clock s).ffi = s.ffi ∧
   (dec_clock s).code = s.code ∧
   (dec_clock s).compile_oracle = s.compile_oracle ∧
   (dec_clock s).compile = s.compile ∧
   (dec_clock s).refs = s.refs ∧
   (dec_clock s).global = s.global ∧
   (dec_clock s).ptr_eq_oracle = s.ptr_eq_oracle
Proof
  EVAL_TAC
QED

Theorem add_space_const[simp]:
   (add_space s k).ffi = s.ffi ∧
   (add_space s k).ptr_eq_oracle = s.ptr_eq_oracle
Proof
  EVAL_TAC
QED

Theorem evaluate_io_events_mono:
   !exps s1 res s2.
    evaluate (exps,s1) = (res, s2)
    ⇒
    s1.ffi.io_events ≼ s2.ffi.io_events
Proof
  recInduct evaluate_ind \\ rpt strip_tac
  >~ [`Join`]
  >- suspend "Join"
  >~ [`Exit`]
  >- suspend "Exit"
  >- suspend "Skip"
  >- suspend "Move"
  >- suspend "Assign"
  >- suspend "Tick"
  >- suspend "MakeSpace"
  >- suspend "Raise"
  >- suspend "Return"
  >- suspend "Seq"
  >- suspend "If"
  >- suspend "Force"
  \\ suspend "Call"
QED

Resume evaluate_io_events_mono[Skip]:
  gvs [evaluate_def]
QED

Resume evaluate_io_events_mono[Move]:
  gvs [evaluate_def, AllCaseEqs(), set_var_def]
QED

Resume evaluate_io_events_mono[Assign]:
  gvs [evaluate_def, AllCaseEqs(), set_var_def, flush_state_def]
  \\ imp_res_tac cut_state_opt_const \\ imp_res_tac do_app_io_events_mono \\ gvs []
QED

Resume evaluate_io_events_mono[Tick]:
  gvs [evaluate_def, AllCaseEqs(), flush_state_def, dec_clock_def]
QED

Resume evaluate_io_events_mono[MakeSpace]:
  gvs [evaluate_def, AllCaseEqs(), add_space_def]
QED

Resume evaluate_io_events_mono[Raise]:
  gvs [evaluate_def, AllCaseEqs()] \\ gvs [jump_exc_def, AllCaseEqs()]
QED

Resume evaluate_io_events_mono[Return]:
  gvs [evaluate_def, AllCaseEqs(), flush_state_def]
QED

Resume evaluate_io_events_mono[Seq]:
  gvs [evaluate_def]
  \\ Cases_on ‘evaluate (c1,s)’ \\ rename1 ‘evaluate (c1,s) = (r1,t1)’ \\ gvs []
  \\ Cases_on ‘r1’ \\ gvs []
  \\ metis_tac [IS_PREFIX_TRANS]
QED

Resume evaluate_io_events_mono[If]:
  gvs [evaluate_def, AllCaseEqs()]
QED

Resume evaluate_io_events_mono[Force]:
  gvs [evaluate_def, AllCaseEqs(), PULL_EXISTS]
  \\ gvs [flush_state_def, set_var_def, call_env_def, dec_clock_def,
          push_env_def, pop_env_def, AllCaseEqs()]
QED

Resume evaluate_io_events_mono[Call]:
  gvs [evaluate_def, AllCaseEqs(), PULL_EXISTS]
  \\ gvs [flush_state_def, set_var_def, set_vars_def, call_env_def, dec_clock_def,
          push_env_def, pop_env_def, AllCaseEqs()]
  \\ metis_tac [IS_PREFIX_TRANS]
QED

Resume evaluate_io_events_mono[Join]:
  gvs [evaluate_def, AllCaseEqs()] \\ metis_tac [IS_PREFIX_TRANS]
QED

Resume evaluate_io_events_mono[Exit]:
  gvs [evaluate_def]
QED

Finalise evaluate_io_events_mono;

Theorem with_clock_ffi:
   (^s with clock := y).ffi = s.ffi
Proof
  EVAL_TAC
QED

Theorem evaluate_add_clock_io_events_mono:
   ∀exps s extra.
    (SND(evaluate(exps,s))).ffi.io_events ≼
    (SND(evaluate(exps,s with clock := s.clock + extra))).ffi.io_events
Proof
  recInduct evaluate_ind \\ rpt strip_tac
  >~ [`Join`]
  >- suspend "Join"
  >~ [`Exit`]
  >- suspend "Exit"
  >- suspend "Skip"
  >- suspend "Move"
  >- suspend "Assign"
  >- suspend "Tick"
  >- suspend "MakeSpace"
  >- suspend "Raise"
  >- suspend "Return"
  >- suspend "Seq"
  >- suspend "If"
  >- suspend "Force"
  \\ suspend "Call"
QED

Resume evaluate_add_clock_io_events_mono[Skip]:
  simp [evaluate_def]
QED

Resume evaluate_add_clock_io_events_mono[Move]:
  simp [evaluate_def, cut_state_opt_with_const, do_app_with_clock, jump_exc_with_const]
  \\ rpt (TOP_CASE_TAC \\ gvs [set_var_def, flush_state_def, dec_clock_def, add_space_def])
QED

Resume evaluate_add_clock_io_events_mono[Assign]:
  simp [evaluate_def, cut_state_opt_with_const, do_app_with_clock, jump_exc_with_const]
  \\ rpt (TOP_CASE_TAC \\ gvs [set_var_def, flush_state_def, do_app_with_clock])
QED

Resume evaluate_add_clock_io_events_mono[Tick]:
  simp [evaluate_def, cut_state_opt_with_const, do_app_with_clock, jump_exc_with_const]
  \\ rpt (TOP_CASE_TAC \\ gvs [set_var_def, flush_state_def, dec_clock_def, add_space_def])
QED

Resume evaluate_add_clock_io_events_mono[MakeSpace]:
  simp [evaluate_def, cut_state_opt_with_const, do_app_with_clock, jump_exc_with_const]
  \\ rpt (TOP_CASE_TAC \\ gvs [set_var_def, flush_state_def, dec_clock_def, add_space_def])
QED

Resume evaluate_add_clock_io_events_mono[Raise]:
  simp [evaluate_def, cut_state_opt_with_const, do_app_with_clock, jump_exc_with_const]
  \\ rpt (TOP_CASE_TAC \\ gvs [set_var_def, flush_state_def, dec_clock_def, add_space_def])
QED

Resume evaluate_add_clock_io_events_mono[Return]:
  simp [evaluate_def, cut_state_opt_with_const, do_app_with_clock, jump_exc_with_const]
  \\ rpt (TOP_CASE_TAC \\ gvs [set_var_def, flush_state_def, dec_clock_def, add_space_def])
QED

Resume evaluate_add_clock_io_events_mono[Seq]:
  simp [evaluate_def]
  \\ Cases_on ‘evaluate (c1,s)’ \\ rename1 ‘evaluate (c1,s) = (r1,t1)’
  \\ Cases_on ‘r1 = SOME (Rerr (Rabort Rtimeout_error))’
  >- (
    gvs []
    \\ Cases_on ‘evaluate (c1,s with clock := extra + s.clock)’
    \\ rename1 ‘evaluate (c1,s with clock := extra + s.clock) = (r2,t2)’
    \\ first_x_assum (qspec_then ‘extra’ mp_tac) \\ simp []
    \\ Cases_on ‘r2’ \\ simp []
    \\ Cases_on ‘evaluate (c2,t2)’ \\ simp []
    \\ drule evaluate_io_events_mono
    \\ metis_tac [IS_PREFIX_TRANS])
  \\ drule_all evaluate_add_clock \\ disch_then (qspec_then ‘extra’ assume_tac)
  \\ gvs [] \\ Cases_on ‘r1’ \\ gvs []
QED

Resume evaluate_add_clock_io_events_mono[If]:
  simp [evaluate_def] \\ Cases_on ‘get_var n s.locals’ \\ gvs [] \\ rw [] \\ gvs []
QED

Resume evaluate_add_clock_io_events_mono[Force]:
  Cases_on ‘s.clock = 0’
  >- (
    ‘(SND (evaluate (Force ret loc src,s))).ffi = s.ffi’ by
      (simp [evaluate_def] \\ rpt (TOP_CASE_TAC \\ simp [flush_state_def, set_var_def]))
    \\ qspecl_then [‘Force ret loc src’, ‘s with clock := s.clock + extra’] mp_tac
         evaluate_io_events_mono
    \\ Cases_on ‘evaluate (Force ret loc src,s with clock := s.clock + extra)’ \\ simp [])
  \\ qabbrev_tac ‘s' = s with clock := s.clock + extra’
  \\ ‘s'.locals = s.locals ∧ s'.refs = s.refs ∧ s'.code = s.code ∧ s'.ffi = s.ffi ∧
      s'.clock ≠ 0 ∧
      (∀a. call_env a (dec_clock s') =
           call_env a (dec_clock s) with
             clock := (call_env a (dec_clock s)).clock + extra) ∧
      (∀a env b. call_env a (push_env env b (dec_clock s')) =
                 call_env a (push_env env b (dec_clock s)) with
                   clock := (call_env a (push_env env b (dec_clock s))).clock + extra)’ by
    (simp [Abbr ‘s'’, call_env_def, dec_clock_def, state_component_equality]
     \\ rw [] \\ Cases_on ‘b’ \\ simp [push_env_def])
  \\ simp [evaluate_def]
  \\ Cases_on ‘get_var src s.locals’ \\ simp []
  \\ rename1 ‘get_var src s.locals = SOME tv’
  \\ Cases_on ‘dest_thunk tv s.refs’ \\ simp []
  \\ rename1 ‘dest_thunk tv s.refs = IsThunk ev v’
  \\ Cases_on ‘ev’ \\ simp []
  >- (rpt (TOP_CASE_TAC \\ simp [flush_state_def, set_var_def]))
  \\ Cases_on ‘find_code (SOME loc) [tv; v] s.code’ \\ simp []
  \\ rename1 ‘find_code _ _ _ = SOME fc’ \\ PairCases_on ‘fc’ \\ simp []
  \\ namedCases_on ‘ret’ ["", "rp"] \\ gvs []
  >- (
    first_x_assum (qspec_then ‘extra’ mp_tac)
    \\ rpt (TOP_CASE_TAC \\ simp []))
  \\ PairCases_on ‘rp’ \\ gvs []
  \\ Cases_on ‘cut_env rp1 s.locals’ \\ simp []
  \\ rename1 ‘cut_env rp1 s.locals = SOME env’
  \\ Cases_on ‘evaluate (fc1,call_env fc0 (push_env env F (dec_clock s)))’
  \\ rename1 ‘_ = (r1,t1)’
  \\ Cases_on ‘r1 = SOME (Rerr (Rabort Rtimeout_error))’
  >- (
    gvs [] \\ first_x_assum (qspec_then ‘extra’ mp_tac) \\ simp []
    \\ rpt (TOP_CASE_TAC \\ simp [])
    \\ rw [] \\ imp_res_tac pop_env_const \\ gvs [])
  \\ drule_all evaluate_add_clock \\ disch_then (qspec_then ‘extra’ mp_tac)
  \\ simp [] \\ strip_tac \\ simp []
  \\ rpt (TOP_CASE_TAC \\ gvs [pop_env_with_const])
QED

Resume evaluate_add_clock_io_events_mono[Call]:
  Cases_on ‘s.clock = 0’
  >- (
    ‘(SND (evaluate (Call ret dest args handler,s))).ffi = s.ffi’ by
      (simp [evaluate_def] \\ rpt (TOP_CASE_TAC \\ simp [flush_state_def]))
    \\ qspecl_then [‘Call ret dest args handler’, ‘s with clock := s.clock + extra’] mp_tac
         evaluate_io_events_mono
    \\ Cases_on ‘evaluate (Call ret dest args handler,s with clock := s.clock + extra)’
    \\ simp [])
  \\ qabbrev_tac ‘s' = s with clock := s.clock + extra’
  \\ ‘s'.locals = s.locals ∧ s'.code = s.code ∧ s'.ffi = s.ffi ∧ s'.clock ≠ 0 ∧
      (∀a. call_env a (dec_clock s') =
           call_env a (dec_clock s) with
             clock := (call_env a (dec_clock s)).clock + extra) ∧
      (∀a env b. call_env a (push_env env b (dec_clock s')) =
                 call_env a (push_env env b (dec_clock s)) with
                   clock := (call_env a (push_env env b (dec_clock s))).clock + extra)’ by
    (simp [Abbr ‘s'’, call_env_def, dec_clock_def, state_component_equality]
     \\ rw [] \\ Cases_on ‘b’ \\ simp [push_env_def])
  \\ simp [evaluate_def]
  \\ Cases_on ‘get_vars args s.locals’ \\ simp []
  \\ rename1 ‘get_vars args s.locals = SOME vs’
  \\ Cases_on ‘find_code dest vs s.code’ \\ simp []
  \\ rename1 ‘find_code _ _ _ = SOME fc’ \\ PairCases_on ‘fc’ \\ simp []
  \\ namedCases_on ‘ret’ ["", "rp"] \\ gvs []
  >- (
    Cases_on ‘handler’ \\ gvs []
    \\ first_x_assum (qspec_then ‘extra’ mp_tac)
    \\ rpt (TOP_CASE_TAC \\ simp []))
  \\ PairCases_on ‘rp’ \\ gvs []
  \\ Cases_on ‘ALL_DISTINCT rp0’ \\ simp []
  \\ Cases_on ‘cut_env rp1 s.locals’ \\ simp []
  \\ rename1 ‘cut_env rp1 s.locals = SOME env’
  \\ Cases_on ‘evaluate (fc1,call_env fc0 (push_env env (IS_SOME handler) (dec_clock s)))’
  \\ rename1 ‘_ = (r1,t1)’
  \\ Cases_on ‘r1 = SOME (Rerr (Rabort Rtimeout_error))’
  >- (
    gvs [] \\ first_x_assum (qspec_then ‘extra’ mp_tac) \\ simp []
    \\ ‘∀h n x t. t.ffi.io_events ≼ (SND (evaluate (h,set_var n x t))).ffi.io_events’ by
      (rw [] \\ Cases_on ‘evaluate (h,set_var n x t)’
       \\ drule evaluate_io_events_mono \\ simp [])
    \\ rpt (TOP_CASE_TAC \\ simp [])
    \\ rw [] \\ imp_res_tac pop_env_const \\ gvs []
    \\ metis_tac [IS_PREFIX_TRANS])
  \\ drule_all evaluate_add_clock \\ disch_then (qspec_then ‘extra’ mp_tac)
  \\ simp [] \\ strip_tac \\ simp []
  \\ rpt (TOP_CASE_TAC \\ gvs [pop_env_with_const, set_var_with_const])
QED

Resume evaluate_add_clock_io_events_mono[Join]:
  fs [evaluate_def]
  \\ Cases_on `cut_env names0 s.locals` \\ fs []
  \\ rename1 `cut_env names0 s.locals = SOME env0`
  \\ Cases_on `evaluate (c1,s with locals := env0)`
  \\ rename1 `evaluate (c1,_) = (res1,s1)`
  \\ reverse (Cases_on `res1 = SOME (Rerr (Rabort Rtimeout_error))`) \\ fs []
  >- (
    drule evaluate_add_clock \\ simp [] \\ disch_then kall_tac
    \\ Cases_on `∃vs env1. res1 = SOME (Rerr (Rraise (ExitTo 0 vs))) ∧
                           cut_env names1 s1.locals = SOME env1`
    \\ gvs []
    >- (
      rpt (first_x_assum (qspec_then `extra` mp_tac)) \\ simp []
      \\ Cases_on `evaluate (c2,s1 with locals := env1)`
      \\ Cases_on `evaluate (c2,s1 with <|locals := env1; clock := extra + s1.clock|>)`
      \\ fs [] \\ rpt (TOP_CASE_TAC \\ fs []))
    \\ rpt (TOP_CASE_TAC \\ fs []))
  \\ last_x_assum (qspec_then `extra` mp_tac)
  \\ Cases_on `evaluate (c1,s with <|locals := env0; clock := extra + s.clock|>)`
  \\ rename1 `evaluate (c1,s with <|locals := env0; clock := _|>) = (res3,s3)`
  \\ fs [] \\ strip_tac
  \\ irule IS_PREFIX_TRANS \\ first_x_assum $ irule_at Any
  \\ rpt (TOP_CASE_TAC \\ fs [])
  \\ imp_res_tac evaluate_io_events_mono \\ fs []
QED

Resume evaluate_add_clock_io_events_mono[Exit]:
  simp [evaluate_def]
QED

Finalise evaluate_add_clock_io_events_mono;

Theorem semantics_Div_IMP_LPREFIX:
  semantics ffi prog co cc pe aw start = Diverge l ==> LPREFIX (fromList ffi.io_events) l
Proof
  simp[semantics_def]
  \\ IF_CASES_TAC \\ fs[]
  \\ DEEP_INTRO_TAC some_intro \\ fs[]
  \\ rw[]
  \\ qmatch_abbrev_tac`LPREFIX l1 (build_lprefix_lub l2)`
  \\ `l1 ∈ l2 ∧ lprefix_chain l2` suffices_by metis_tac[build_lprefix_lub_thm,lprefix_lub_def]
  \\ conj_tac
  >- (
    unabbrev_all_tac >> simp[]
    \\ qexists_tac`0`>>fs[evaluate_def]
    \\ rpt (TOP_CASE_TAC \\ simp [flush_state_def]))
  \\ simp[Abbr`l2`]
  \\ simp[Once(GSYM o_DEF),IMAGE_COMPOSE]
  \\ match_mp_tac prefix_chain_lprefix_chain
  \\ simp[prefix_chain_def,PULL_EXISTS]
  \\ qx_genl_tac[`k1`,`k2`]
  \\ qspecl_then[`k1`,`k2`]mp_tac LESS_EQ_CASES
  \\ simp[LESS_EQ_EXISTS]
  \\ metis_tac[evaluate_add_clock_io_events_mono,
               initial_state_simp,initial_state_with_simp]
QED

Theorem semantics_Term_IMP_PREFIX:
  semantics ffi prog co cc pe aw start = Terminate tt l ==> ffi.io_events ≼ l
Proof
  simp[semantics_def] \\ IF_CASES_TAC \\ fs[]
  \\ DEEP_INTRO_TAC some_intro \\ fs[] \\ rw[]
  \\ imp_res_tac evaluate_io_events_mono \\ fs[]
QED

Theorem Resource_limit_hit_implements_semantics:
  implements {Terminate Resource_limit_hit ffi.io_events}
       {semantics ffi (fromAList prog) co cc pe aw start}
Proof
  fs [implements_def,extend_with_resource_limit_def]
  \\ Cases_on `semantics ffi (fromAList prog) co cc pe aw start` \\ fs []
  \\ imp_res_tac semantics_Div_IMP_LPREFIX \\ fs []
  \\ imp_res_tac semantics_Term_IMP_PREFIX \\ fs []
QED

Definition get_code_labels_def[simp]:
  (get_code_labels (Call r d a h) =
    (case d of SOME x => {x} | _ => {}) ∪
    (case h of SOME (n,p) => get_code_labels p | _ => {})) ∧
  (get_code_labels (Force _ loc _) = {loc}) ∧
  (get_code_labels (Seq p1 p2) = get_code_labels p1 ∪ get_code_labels p2) ∧
  (get_code_labels (If _ p1 p2) = get_code_labels p1 ∪ get_code_labels p2) ∧
  (get_code_labels (Assign _ op _ _) = closLang$assign_get_code_label op) ∧
  (get_code_labels (Join _ p1 _ p2 _) = get_code_labels p1 ∪ get_code_labels p2) ∧
  (get_code_labels _ = {})
End

Definition good_code_labels_def:
  good_code_labels p elabs ⇔
    (BIGUNION (set (MAP (λ(n,m,pp,md). (get_code_labels pp)) p))) ⊆
    (set (MAP FST p)) ∪ elabs
End

Theorem get_code_labels_mk_ticks:
   ∀n m. get_code_labels (mk_ticks n m) ⊆ get_code_labels m
Proof
   Induct
   \\ rw[dataLangTheory.mk_ticks_def] \\ rw[FUNPOW]
   \\ fs[dataLangTheory.mk_ticks_def]
   \\ first_x_assum (qspec_then`Seq Tick m`mp_tac)
   \\ rw[]
QED

Theorem v_to_list_SOME_NIL_IFF:
   !v. v_to_list v = SOME [] <=> v = Block nil_tag []
Proof
  recInduct v_to_list_ind
  \\ rw [] \\ fs [v_to_list_def]
  \\ every_case_tac \\ fs []
QED

Theorem v_to_list_SOME_CONS_IMP:
   ∀v x xs. v_to_list v = SOME (x::xs)
   ==> ?ys. v = Block cons_tag [x;ys] ∧ v_to_list ys = SOME xs
Proof
  recInduct v_to_list_ind
  \\ fs [v_to_list_def] \\ rw []
  \\ every_case_tac \\ fs []
QED
