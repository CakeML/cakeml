(*
  Correctness proof for closLang interpreter used by the REPL, i.e. Install,
  to avoid spending time compiling simple run-once code in declarations.
*)
Theory clos_interpProof
Ancestors
  closLang closProps clos_interp backendProps closSem
Libs
  preamble

(* ------------------------------------------------------------------------- *
   correctness of interpreter
 * ------------------------------------------------------------------------- *)

Definition state_rel_def:
  state_rel (s:('c,'ffi) closSem$state) (t:('c,'ffi) closSem$state) <=>
    (!n. SND (SND (s.compile_oracle n)) = []) ∧
    s.code = FEMPTY ∧ t.code = FEMPTY ∧
    t.max_app = s.max_app ∧ 1 <= s.max_app ∧
    t.clock = s.clock ∧
    t.ffi = s.ffi ∧
    s.globals = t.globals ∧
    s.refs = t.refs ∧
    s.compile = pure_cc (insert_interp ## I) t.compile ∧
    t.compile_oracle = pure_co (insert_interp ## I) o s.compile_oracle ∧
    oHD (s.globals) = SOME (SOME (Closure NONE [] [] 1 clos_interpreter)) ∧
    t.ptr_eq_oracle = s.ptr_eq_oracle
End

Definition state_rel_1_def:
  state_rel_1 (s:('c,'ffi) closSem$state) (t:('c,'ffi) closSem$state) <=>
    (!n. SND (SND (s.compile_oracle n)) = []) ∧
    s.code = FEMPTY ∧ t.code = FEMPTY ∧
    t.max_app = s.max_app ∧ 1 <= s.max_app ∧
    t.clock = s.clock ∧
    t.ffi = s.ffi ∧
    s.globals = t.globals ∧
    s.refs = t.refs ∧
    s.compile = pure_cc (insert_interp ## I) t.compile ∧
    t.compile_oracle = pure_co (insert_interp ## I) o s.compile_oracle ∧
    t.ptr_eq_oracle = s.ptr_eq_oracle
End

Theorem LIST_REL_eq'[local]:
  ∀xs ys. LIST_REL (λv1 v2. v1 = v2) = (\xs ys. xs = ys)
Proof
  fs[LIST_REL_eq ,SF ETA_ss]
QED

Theorem OPTREL_eq'[local]:
  (OPTREL (λv1 v2. v1 = v2)) =  (\x y. x = y)
Proof
  fs[OPTREL_eq,SF ETA_ss]
QED

Theorem do_app_oHD_globals:
  do_app p vs s1 = Rval (v,s2) ⇒
  oHD s1.globals = SOME (SOME x) ⇒
  oHD s2.globals = SOME (SOME x)
Proof
  strip_tac
  \\ gvs [do_app_def,AllCaseEqs()]
  \\ Cases_on ‘s1.globals’ \\ fs []
  \\ fs [get_global_def] \\ rw []
  \\ rename [‘LUPDATE _ nn’]
  \\ Cases_on ‘nn’ \\ gvs [LUPDATE_def]
QED

Definition interp_assum_def:
  interp_assum (:'c) (:'ffi) c ⇔
    (∀xs s1 env (t1:('c,'ffi) closSem$state) res s2.
      s1.clock ≤ c ∧
      evaluate (xs,env,s1) = (res,s2) ∧
      res ≠ Rerr (Rabort Rtype_error) ⇒
      state_rel s1 t1 ⇒
      ∃ck t2.
        evaluate (xs,env,t1 with clock := ck + t1.clock) = (res,t2) ∧
        state_rel s2 t2) ∧
    (∀args s1 loc f (t1:('c,'ffi) closSem$state) res s2.
      s1.clock ≤ c ∧
      evaluate_app loc f args s1 = (res,s2) ∧
      res ≠ Rerr (Rabort Rtype_error) ⇒
      state_rel s1 t1 ⇒
      ∃ck t2.
        evaluate_app loc f args (t1 with clock := ck + t1.clock) =
        (res,t2) ∧ state_rel s2 t2)
End

Theorem interp_assum_leq:
  interp_assum (:'c) (:'ffi) c ∧ d ≤ c ⇒ interp_assum (:'c) (:'ffi) d
Proof
  fs [interp_assum_def] \\ rw []
  \\ last_x_assum irule \\ fs []
  \\ imp_res_tac LESS_EQ_TRANS
  \\ metis_tac []
QED

Theorem evaluate_Constant[simp,local]:
  evaluate ([Op t (BlockOp (Constant c)) []],env,s) = (Rval [make_const c],s)
Proof
  fs [evaluate_def,do_app_def]
QED

Theorem evaluate_Cons_nil:
  evaluate ([Op t (BlockOp (Cons n)) []],env,s) = (Rval [Block n []],s)
Proof
  fs [evaluate_def,do_app_def]
QED

Theorem evaluate_Global_0:
  state_rel s t ⇒
  evaluate ([Op tr (GlobOp (Global 0)) []],env,t with clock := k) =
    (Rval [Closure NONE [] [] 1 clos_interpreter],t with clock := k)
Proof
  fs [evaluate_def,do_app_def,state_rel_def,get_global_def]
  \\ rw [] \\ gvs [] \\ Cases_on ‘t.globals’ \\ gvs []
QED

Theorem v_to_list_list_to_v:
  ∀a. v_to_list (list_to_v a) = SOME a
Proof
  Induct \\ fs [list_to_v_def,v_to_list_def]
QED

Theorem clos_interp_el_thm:
  ∀n env rest cl_env.
    n < LENGTH env ∧ 1 ≤ t4.max_app ⇒
    ∃c. evaluate
          ([clos_interp_el],
           list_to_v env :: Number (&n) ::
           Recclosure NONE [] cl_env
             [(1,Fn (implode "") NONE NONE 1 clos_interp_el)] 0 :: rest,
           t4 with clock := c + t4.clock) = (Rval [EL n env],t4)
Proof
  Induct
  >-
   (Cases \\ fs [list_to_v_def,clos_interp_el_def]
    \\ rw [evaluate_def,do_app_def]
    \\ qexists_tac ‘0’ \\ fs [])
  \\ Cases \\ fs [] \\ rw [] \\ fs []
  \\ fs [list_to_v_def,clos_interp_el_def]
  \\ Q.REFINE_EXISTS_TAC ‘c+2’ \\ fs []
  \\ ntac 16 $ simp [Once evaluate_def,do_app_def,do_int_app_def,
                     ADD1,dest_closure_def,
                    check_loc_def,dec_clock_def]
  \\ gvs [AllCaseEqs()]
  \\ ‘&(n + 1) − 1 = &n:int’ by intLib.COOPER_TAC
  \\ fs []
QED

Theorem clos_interp_rev_thm:
  ∀a env rest cl_env.
    1 ≤ t4.max_app ⇒
    evaluate
      ([clos_interp_rev],
        list_to_v env :: list_to_v a ::
           Recclosure NONE [] cl_env
             [(1,Fn (implode "") NONE NONE 1 clos_interp_rev)] 0 :: rest,
           t4 with clock := 2 * LENGTH a + t4.clock) =
     (Rval [list_to_v (REVERSE a ++ env)],t4)
Proof
  Induct
  >-
   (fs [list_to_v_def,clos_interp_rev_def]
    \\ rw [evaluate_def,do_app_def])
  \\ fs [list_to_v_def,clos_interp_rev_def]
  \\ ntac 16 $ simp [Once evaluate_def,do_app_def,ADD1,dest_closure_def,
                     check_loc_def,dec_clock_def]
  \\ fs [LEFT_ADD_DISTRIB,GSYM (EVAL “list_to_v (x::xs)”)]
  \\ rewrite_tac [GSYM APPEND_ASSOC,APPEND]
QED

val evaluate_If =
  SIMP_CONV std_ss [evaluate_def] “evaluate ([If t x1 x2 x3],env,s)”;

val evaluate_Var =
  SIMP_CONV std_ss [evaluate_def] “evaluate ([Var t n],env,s)”;

val evaluate_TagLenEq =
  SIMP_CONV (srw_ss()) [evaluate_def,do_app_def]
    “evaluate ([Op None (BlockOp (TagLenEq t l)) [V 0]],Block t1 xs :: env,s)”;

val init0_tac =
  simp [to_constant_def,make_const_def,Boolv_def,
        evaluate_Var,evaluate_If,evaluate_TagLenEq,
        backend_commonTheory.true_tag_def,
        backend_commonTheory.false_tag_def,clos_interpreter_body_def];

val init_tac =
  init0_tac
  \\ qpat_x_assum ‘evaluate ([_],env,s4) = (r,s5)’ mp_tac
  \\ simp [Once evaluate_def,CaseEq"prod"] \\ rw [PULL_EXISTS];

Theorem evaluate_SING_intro[local]:
  x = (Rval [v],s) ∧ vs = [v] ⇒ x = (Rval vs,s)
Proof
  rw []
QED

Theorem block_exits_any_state[local]:
  block_exits (r,s:'s) = (q,s1) ⇒ ∀t:'s. block_exits (r,t) = (q,t)
Proof
  rw [block_exits_cases]
QED

Theorem evaluate_app_no_exit[local]:
  ∀loc f args s k vs s1.
    evaluate_app loc f args s ≠ (Rerr (Rraise (ExitTo k vs)),s1)
Proof
  rpt gen_tac \\ qid_spec_tac ‘s’ \\ qid_spec_tac ‘f’
  \\ completeInduct_on ‘LENGTH args’ \\ rpt strip_tac
  \\ Cases_on ‘args’
  \\ gvs [evaluate_def, AllCaseEqs(), block_exits_cases, PULL_FORALL]
  \\ imp_res_tac dest_closure_length \\ fs []
  \\ metis_tac []
QED

Theorem can_interpret_no_exit[local]:
  (∀e env (s:('c,'ffi) closSem$state) s1 k vs.
     can_interpret e ⇒
     evaluate ([e],env,s) ≠ (Rerr (Rraise (ExitTo k vs)),s1)) ∧
  (∀es env (s:('c,'ffi) closSem$state) s1 k vs.
     can_interpret_list es ⇒
     evaluate (es,env,s) ≠ (Rerr (Rraise (ExitTo k vs)),s1))
Proof
  ho_match_mp_tac to_constant_ind \\ rpt conj_tac
  \\ rpt gen_tac \\ simp [can_interpret_def]
  \\ rpt strip_tac
  \\ gvs [evaluate_def, AllCaseEqs(), evaluate_app_no_exit]
  >- (gvs [LENGTH_EQ_NUM_compute, can_interpret_def])
  >>~- ([‘can_interpret_op’],
        gvs [oneline can_interpret_op_def, AllCaseEqs(), do_app_def])
  \\ qpat_x_assum ‘_ = (Rerr _,_)’ mp_tac
  \\ simp [Once evaluate_CONS, AllCaseEqs()]
QED

Theorem clos_interpreter_correct:
  (∀e env (s4:('c,'ffi) closSem$state) (t4:('c,'ffi) closSem$state) r s5.
     evaluate ([e],env,s4) = (r,s5) ∧
     can_interpret e ∧
     interp_assum (:γ) (:'ffi) s4.clock ∧
     state_rel s4 t4 ∧
     r ≠ Rerr (Rabort Rtype_error) ⇒
     ∃c t5.
       evaluate ([clos_interpreter_body],
                 [make_const (to_constant e); Block 0 []; list_to_v env],
                 t4 with clock := c + t4.clock) = (r,t5) ∧
       state_rel s5 t5 ∧ ∀t. block_exits (r,t:('c,'ffi) closSem$state) = (r,t)) ∧
  (∀es env (s4:('c,'ffi) closSem$state) (t4:('c,'ffi) closSem$state) r s5.
     evaluate (es,env,s4) = (r,s5) ∧
     can_interpret_list es ∧
     interp_assum (:γ) (:'ffi) s4.clock ∧
     state_rel s4 t4 ∧
     r ≠ Rerr (Rabort Rtype_error) ⇒
     ∃c t5 r5.
       evaluate ([clos_interpreter_body],
                 [make_const (to_constant_list es); Block 1 []; list_to_v env],
                 t4 with clock := c + t4.clock) = (r5,t5) ∧
       state_rel s5 t5 ∧ (∀t. block_exits (r,t:('c,'ffi) closSem$state) = (r,t)) ∧
       case r of
       | Rval vs => r5 = Rval [list_to_v vs]
       | _ => r = r5)
Proof
  ho_match_mp_tac to_constant_ind \\ reverse (rw [])
  \\ ‘∀t:('c,'ffi) closSem$state. block_exits (r,t) = (r,t)’
    by (strip_tac \\ irule block_exits_same
        \\ metis_tac [can_interpret_no_exit])
  \\ asm_rewrite_tac []
  \\ fs [can_interpret_def]
  >~ [‘to_constant_list []’] >-
   (fs [to_constant_def,make_const_def]
    \\ rewrite_tac [clos_interpreter_body_def]
    \\ simp [Once evaluate_def]
    \\ simp [Once evaluate_def,EVAL “Boolv T”]
    \\ gvs [evaluate_def,do_app_def]
    \\ qexists_tac ‘0’ \\ fs []
    \\ EVAL_TAC)
  >~ [‘to_constant_list (e::es)’] >-
   (fs [to_constant_def,make_const_def]
    \\ rewrite_tac [clos_interpreter_body_def]
    \\ simp [Once evaluate_def]
    \\ simp [Once evaluate_def,EVAL “Boolv T”]
    \\ simp [Once evaluate_def,do_app_def]
    \\ simp [Once evaluate_def,do_app_def]
    \\ simp [Once evaluate_def,do_app_def]
    \\ simp [Once evaluate_def,do_app_def]
    \\ simp [Once evaluate_def,do_app_def]
    \\ ‘1 ≤ t4.max_app’ by fs [state_rel_def]
    \\ simp [Once evaluate_def]
    \\ ntac 5 $ simp [Once evaluate_def,do_app_def,evaluate_Cons_nil]
    \\ simp [evaluate_Global_0, SF SFY_ss]
    \\ Q.REFINE_EXISTS_TAC ‘c+3’
    \\ simp [Once evaluate_def,dest_closure_def,check_loc_def,
             clos_interpreter_def,dec_clock_def]
    \\ simp [Once evaluate_def]
    \\ simp [Once evaluate_def,dest_closure_def,check_loc_def,
             clos_interpreter_def,dec_clock_def]
    \\ simp [Once evaluate_def,dest_closure_def,check_loc_def,
             clos_interpreter_def,dec_clock_def]
    \\ simp [Once evaluate_def,dest_closure_def,check_loc_def,
             clos_interpreter_def,dec_clock_def]
    \\ qpat_x_assum ‘evaluate (e::es,env,s4) = (r,s5)’ mp_tac
    \\ simp [Once evaluate_CONS,CaseEq"prod"] \\ strip_tac
    \\ rename [‘evaluate ([e],env,s4) = (v4,s2)’]
    \\ simp [PULL_EXISTS,GSYM CONJ_ASSOC]
    \\ last_x_assum drule \\ fs []
    \\ disch_then drule
    \\ impl_tac >- (strip_tac \\ fs [])
    \\ rename [‘evaluate ([e],env,s4) = (r9,s9)’]
    \\ strip_tac
    \\ reverse $ Cases_on ‘r9’ \\ gvs []
    >- (qexists_tac ‘c’ \\ fs [])
    \\ gvs [CaseEq"prod"]
    \\ qpat_x_assum ‘evaluate (es,env,s9) = _’ assume_tac
    \\ rename [‘evaluate (es,env,s9) = (r10,s10)’]
    \\ imp_res_tac evaluate_SING \\ gvs []
    \\ last_x_assum drule
    \\ disch_then $ drule_at $ Pos $ el 2
    \\ impl_tac >-
     (imp_res_tac evaluate_clock \\ gvs []
      \\ imp_res_tac interp_assum_leq \\ fs [] \\ strip_tac \\ gvs [])
    \\ strip_tac
    \\ qpat_x_assum ‘_ = (Rval [_],t5)’ assume_tac
    \\ drule $ SIMP_RULE std_ss [] (CONJUNCT1 evaluate_add_to_clock)
    \\ disch_then $ qspec_then ‘c'+3’ assume_tac \\ gvs []
    \\ qexists_tac ‘c+c'+3’ \\ gvs []
    \\ ‘1 ≤ t5.max_app’ by fs [state_rel_def]
    \\ ntac 13 $ simp [Once evaluate_def,dest_closure_def,check_loc_def,
                       clos_interpreter_def,dec_clock_def,do_app_def,
                       evaluate_Global_0,SF SFY_ss]
    \\ reverse $ Cases_on ‘r10’ \\ gvs []
    \\ first_assum $ irule_at Any
    \\ fs [evaluate_def,do_app_def,EVAL “list_to_v (_::_)”])
  >~ [‘If t e1 e2 e3’] >-
   (init_tac
    \\ rename [‘evaluate ([e1],env,s4) = (r6,s6)’]
    \\ last_x_assum drule \\ simp []
    \\ disch_then drule
    \\ impl_tac >- (strip_tac \\ gvs [])
    \\ strip_tac
    \\ Q.REFINE_EXISTS_TAC ‘ck + 3’
    \\ ‘1 ≤ t4.max_app’ by fs [state_rel_def]
    \\ ntac 13 $ simp [Once evaluate_def,dest_closure_def,check_loc_def,
                       clos_interpreter_def,dec_clock_def,do_app_def,
                       evaluate_Global_0,SF SFY_ss]
    \\ reverse $ Cases_on ‘r6’ \\ gvs []
    >- (qexists_tac ‘c’ \\ fs [])
    \\ imp_res_tac evaluate_SING \\ gvs []
    \\ gvs [CaseEq"bool"]
    \\ qpat_x_assum ‘evaluate _ = _’ mp_tac
    \\ last_x_assum drule
    \\ fs []
    \\ disch_then $ drule_at Any
    \\ (impl_tac >-
         (imp_res_tac evaluate_clock \\ gvs []
          \\ imp_res_tac interp_assum_leq \\ fs [] \\ strip_tac \\ gvs []))
    \\ rpt strip_tac
    \\ drule $ SIMP_RULE std_ss [] (CONJUNCT1 evaluate_add_to_clock)
    \\ disch_then $ qspec_then ‘c'+3’ assume_tac \\ gvs []
    \\ qexists_tac ‘c+c'+3’ \\ gvs [EVAL “Boolv T”,EVAL “Boolv F”]
    \\ ‘1 ≤ t5.max_app’ by fs [state_rel_def]
    \\ ntac 13 $ simp [Once evaluate_def,dest_closure_def,check_loc_def,
                       clos_interpreter_def,dec_clock_def,do_app_def,
                       evaluate_Global_0,SF SFY_ss]
    \\ first_x_assum $ irule_at Any
    \\ every_case_tac \\ fs [])
  >~ [‘Tick t e1’] >-
   (init_tac
    \\ ‘1 ≤ t4.max_app’ by fs [state_rel_def]
    >-
     (qexists_tac ‘1’
      \\ ntac 13 $ simp [Once evaluate_def,dest_closure_def,check_loc_def,
                         clos_interpreter_def,dec_clock_def,do_app_def,
                         evaluate_Global_0,SF SFY_ss]
      \\ fs [state_rel_def])
    \\ Q.REFINE_EXISTS_TAC ‘ck + 2’
    \\ ntac 13 $ simp [Once evaluate_def,dest_closure_def,check_loc_def,
                       clos_interpreter_def,dec_clock_def,do_app_def,
                       evaluate_Global_0,SF SFY_ss]
    \\ last_x_assum drule
    \\ disch_then $ qspec_then ‘dec_clock 1 t4’ mp_tac
    \\ impl_tac
    >-
     (gvs [state_rel_def,dec_clock_def]
      \\ irule interp_assum_leq
      \\ first_assum $ irule_at Any \\ fs [])
    \\ strip_tac \\ fs []
    \\ ‘t4.clock = s4.clock’ by fs [state_rel_def]
    \\ Cases_on ‘s4.clock’ \\ gvs [ADD1,dec_clock_def]
    \\ qexists_tac ‘c’ \\ fs [dec_clock_def]
    \\ first_x_assum $ irule_at Any
    \\ every_case_tac \\ fs [])
  >~ [‘Raise t e1’] >-
   (init_tac
    \\ ‘1 ≤ t4.max_app’ by fs [state_rel_def]
    \\ Q.REFINE_EXISTS_TAC ‘ck + 3’
    \\ ntac 14 $ simp [Once evaluate_def,dest_closure_def,check_loc_def,
                       clos_interpreter_def,dec_clock_def,do_app_def,
                       evaluate_Global_0,SF SFY_ss]
    \\ last_x_assum drule
    \\ disch_then $ qspec_then ‘t4’ mp_tac
    \\ impl_tac
    >- (gvs [] \\ strip_tac \\ fs [])
    \\ strip_tac \\ fs []
    \\ qexists_tac ‘c’ \\ fs []
    \\ reverse $ Cases_on ‘v2’ >- gvs []
    \\ gvs []
    \\ imp_res_tac evaluate_SING \\ gvs [])
  >~ [‘Let t es e’] >-
   (init_tac
    \\ ‘1 ≤ t4.max_app’ by fs [state_rel_def]
    \\ Q.REFINE_EXISTS_TAC ‘ck + 3’
    \\ ntac 14 $ simp [Once evaluate_def,dest_closure_def,check_loc_def,
                       clos_interpreter_def,dec_clock_def,do_app_def,
                       evaluate_Global_0,SF SFY_ss]
    \\ rename [‘evaluate _ = (r8,s8)’]
    \\ last_x_assum drule
    \\ disch_then $ qspec_then ‘t4’ mp_tac
    \\ impl_tac
    >- (gvs [] \\ strip_tac \\ fs [])
    \\ strip_tac \\ fs []
    \\ reverse $ Cases_on ‘r8’ \\ gvs []
    >- (qexists_tac ‘c’ \\ gvs [])
    \\ dxrule $ SIMP_RULE std_ss [] (CONJUNCT1 evaluate_add_to_clock)
    \\ simp []
    \\ last_x_assum drule
    \\ disch_then $ drule_at $ Pos $ el 2
    \\ impl_tac >-
     (imp_res_tac evaluate_clock \\ gvs []
      \\ imp_res_tac interp_assum_leq \\ fs [] \\ strip_tac \\ gvs [])
    \\ strip_tac
    \\ disch_then $ qspec_then ‘c'+3’ assume_tac
    \\ qexists_tac ‘c+c'+3’ \\ fs []
    \\ ‘1 ≤ t5.max_app’ by fs [state_rel_def]
    \\ ntac 16 $ simp [Once evaluate_def,dest_closure_def,check_loc_def,
                       clos_interpreter_def,dec_clock_def,do_app_def,
                       evaluate_Global_0,SF SFY_ss,v_to_list_list_to_v]
    \\ first_assum $ irule_at Any
    \\ every_case_tac \\ fs [])
  >~ [‘Handle t e1 e2’] >-
   (init_tac
    \\ ‘1 ≤ t4.max_app’ by fs [state_rel_def]
    \\ Q.REFINE_EXISTS_TAC ‘ck + 3’
    \\ ntac 14 $ simp [Once evaluate_def,dest_closure_def,check_loc_def,
                       clos_interpreter_def,dec_clock_def,do_app_def,
                       evaluate_Global_0,SF SFY_ss]
    \\ rename [‘evaluate _ = (r8,s8)’]
    \\ last_x_assum drule
    \\ disch_then $ qspec_then ‘t4’ mp_tac
    \\ impl_tac
    >- (gvs [] \\ strip_tac \\ fs [])
    \\ strip_tac \\ fs []
    \\ Cases_on ‘r8’ \\ gvs []
    >- (qexists_tac ‘c’ \\ gvs []
        \\ imp_res_tac evaluate_SING \\ gvs [])
    \\ rename [‘_ = (Rerr e,_)’]
    \\ reverse $ Cases_on ‘e’ \\ fs []
    >- (qexists_tac ‘c’ \\ gvs [])
    \\ rename [‘Rraise e’]
    \\ reverse $ Cases_on ‘e’ \\ fs []
    \\ dxrule $ SIMP_RULE std_ss [] (CONJUNCT1 evaluate_add_to_clock)
    \\ simp []
    \\ last_x_assum drule
    \\ disch_then $ drule_at $ Pos $ el 2
    \\ impl_tac >-
     (imp_res_tac evaluate_clock \\ gvs []
      \\ imp_res_tac interp_assum_leq \\ fs [] \\ strip_tac \\ gvs [])
    \\ strip_tac
    \\ disch_then $ qspec_then ‘c'+3’ assume_tac
    \\ qexists_tac ‘c+c'+3’ \\ fs []
    \\ ‘1 ≤ t5.max_app’ by fs [state_rel_def]
    \\ fs [list_to_v_def,EVAL “cons_tag”]
    \\ ntac 16 $ simp [Once evaluate_def,dest_closure_def,check_loc_def,
                       clos_interpreter_def,dec_clock_def,do_app_def,
                       evaluate_Global_0,SF SFY_ss,v_to_list_list_to_v]
    \\ first_assum $ irule_at Any
    \\ every_case_tac \\ fs [])
  >~ [‘Var t n’] >-
   (init_tac
    \\ simp [Once evaluate_def]
    \\ ‘1 ≤ t4.max_app’ by fs [state_rel_def]
    \\ fs [clos_interp_el_def]
    \\ Q.REFINE_EXISTS_TAC ‘c+2’ \\ fs []
    \\ ntac 9 $ simp [Once evaluate_def,dest_closure_def,check_loc_def,
                      clos_interpreter_def,dec_clock_def,do_app_def,
                      evaluate_Global_0,SF SFY_ss,v_to_list_list_to_v]
    \\ fs [GSYM clos_interp_el_def]
    \\ first_x_assum $ irule_at Any
    \\ gvs [AllCaseEqs()]
    \\ last_x_assum kall_tac
    \\ irule clos_interp_el_thm \\ fs [])
  >~ [‘App t _ e1 e2’] >-
   (init_tac
    \\ gvs [LENGTH_EQ_NUM_compute,can_interpret_def]
    \\ ‘1 ≤ t4.max_app’ by fs [state_rel_def]
    \\ Q.REFINE_EXISTS_TAC ‘ck + 3’
    \\ ntac 14 $ simp [Once evaluate_def,dest_closure_def,check_loc_def,
                       clos_interpreter_def,dec_clock_def,do_app_def,
                       evaluate_Global_0,SF SFY_ss]
    \\ rename [‘evaluate _ = (r8,s8)’]
    \\ last_x_assum drule
    \\ disch_then $ qspec_then ‘t4’ mp_tac
    \\ impl_tac
    >- (gvs [] \\ strip_tac \\ fs [])
    \\ strip_tac \\ fs []
    \\ reverse $ Cases_on ‘r8’ \\ gvs []
    >- (qexists_tac ‘c’ \\ gvs [])
    \\ imp_res_tac evaluate_SING \\ gvs[]
    \\ dxrule $ SIMP_RULE std_ss [] (CONJUNCT1 evaluate_add_to_clock)
    \\ gvs [CaseEq"prod"]
    \\ rename [‘evaluate _ = (r9,s9)’]
    \\ last_x_assum drule
    \\ disch_then $ qspec_then ‘t5’ mp_tac
    \\ impl_tac >-
     (imp_res_tac evaluate_clock \\ gvs []
      \\ imp_res_tac interp_assum_leq \\ fs [] \\ strip_tac \\ gvs [])
    \\ strip_tac
    \\ reverse $ Cases_on ‘r9’ \\ gvs []
    >-
     (disch_then $ qspec_then ‘c'+3’ assume_tac
      \\ fs [PULL_EXISTS]
      \\ qexists_tac ‘c+c'+3’ \\ gvs []
      \\ ‘1 ≤ t5.max_app’ by fs [state_rel_def]
      \\ rpt $ simp [Once evaluate_def,dest_closure_def,check_loc_def,
                     clos_interpreter_def,dec_clock_def,do_app_def,
                     evaluate_Global_0,SF SFY_ss])
    \\ imp_res_tac evaluate_SING \\ gvs[]
    \\ rename [‘state_rel s10 t10’]
    \\ ‘interp_assum (:γ) (:'ffi) s10.clock’ by
      (imp_res_tac evaluate_clock \\ gvs []
       \\ imp_res_tac interp_assum_leq \\ fs [] \\ strip_tac \\ gvs [])
    \\ pop_assum mp_tac
    \\ simp [interp_assum_def] \\ strip_tac
    \\ pop_assum $ drule_at $ Pos $ el 2
    \\ fs [] \\ disch_then drule \\ strip_tac \\ fs []
    \\ dxrule $ SIMP_RULE std_ss [] (CONJUNCT1 evaluate_add_to_clock)
    \\ fs [PULL_EXISTS]
    \\ qpat_x_assum ‘∀x. _’ kall_tac
    \\ disch_then $ qspec_then ‘ck’ assume_tac
    \\ disch_then $ qspec_then ‘ck+c'+3’ assume_tac
    \\ qexists_tac ‘ck+c+c'+3’ \\ fs []
    \\ ‘1 ≤ t5.max_app’ by fs [state_rel_def]
    \\ first_assum $ irule_at $ Pos last
    \\ ntac 40 $ simp [Once evaluate_def,dest_closure_def,check_loc_def,
                       clos_interpreter_def,dec_clock_def,do_app_def,
                       evaluate_Global_0,SF SFY_ss])
  \\ rename [‘Op t p es’]
  \\ Cases_on ‘∃n. p = GlobOp (Global n)’
  \\ gvs [can_interpret_def,can_interpret_op_def,
          to_constant_def,to_constant_op_def,make_const_def]
  >-
   (init_tac \\ gvs [evaluate_def,do_app_def]
    \\ rename [‘state_rel s t’]
    \\ ‘s.globals = t.globals’ by fs [state_rel_def]
    \\ qexists_tac ‘0’ \\ gvs [AllCaseEqs()])
  \\ Cases_on ‘∃c. p = BlockOp (Constant c)’
  \\ gvs [can_interpret_def,can_interpret_op_def,
          to_constant_def,to_constant_op_def,make_const_def]
  >- (init0_tac \\ qexists_tac ‘0’ \\ gvs [evaluate_def,do_app_def])
  \\ Cases_on ‘∃i. p = IntOp (Const i)’
  \\ gvs [can_interpret_def,can_interpret_op_def,
          to_constant_def,to_constant_op_def,make_const_def]
  >- (init0_tac \\ qexists_tac ‘0’ \\ gvs [evaluate_def,do_app_def,do_int_app_def])
  \\ reverse $ Cases_on ‘∃tag. p = BlockOp (Cons tag)’
  >- (Cases_on ‘p’ \\ fs [can_interpret_op_def]
    >| map Cases_on [‘i’, ‘b’, ‘g’] \\ fs [can_interpret_op_def])
  \\ Cases_on ‘es = []’
  \\ gvs [can_interpret_def,can_interpret_op_def,
          to_constant_def,to_constant_op_def,make_const_def]
  >- (init0_tac \\ qexists_tac ‘0’ \\ gvs [evaluate_def,do_app_def])
  \\ init0_tac
  \\ ‘1 ≤ t4.max_app’ by fs [state_rel_def]
  \\ gvs [LENGTH_EQ_NUM_compute,can_interpret_def]
  \\ Q.REFINE_EXISTS_TAC ‘ck + 3’
  \\ ntac 14 $ simp [Once evaluate_def,dest_closure_def,check_loc_def,
                     clos_interpreter_def,dec_clock_def,do_app_def,
                     evaluate_Global_0,SF SFY_ss]
  \\ qpat_x_assum ‘_ = (_,_)’ mp_tac
  \\ simp [Once evaluate_def,do_app_def,CaseEq"prod"] \\ strip_tac
  \\ rename [‘evaluate _ = (r8,s8)’]
  \\ last_x_assum drule
  \\ disch_then $ qspec_then ‘t4’ mp_tac
  \\ impl_tac >- (gvs [] \\ strip_tac \\ fs [])
  \\ strip_tac \\ fs []
  \\ reverse $ Cases_on ‘r8’ \\ gvs []
  >- (qexists_tac ‘c’ \\ gvs [])
  \\ gvs [PULL_EXISTS,do_app_def,AllCaseEqs()]
  \\ irule_at Any evaluate_SING_intro
  \\ fs [] \\ qexists_tac ‘list_to_v a’
  \\ ‘1 ≤ t5.max_app’ by fs [state_rel_def]
  \\ first_x_assum $ irule_at $ Pos last
  \\ simp [Once SWAP_EXISTS_THM]
  \\ drule $ SIMP_RULE std_ss [] (CONJUNCT1 evaluate_add_to_clock)
  \\ disch_then $ qspec_then ‘2*LENGTH a+2’ assume_tac \\ gvs []
  \\ qexists_tac ‘c+2*LENGTH a+2’ \\ gvs []
  \\ ntac 11 $ simp [Once evaluate_def,dest_closure_def,check_loc_def,
                     clos_interpreter_def,dec_clock_def,do_app_def,
                     evaluate_Global_0,SF SFY_ss,AllCaseEqs(),PULL_EXISTS]
  \\ irule_at Any evaluate_SING_intro \\ fs []
  \\ rewrite_tac [GSYM (EVAL “list_to_v []”)]
  \\ simp [clos_interp_rev_thm]
  \\ fs [evaluate_def,do_app_def,v_to_list_list_to_v]
  \\ fs [AllCaseEqs()]
QED

Theorem opt_interp_thm:
  opt_interp e = SOME x ∧
  interp_assum (:γ) (:'ffi) s4.clock ∧
  evaluate ([e],[],s4:('c,'ffi) closSem$state) = (r,s5) ∧
  state_rel s4 t4 ∧ r ≠ Rerr (Rabort Rtype_error) ⇒
  ∃ck t5.
    evaluate ([x],[],t4 with clock := ck + t4.clock) = (r,t5) ∧
    state_rel s5 (t5:('c,'ffi) closSem$state)
Proof
  fs [opt_interp_def,GSYM CONJ_ASSOC] \\ rw []
  \\ simp [Once evaluate_def]
  \\ simp [Once evaluate_def,evaluate_Cons_nil]
  \\ simp [Once evaluate_def,evaluate_Cons_nil]
  \\ simp [evaluate_Global_0, SF SFY_ss]
  \\ ‘1 ≤ t4.max_app’ by fs [state_rel_def]
  \\ Q.REFINE_EXISTS_TAC ‘c+3’
  \\ simp [evaluate_def,dest_closure_def,check_loc_def,
           clos_interpreter_def,dec_clock_def]
  \\ drule (CONJUNCT1 clos_interpreter_correct) \\ fs []
  \\ disch_then $ drule_then strip_assume_tac
  \\ gvs [EVAL “list_to_v []”]
  \\ qexists_tac ‘c’ \\ fs []
  \\ first_assum $ irule_at Any
  \\ Cases_on ‘r’ \\ fs []
  \\ Cases_on ‘a’ \\ fs []
  \\ Cases_on ‘t’ \\ fs []
QED

Theorem opt_interp1_thm':
  ∀l s4 t4 s5 r.
    interp_assum (:γ) (:'ffi) s4.clock ∧
    evaluate ([l],[],s4) = (r,s5) ∧
    state_rel s4 t4 ∧
    r ≠ Rerr (Rabort Rtype_error) ⇒
    ∃ck (t5:('c,'ffi) closSem$state).
      evaluate ([opt_interp1 l],[],t4 with clock := t4.clock + ck) = (r,t5) ∧
      state_rel s5 t5
Proof
  rw [opt_interp1_def]
  \\ Cases_on ‘opt_interp l’ \\ fs []
  >-
   (gvs [interp_assum_def]
    \\ last_x_assum irule \\ fs []
    \\ rpt (first_assum $ irule_at Any \\ fs []))
  \\ irule opt_interp_thm \\ fs []
  \\ rpt (first_assum $ irule_at Any \\ fs [])
QED

Theorem opt_interp1_thm:
  ∀l s4 t4 s5 r.
    interp_assum (:γ) (:'ffi) s4.clock ∧
    evaluate (l,[],s4) = (r,s5) ∧
    state_rel s4 t4 ∧
    r ≠ Rerr (Rabort Rtype_error) ⇒
    ∃ck (t5:('c,'ffi) closSem$state).
      evaluate (MAP opt_interp1 l,[],t4 with clock := t4.clock + ck) = (r,t5) ∧
      state_rel s5 t5
Proof
  Induct \\ fs [evaluate_def]
  >- (rw [] \\ qexists_tac ‘0’ \\ fs [])
  \\ once_rewrite_tac [evaluate_CONS]
  \\ gvs [CaseEq"prod",PULL_EXISTS]
  \\ rw []
  \\ rename [‘evaluate ([h],[],s4) = (r2,s2)’]
  \\ Cases_on ‘r2 = Rerr (Rabort Rtype_error)’ \\ fs []
  \\ drule_all opt_interp1_thm'
  \\ strip_tac
  \\ reverse $ gvs [CaseEq"result"]
  >- (qexists_tac ‘ck’ \\ fs [])
  \\ imp_res_tac evaluate_clock \\ gvs []
  \\ ‘interp_assum (:γ) (:'ffi) s2.clock’ by
    (imp_res_tac interp_assum_leq \\ fs [] \\ strip_tac \\ gvs [])
  \\ gvs [CaseEq"prod"]
  \\ last_x_assum $ drule_at $ Pos $ el 2
  \\ disch_then $ drule_at $ Pos $ el 2
  \\ impl_tac
  >- (fs [] \\ strip_tac \\ fs [])
  \\ strip_tac
  \\ imp_res_tac evaluate_SING \\ gvs []
  \\ qpat_x_assum ‘_ = (Rval [r1],t5)’ assume_tac
  \\ drule $ SIMP_RULE std_ss [] (CONJUNCT1 evaluate_add_to_clock)
  \\ disch_then $ qspec_then ‘ck'’ assume_tac \\ gvs []
  \\ qexists_tac ‘ck+ck'’ \\ gvs []
  \\ gvs [AllCaseEqs()]
QED

Theorem evaluate_insert_interp1:
  interp_assum (:'c) (:'ffi) s4.clock ∧
  evaluate ([e],[],s4) = (r,s5) ∧ state_rel s4 t4 ∧ r ≠ Rerr (Rabort Rtype_error) ⇒
  ∃ck (t5:('c,'ffi) closSem$state).
    evaluate ([insert_interp1 e],[],t4 with clock := t4.clock + ck) = (r,t5) ∧
    state_rel s5 t5
Proof
  Cases_on ‘insert_interp1 e = e’ \\ fs []
  >-
   (rw [] \\ gvs [interp_assum_def]
    \\ last_x_assum irule \\ fs []
    \\ first_assum $ irule_at Any \\ fs []
    \\ first_assum $ irule_at Any \\ fs [])
  \\ gvs [insert_interp1_def,AllCaseEqs()]
  \\ reverse $ Cases_on ‘opt_interp e’ \\ gvs []
  >-
   (rw [] \\ irule opt_interp_thm \\ fs []
    \\ rpt (first_assum $ irule_at Any \\ fs []))
  \\ Cases_on ‘e’ \\ gvs []
  \\ last_x_assum kall_tac
  \\ gvs [evaluate_def,CaseEq"prod"] \\ rw [PULL_EXISTS]
  \\ rename [‘evaluate (l,[],s4) = (r,s1)’]
  \\ ‘r ≠ Rerr (Rabort Rtype_error)’ by (strip_tac \\ fs [])
  \\ drule_all opt_interp1_thm
  \\ strip_tac
  \\ reverse $ gvs [AllCaseEqs()]
  >- (qexists_tac ‘ck’ \\ fs [])
  \\ imp_res_tac evaluate_clock \\ gvs []
  \\ ‘interp_assum (:γ) (:'ffi) s1.clock’ by
    (imp_res_tac interp_assum_leq \\ fs [] \\ strip_tac \\ gvs [])
  \\ pop_assum mp_tac
  \\ simp [interp_assum_def]
  \\ qpat_x_assum ‘evaluate ([_],vs,s1) = _’ assume_tac
  \\ rewrite_tac [GSYM AND_IMP_INTRO]
  \\ disch_then $ drule_at $ Pos $ el 2
  \\ disch_then $ drule_at $ Pos $ last
  \\ impl_tac
  >- (fs [] \\ strip_tac \\ gvs [])
  \\ strip_tac
  \\ disch_then kall_tac
  \\ qpat_x_assum ‘_ = (Rval vs,t5)’ assume_tac
  \\ drule $ SIMP_RULE std_ss [] (CONJUNCT1 evaluate_add_to_clock)
  \\ disch_then $ qspec_then ‘ck'’ assume_tac \\ gvs []
  \\ qexists_tac ‘ck+ck'’ \\ gvs []
QED

Theorem evaluate_insert_interp:
  ∀exps s4 s5 r t4.
    interp_assum (:'c) (:'ffi) s4.clock ∧
    evaluate (exps,[],s4) = (r,s5) ∧ state_rel s4 t4 ∧ r ≠ Rerr (Rabort Rtype_error) ⇒
    ∃ck (t5:('c,'ffi) closSem$state).
      evaluate (insert_interp exps,[],t4 with clock := t4.clock + ck) = (r,t5) ∧
      state_rel s5 t5
Proof
  Induct
  >-
   (fs [insert_interp_def,evaluate_def]
    \\ rw [] \\ qexists_tac ‘0’ \\ fs [])
  \\ fs [insert_interp_def,evaluate_def]
  \\ once_rewrite_tac [evaluate_CONS]
  \\ gvs [CaseEq"prod"] \\ rw [PULL_EXISTS]
  \\ drule_at (Pos $ el 2) evaluate_insert_interp1
  \\ simp []
  \\ disch_then drule
  \\ impl_tac
  >- (strip_tac \\ fs [])
  \\ strip_tac
  \\ reverse $ gvs [CaseEq "result"]
  >- (first_x_assum $ irule_at $ Pos hd \\ fs [])
  \\ imp_res_tac evaluate_SING \\ gvs [CaseEq"prod"]
  \\ first_x_assum $ drule_at $ Pos $ el 2
  \\ disch_then $ drule_at $ Pos $ el 2
  \\ imp_res_tac evaluate_clock \\ gvs []
  \\ impl_tac
  >- (imp_res_tac interp_assum_leq \\ fs [] \\ strip_tac \\ gvs [])
  \\ strip_tac
  \\ qpat_x_assum ‘_ = (Rval [r1],t5)’ assume_tac
  \\ drule $ SIMP_RULE std_ss [] (CONJUNCT1 evaluate_add_to_clock)
  \\ disch_then $ qspec_then ‘ck'’ assume_tac \\ gvs []
  \\ qexists_tac ‘ck+ck'’ \\ gvs []
  \\ gvs [AllCaseEqs()]
QED

Theorem state_rel_refs_clocks_eqs[local]:
  state_rel s1 s2 ⇒ s1.refs = s2.refs ∧ s1.clock = s2.clock
Proof
  rw [state_rel_def, state_component_equality]
QED

Theorem state_rel_update_thunk[local]:
  state_rel s1 s2 ⇒
    update_thunk [RefPtr v ptr] s1.refs vs = SOME refs1 ⇒
      ∃refs2. update_thunk [RefPtr v ptr] s2.refs vs = SOME refs2 ∧
              state_rel (s1 with refs := refs1) (s2 with refs := refs2)
Proof
  rw []
  \\ gvs [oneline update_thunk_def, AllCaseEqs()] \\ rw []
  \\ gvs [oneline dest_thunk_def, AllCaseEqs()]
  \\ (
    gvs [oneline store_thunk_def, AllCaseEqs()]
    \\ imp_res_tac state_rel_refs_clocks_eqs \\ gvs []
    \\ gvs [state_rel_def])
QED

Theorem evaluate_interp_lemma:
  (∀xs (s1:('c,'ffi) closSem$state) env t1 res s2.
     (evaluate (xs,env,s1) = (res,s2)) ∧ res <> Rerr (Rabort Rtype_error) ⇒
     state_rel s1 t1 ⇒
     ?ck t2.
       (evaluate (xs,env,(t1 with clock := t1.clock + ck)) = (res,t2)) ∧
       state_rel s2 t2) ∧
  (∀args (s1:('c,'ffi) closSem$state) loc f t1 res s2.
     evaluate_app loc f args s1 = (res,s2) ∧ res <> Rerr (Rabort Rtype_error) ⇒
     state_rel s1 t1 ⇒
     ?ck t2.
       (evaluate_app loc f args (t1 with clock := t1.clock + ck) = (res,t2)) ∧
       state_rel s2 t2)
Proof
  ho_match_mp_tac evaluate_better_ind \\ gvs [PULL_FORALL, GSYM CONJ_ASSOC] \\ rw []
  >~ [‘evaluate_app _ _ args s1’] >-
   (rename [‘state_rel s1 t1’]
    \\ Cases_on ‘args’ \\ gvs [] \\ rw []
    >- (qexists_tac ‘0’ \\ fs [state_rel_def])
    \\ fs [evaluate_def]
    \\ ‘s1.max_app = t1.max_app ∧
        s1.clock = t1.clock’ by fs [state_rel_def]
    \\ CASE_TAC >- gvs []
    \\ CASE_TAC
    >- (qexists_tac ‘0’ \\ gvs [state_rel_def,dec_clock_def,AllCaseEqs(),PULL_EXISTS])
    \\ gvs [CaseEq"bool"]
    >- (qexists_tac ‘0’ \\ gvs [state_rel_def,dec_clock_def,AllCaseEqs(),PULL_EXISTS])
    \\ gvs [CaseEq"prod"]
    \\ drule_then strip_assume_tac block_exits_imp
    \\ drule_then assume_tac block_exits_any_state
    \\ last_x_assum $ drule_at $ Pos $ el 3
    \\ disch_then $ qspec_then ‘(dec_clock (SUC (LENGTH t) − LENGTH l0) t1)’ mp_tac
    \\ ‘(dec_clock (SUC (LENGTH t) − LENGTH l0) s1).clock < t1.clock’ by
      (fs [dec_clock_def] \\ imp_res_tac dest_closure_length \\ fs [])
    \\ impl_tac
    >- (gvs [] \\ gvs [dec_clock_def,state_rel_def,NOT_LESS] \\ strip_tac \\ gvs [])
    \\ strip_tac \\ fs [PULL_EXISTS]
    \\ reverse (gvs [AllCaseEqs()])
    >- (qexists_tac ‘ck’ \\ gvs [dec_clock_def,PULL_EXISTS] \\ gvs [AllCaseEqs()])
    >- (qexists_tac ‘ck’ \\ gvs [dec_clock_def,PULL_EXISTS] \\ gvs [AllCaseEqs()])
    \\ gvs [PULL_EXISTS]
    \\ first_assum $ drule_at $ Pos $ el 3
    \\ disch_then $ drule_at $ Pos last
    \\ imp_res_tac dest_closure_length \\ fs []
    \\ imp_res_tac evaluate_clock \\ fs []
    \\ strip_tac \\ fs []
    \\ qpat_x_assum ‘evaluate ([_],_) = _’ assume_tac
    \\ drule evaluate_add_clock \\ fs []
    \\ disch_then $ qspec_then ‘ck'’ assume_tac
    \\ qexists_tac ‘ck+ck'’ \\ gvs [dec_clock_def])
  \\ Cases_on ‘xs’ \\ fs []
  >- (qexists_tac ‘0’ \\ gvs [evaluate_def,state_rel_def])
  \\ rename [‘evaluate (x::xs,_)’]
  \\ reverse (Cases_on ‘xs’) \\ fs []
  >-
   (gvs [evaluate_def,CaseEq"prod",PULL_EXISTS]
    \\ first_assum $ drule_at $ Pos $ el 3
    \\ disch_then $ drule_at $ Pos last
    \\ impl_tac >- (fs [] \\ strip_tac \\ gvs [])
    \\ strip_tac \\ fs []
    \\ reverse (gvs [CaseEq"result"])
    >- (qexists_tac ‘ck’ \\ fs [])
    \\ gvs [CaseEq"prod"]
    \\ qpat_x_assum ‘evaluate (h::t,_) = _’ assume_tac
    \\ first_assum $ drule_at $ Pos $ el 3
    \\ disch_then $ drule_at $ Pos last
    \\ impl_tac >- (fs []
                    \\  imp_res_tac evaluate_clock \\ fs []
                    \\ strip_tac \\ gvs [])
    \\ strip_tac
    \\ qpat_x_assum ‘evaluate ([_],_) = _’ assume_tac
    \\ drule evaluate_add_clock \\ fs []
    \\ disch_then $ qspec_then ‘ck'’ assume_tac
    \\ qexists_tac ‘ck+ck'’ \\ fs []
    \\ gvs [AllCaseEqs()])
  \\ Cases_on ‘x’ \\ gvs []
  >~ [‘App t opt x xs’] >-
   (gvs [evaluate_def,CaseEq"prod",PULL_EXISTS]
    \\ gvs [evaluate_def,CaseEq"bool",PULL_EXISTS]
    \\ gvs [evaluate_def,CaseEq"prod",PULL_EXISTS]
    \\ first_assum $ drule_at $ Pos $ el 3
    \\ disch_then $ drule_at $ Pos last
    \\ impl_tac >- (fs [] \\ strip_tac \\ gvs [])
    \\ strip_tac \\ fs []
    \\ reverse (gvs [CaseEq"result"])
    >- (qexists_tac ‘ck’ \\ fs [])
    \\ gvs [evaluate_def,CaseEq"prod",PULL_EXISTS]
    \\ qpat_x_assum ‘evaluate ([x],_) = _’ assume_tac
    \\ first_assum $ drule_at $ Pos $ el 3
    \\ disch_then $ drule_at $ Pos last
    \\ imp_res_tac evaluate_clock \\ fs []
    \\ impl_tac >- (fs [] \\ strip_tac \\ gvs [])
    \\ strip_tac \\ fs []
    \\ qpat_x_assum ‘evaluate (xs,_) = _’ assume_tac
    \\ drule evaluate_add_clock \\ fs []
    \\ disch_then $ qspec_then ‘ck'’ assume_tac
    \\ reverse (gvs [CaseEq"result"])
    >- (qexists_tac ‘ck+ck'’ \\ fs [])
    \\ last_x_assum kall_tac
    \\ first_assum $ drule_at $ Pos $ el 3
    \\ disch_then $ drule_at $ Pos last
    \\ impl_tac >-
     (fs []
      \\ rw [] \\ imp_res_tac evaluate_IMP_LENGTH \\ fs []
      \\ qsuff_tac ‘LENGTH xs ≤ exp3_alt_size xs’ >- fs []
      \\ qid_spec_tac ‘xs’ \\ Induct \\ fs [])
    \\ strip_tac
    \\ qpat_x_assum ‘evaluate (xs,_) = _’ assume_tac
    \\ drule evaluate_add_clock \\ fs []
    \\ disch_then $ qspec_then ‘ck''’ assume_tac
    \\ qpat_x_assum ‘evaluate ([_],_) = _’ assume_tac
    \\ drule evaluate_add_clock \\ fs []
    \\ disch_then $ qspec_then ‘ck''’ assume_tac
    \\ qexists_tac ‘ck+ck'+ck''’ \\ fs [])
  >~ [‘Var’] >-
   (qexists_tac ‘0’ \\ gvs [evaluate_def,AllCaseEqs(),state_rel_def])
  >~ [‘Fn’] >-
   (qexists_tac ‘0’ \\ gvs [evaluate_def,AllCaseEqs(),state_rel_def])
  >~ [‘Tick’] >-
   (gvs [evaluate_def,AllCaseEqs()]
    >- (qexists_tac ‘0’ \\ fs [state_rel_def])
    \\ first_assum $ drule_at $ Pos $ el 3
    \\ disch_then $ qspec_then ‘dec_clock 1 t1’ mp_tac
    \\ impl_tac >- (fs [dec_clock_def] \\ gvs [state_rel_def])
    \\ strip_tac
    \\ qexists_tac ‘ck’
    \\ ‘s1.clock = t1.clock’ by fs [state_rel_def]
    \\ fs [dec_clock_def]
    \\ first_assum $ irule_at Any
    \\ ‘(ck + (t1.clock − 1)) = (ck + t1.clock) − 1’ by fs []
    \\ fs [])
  >~ [‘Raise’] >-
   (gvs [evaluate_def,CaseEq"prod",PULL_EXISTS]
    \\ first_assum $ drule_at $ Pos $ el 3
    \\ disch_then $ drule_at $ Pos last
    \\ impl_tac >- (fs [dec_clock_def] \\ strip_tac \\ gvs [])
    \\ strip_tac \\ qexists_tac ‘ck’ \\ fs []
    \\ gvs [AllCaseEqs()])
  >~ [‘If’] >-
   (gvs [evaluate_def,CaseEq"prod",PULL_EXISTS]
    \\ first_assum $ drule_at $ Pos $ el 3
    \\ disch_then $ drule_at $ Pos last
    \\ impl_tac >- (fs [dec_clock_def] \\ strip_tac \\ gvs [])
    \\ strip_tac
    \\ reverse $ gvs [CaseEq"result"]
    >- (qexists_tac ‘ck’ \\ fs [])
    \\ imp_res_tac evaluate_SING \\ gvs []
    \\ reverse $ gvs [CaseEq"bool"]
    \\ ntac 2 $ pop_assum mp_tac
    \\ first_assum $ drule_at $ Pos $ el 3
    \\ rw []
    \\ first_assum $ drule_at $ Pos last
    \\ imp_res_tac evaluate_clock
    \\ (impl_tac >- fs [])
    \\ strip_tac \\ fs []
    \\ ntac 2 $ pop_assum mp_tac
    \\ drule evaluate_add_clock \\ fs []
    \\ disch_then $ qspec_then ‘ck'’ assume_tac \\ rw []
    \\ qexists_tac ‘ck+ck'’ \\ gvs [dec_clock_def])
  >~ [‘Let’] >-
   (gvs [evaluate_def,CaseEq"prod",PULL_EXISTS]
    \\ first_assum $ drule_at $ Pos $ el 3
    \\ disch_then $ drule_at $ Pos last
    \\ impl_tac >- (fs [dec_clock_def] \\ strip_tac \\ gvs [])
    \\ strip_tac
    \\ reverse $ gvs [CaseEq"result"]
    >- (qexists_tac ‘ck’ \\ fs [])
    \\ qpat_x_assum ‘evaluate ([_],_) = _’ assume_tac
    \\ first_assum $ drule_at $ Pos $ el 3
    \\ disch_then $ drule_at $ Pos last
    \\ imp_res_tac evaluate_clock
    \\ impl_tac >- fs []
    \\ strip_tac \\ fs []
    \\ qpat_x_assum ‘evaluate _ = (Rval _,_)’ assume_tac
    \\ drule evaluate_add_clock \\ fs []
    \\ disch_then $ qspec_then ‘ck'’ assume_tac \\ rw []
    \\ qexists_tac ‘ck+ck'’ \\ gvs [dec_clock_def])
  >~ [‘Handle’] >-
   (gvs [evaluate_def,CaseEq"prod",PULL_EXISTS]
    \\ first_assum $ drule_at $ Pos $ el 3
    \\ disch_then $ drule_at $ Pos last
    \\ impl_tac >- (fs [dec_clock_def] \\ strip_tac \\ gvs [])
    \\ strip_tac
    \\ gvs [AllCaseEqs()]
    \\ TRY (qexists_tac ‘ck’ \\ fs [] \\ NO_TAC)
    \\ qpat_x_assum ‘evaluate ([e0],_) = _’ assume_tac
    \\ first_assum $ drule_at $ Pos $ el 3
    \\ disch_then $ drule_at $ Pos last
    \\ imp_res_tac evaluate_clock
    \\ impl_tac >- fs []
    \\ strip_tac \\ fs []
    \\ qpat_x_assum ‘evaluate _ = (Rerr _,_)’ assume_tac
    \\ drule evaluate_add_clock \\ fs []
    \\ disch_then $ qspec_then ‘ck'’ assume_tac \\ rw []
    \\ qexists_tac ‘ck+ck'’ \\ gvs [dec_clock_def])
  >~ [‘Call’] >-
   (gvs [evaluate_def,CaseEq"prod",PULL_EXISTS]
    \\ first_assum $ drule_at $ Pos $ el 3
    \\ disch_then $ drule_at $ Pos last
    \\ impl_tac >- (fs [dec_clock_def] \\ strip_tac \\ gvs [])
    \\ strip_tac
    \\ reverse $ gvs [CaseEq"result"]
    >- (qexists_tac ‘ck’ \\ fs [])
    \\ gvs [CaseEq"option"]
    \\ gvs [find_code_def,state_rel_def])
  >~ [‘Join t n e1 e2’] >-
   (gvs [evaluate_def,CaseEq"prod",PULL_EXISTS]
    \\ first_assum $ drule_at $ Pos $ el 3
    \\ disch_then $ drule_at $ Pos last
    \\ impl_tac >- (fs [dec_clock_def] \\ strip_tac \\ gvs [])
    \\ strip_tac
    \\ rename [‘evaluate _ = (r3,s3)’]
    \\ reverse $ Cases_on ‘∃vs. r3 = Rerr (Rraise (ExitTo 0 vs)) ∧ LENGTH vs = n’
    >- (qexists_tac ‘ck’ \\ gvs [AllCaseEqs()])
    \\ gvs []
    \\ qpat_x_assum ‘evaluate ([_],_ ++ _,_) = _’ assume_tac
    \\ first_assum $ drule_at $ Pos $ el 3
    \\ disch_then $ drule_at $ Pos last
    \\ imp_res_tac evaluate_clock
    \\ impl_tac >- fs []
    \\ strip_tac \\ fs []
    \\ qpat_x_assum ‘evaluate _ = (Rerr _,_)’ assume_tac
    \\ drule evaluate_add_clock \\ fs []
    \\ disch_then $ qspec_then ‘ck'’ assume_tac
    \\ qexists_tac ‘ck+ck'’ \\ gvs [])
  >~ [‘Exit’] >-
   (gvs [evaluate_def,CaseEq"prod",PULL_EXISTS]
    \\ first_assum $ drule_at $ Pos $ el 3
    \\ disch_then $ drule_at $ Pos last
    \\ impl_tac >- (fs [dec_clock_def] \\ strip_tac \\ gvs [])
    \\ strip_tac \\ qexists_tac ‘ck’ \\ fs []
    \\ gvs [AllCaseEqs()])
  >~ [‘Letrec’] >-
   (gvs [evaluate_def,CaseEq"prod",PULL_EXISTS]
    \\ ‘s1.max_app = t1.max_app’ by fs [state_rel_def]
    \\ gvs [CaseEq"bool",CaseEq"option"]
    \\ first_assum $ drule_at $ Pos $ el 3
    \\ disch_then $ drule_at $ Pos last
    \\ (impl_tac >- (fs [dec_clock_def] \\ strip_tac \\ gvs []))
    \\ strip_tac
    \\ qexists_tac ‘ck’ \\ fs [])
  \\ rename [‘Op t p xs’]
  \\ gvs [evaluate_def,CaseEq"prod",PULL_EXISTS]
  \\ first_assum $ drule_at $ Pos $ el 3
  \\ disch_then $ drule_at $ Pos last
  \\ impl_tac >- (
    conj_tac >- (IF_CASES_TAC \\ gvs [])
    \\ strip_tac \\ gvs [])
  \\ strip_tac
  \\ reverse $ gvs [CaseEq"result"]
  >- (qexists_tac ‘ck’ \\ fs [])
  \\ Cases_on ‘p ≠ Install ∧ p ≠ ThunkOp ForceThunk’ \\ gvs []
  \\ gvs [evaluate_def,CaseEq"prod",PULL_EXISTS]
  >-
   (qabbrev_tac ‘vr = λv1 v2. v1 = v2:closSem$v’
    \\ ‘simple_val_rel vr’ by
      (fs [simple_val_rel_def]
       \\ rw [] \\ fs [Abbr‘vr’] \\ gvs [LIST_REL_eq'])
    \\ rename [‘state_rel s3 t3’]
    \\ ‘state_rel_1 s3 t3’ by fs [state_rel_def,state_rel_1_def]
    \\ drule_at (Pos $ el 3) simple_val_rel_do_app
    \\ disch_then drule
    \\ rename [‘Rval vs’]
    \\ disch_then $ qspecl_then [‘REVERSE vs’,‘REVERSE vs’,‘p’] mp_tac
    \\ impl_tac >-
     (reverse conj_tac >- (qid_spec_tac ‘vs’ \\ Induct \\ gvs [Abbr‘vr’])
      \\ fs [simple_state_rel_def] \\ simp [Abbr‘vr’] \\ rpt $ pop_assum kall_tac
      \\ rw [] \\ gvs [state_rel_1_def]
      \\ TRY $ drule_all FEVERY_FLOOKUP \\ fs [LIST_REL_eq',OPTREL_eq'])
    \\ strip_tac
    \\ qexists_tac ‘ck’ \\ fs []
    \\ reverse $ gvs [AllCaseEqs()]
    \\ gvs [Abbr‘vr’]
    >- (Cases_on ‘err’ \\ gvs []
        \\ rename [‘raised_rel _ x’] \\ Cases_on ‘x’ \\ gvs [LIST_REL_eq'])
    \\ fs [state_rel_def,state_rel_1_def]
    \\ drule_then irule do_app_oHD_globals \\ fs [])
  >~ [`do_install`] >- (
    rename [‘state_rel s3 t3’]
    \\ qpat_x_assum ‘do_install _ _ = _’ mp_tac
    \\ simp [Once do_install_def]
    \\ simp [AllCaseEqs()] \\ strip_tac \\ gvs []
    \\ pairarg_tac \\ gvs []
    \\ gvs [CaseEq"bool"]
    \\ gvs [CaseEq"option"]
    \\ gvs [CaseEq"prod"]
    \\ ‘s3.compile = pure_cc (insert_interp ## I) t3.compile ∧
        t3.compile_oracle = pure_co (insert_interp ## I) ∘ s3.compile_oracle ∧
        t3.clock = s3.clock ∧
        FDOM t3.code = EMPTY ∧ FDOM s3.code = EMPTY’
          by fs [state_rel_def]
    \\ ‘insert_interp exps ≠ []’ by (gvs [insert_interp_def] \\ gvs [AllCaseEqs()])
    \\ gvs [CaseEq"bool"]
    >-
     (qexists_tac ‘ck’ \\ fs []
      \\ simp [do_install_def]
      \\ fs [pure_co_def,pure_cc_def]
      \\ fs [o_DEF,shift_seq_def]
      \\ fs [state_rel_def,FUN_EQ_THM]
      \\ rpt (first_x_assum (qspec_then ‘0:num’ assume_tac) \\ gvs [FUPDATE_LIST]))
    \\ ‘aux = []’ by
     (fs [state_rel_def,FUN_EQ_THM]
      \\ rpt (first_x_assum (qspec_then ‘0:num’ assume_tac) \\ gvs [FUPDATE_LIST]))
    \\ gvs [SWAP_REVERSE_SYM,CaseEq"prod"]
    \\ drule_then strip_assume_tac block_exits_imp
    \\ drule_then assume_tac block_exits_any_state
    \\ drule_at (Pos $ el 2) evaluate_insert_interp \\ fs [FUPDATE_LIST]
    \\ disch_then $ qspec_then ‘t3 with
                <|clock := t3.clock − 1;
                  compile_oracle := shift_seq 1 t3.compile_oracle;
                  ptr_eq_oracle := shift_seq 1 t3.ptr_eq_oracle;
                  code := t3.code |>’ mp_tac
    \\ impl_tac
    >-
     (fs [interp_assum_def] \\ rpt strip_tac
      >-
       (last_x_assum irule \\ fs []
        \\ first_assum $ irule_at Any \\ fs []
        \\ imp_res_tac evaluate_clock \\ fs [])
      >-
       (last_x_assum irule \\ fs []
        \\ first_assum $ irule_at Any \\ fs []
        \\ imp_res_tac evaluate_clock \\ fs [])
      \\ gvs [FUN_EQ_THM,shift_seq_def,state_rel_def])
    \\ strip_tac
    \\ qpat_x_assum ‘evaluate _ = (Rval _,_)’ assume_tac
    \\ drule evaluate_add_clock \\ fs []
    \\ disch_then $ qspec_then ‘ck'’ assume_tac
    \\ qexists_tac ‘ck+ck'’ \\ fs [PULL_EXISTS]
    \\ fs [do_install_def,pure_co_def,shift_seq_def,pure_cc_def,pure_co_def,PULL_EXISTS]
    \\ gvs [FUPDATE_LIST]
    \\ gvs [AllCaseEqs()])
  >~ [`dest_thunk`] >- (
    gvs [AllCaseEqs()]
    \\ gvs [oneline dest_thunk_def, AllCaseEqs(), PULL_EXISTS]
    \\ qrefine `ck + ck'` \\ gvs []
    \\ `∀ck'. evaluate (xs,env,t1 with clock := ck + (ck' + t1.clock)) =
          (Rval [RefPtr F ptr],t2 with clock := ck' + t2.clock)` by (
      rw [] \\ drule evaluate_add_clock \\ gvs []) \\ gvs []
    \\ imp_res_tac state_rel_refs_clocks_eqs \\ gvs [PULL_EXISTS]
    >- (qexists `0` \\ gvs [state_rel_def])
    \\ (
      last_x_assum $ qspecl_then [`[AppUnit (Var None 0)]`, `s'`] mp_tac
      \\ gvs [GSYM PULL_FORALL]
      \\ impl_tac
      >- (imp_res_tac evaluate_clock \\ gvs [AppUnit_def])
      \\ disch_then $ qspec_then `[v]` mp_tac \\ gvs [dec_clock_def]
      \\ disch_then $ qspec_then `t2` mp_tac \\ gvs [dec_clock_def]
      \\ rw []
      \\ goal_assum drule \\ gvs []
      \\ imp_res_tac state_rel_update_thunk \\ rw []))
QED

Theorem evaluate_interp_thm:
   ∀xs env (s1:('c,'ffi) closSem$state) t1 res s2.
     evaluate (xs,env,s1) = (res,s2) ∧ res <> Rerr (Rabort Rtype_error) ∧
     state_rel s1 t1 ⇒
     ∃ck t2.
        evaluate (xs,env,(t1 with clock := t1.clock + ck)) = (res,t2) ∧
        state_rel s2 t2
Proof
  rw [] \\ imp_res_tac evaluate_interp_lemma
  \\ qexists_tac ‘ck’ \\ fs []
QED

(* ------------------------------------------------------------------------- *
   not has_install ignores compiler oracle
 * ------------------------------------------------------------------------- *)

Definition v_ok_def[simp]:
  (v_ok (Number i) ⇔ T) ∧
  (v_ok (Word64 w) ⇔ T) ∧
  (v_ok (Block n vs) ⇔ EVERY v_ok vs) ∧
  (v_ok (ByteVector ws) ⇔ T) ∧
  (v_ok (RefPtr b n) ⇔ T) ∧
  (v_ok (Closure loco vs1 env1 n bod1) ⇔
    ~ has_install bod1 ∧ EVERY v_ok env1 ∧ EVERY v_ok vs1) ∧
  (v_ok (Recclosure loco vs1 env1 fns1 i) ⇔
    EVERY v_ok env1 ∧ EVERY v_ok vs1 ∧ i < LENGTH fns1 ∧
    EVERY ($~ o has_install o SND) fns1)
Termination
  WF_REL_TAC ‘measure v_size’
End

Definition res_ok_def[simp]:
  res_ok (Rerr (Rabort _)) = T ∧
  res_ok (Rerr (Rraise (Exn v))) = v_ok v ∧
  res_ok (Rerr (Rraise (ExitTo n vs))) = EVERY v_ok vs ∧
  res_ok (Rval v) = EVERY v_ok v
End

Definition state_rel'_def:
  state_rel' (s:('c,'ffi) closSem$state) (t:('c,'ffi) closSem$state) <=>
    (!n. SND (SND (s.compile_oracle n)) = []) ∧
    s.code = FEMPTY ∧ t.code = FEMPTY ∧
    t.max_app = s.max_app ∧ 1 <= s.max_app ∧
    t.clock = s.clock ∧
    t.ffi = s.ffi ∧
    s.globals = t.globals ∧ EVERY (OPTION_ALL v_ok) t.globals ∧
    s.refs = t.refs ∧
    FEVERY (λ(k,v). ∀vs. v = ValueArray vs ⇒ EVERY v_ok vs) t.refs ∧
    FEVERY (λ(k,v). ∀m w. v = Thunk m w ⇒ v_ok w) t.refs ∧
    s.compile = pure_cc (insert_interp ## I) t.compile ∧
    t.compile_oracle = pure_co (insert_interp ## I) o s.compile_oracle ∧
    t.ptr_eq_oracle = s.ptr_eq_oracle
End

Theorem lookup_vars_ok:
  ∀vs env env'. lookup_vars vs env = SOME env' ∧ EVERY v_ok env ⇒ EVERY v_ok env'
Proof
  Induct \\ fs [lookup_vars_def]
  \\ rw [] \\ gvs [AllCaseEqs()]
  \\ res_tac \\ fs []
  \\ gvs [EVERY_EL]
QED

Theorem state_rel'_clock[local]:
  state_rel' s t ⇒ t.clock = s.clock
Proof
  fs [state_rel'_def]
QED

Theorem state_rel'_refs[local]:
  state_rel' s t ⇒ t.refs = s.refs
Proof
  fs [state_rel'_def]
QED

Theorem state_rel'_dec_clock[local]:
  state_rel' s t ⇒ state_rel' (dec_clock 1 s) (dec_clock 1 t)
Proof
  gvs [state_rel'_def, dec_clock_def]
QED

Theorem has_install_list_eq[local]:
  ∀xs. has_install_list xs ⇔ EXISTS has_install xs
Proof
  Induct \\ fs [has_install_def]
QED

Theorem evaluate_change_oracle:
   (!tmp xs env (s1:('c,'ffi) closSem$state) t1 res s2 n.
     tmp = (xs,env,s1) ∧
     (evaluate (xs,env,s1) = (res,s2)) ∧ res <> Rerr (Rabort Rtype_error) ⇒
     state_rel' s1 t1 ∧ ~(has_install_list xs) ∧ EVERY v_ok env ==>
     ?t2.
        (evaluate (xs,env,t1) = (res,t2)) ∧
        state_rel' s2 t2 ∧ res_ok res) ∧
   (!loc f args (s:('c,'ffi) closSem$state) res s2 t1.
       evaluate_app loc f args s = (res,s2) ∧ res <> Rerr (Rabort Rtype_error) ⇒
       state_rel' s t1 ∧ EVERY v_ok args ∧ v_ok f
       ⇒
       ?t2.
          (evaluate_app loc f args t1 = (res,t2)) ∧
          state_rel' s2 t2 ∧ res_ok res)
Proof
  ho_match_mp_tac evaluate_ind \\ srw_tac[][]
  \\ fs [has_install_def]
  >~ [‘evaluate ([],env,t1)’] >-
   (gvs [evaluate_def])
  >~ [‘evaluate ((_::_::_),env,t1)’] >-
   (gvs [evaluate_def,AllCaseEqs()]
    \\ res_tac \\ gvs []
    \\ res_tac \\ gvs []
    \\ imp_res_tac evaluate_SING \\ gvs [])
  >~ [‘evaluate ([Var _ _],env,t1)’] >-
    gvs [evaluate_def,AllCaseEqs(),EVERY_EL]
  >~ [‘evaluate ([If _ _ _ _],env,t1)’] >-
   (gvs [evaluate_def,AllCaseEqs(),EVERY_EL]
    \\ res_tac \\ gvs [])
  >~ [‘evaluate ([Let _ _ _],env,t1)’] >-
   (gvs [evaluate_def,AllCaseEqs(),EVERY_EL]
    \\ res_tac \\ gvs [])
  >~ [‘Tick’] >-
   (gvs [evaluate_def,AllCaseEqs(),EVERY_EL]
    >- fs [state_rel'_def]
    \\ ‘state_rel' (dec_clock 1 s) (dec_clock 1 t1)’ by
         fs [state_rel'_def,dec_clock_def]
    \\ res_tac \\ fs []
    \\ fs [state_rel'_def])
  >~ [‘evaluate ([Raise _ _],env,t1)’] >-
   (gvs [evaluate_def,AllCaseEqs(),EVERY_EL]
    \\ res_tac \\ gvs []
    \\ imp_res_tac evaluate_SING \\ gvs [])
  >~ [‘evaluate ([Handle _ _ _],env,t1)’] >-
   (gvs [evaluate_def,AllCaseEqs(),EVERY_EL]
    \\ res_tac \\ gvs [])
  >~ [‘evaluate ([Join _ _ _ _],env,t1)’] >-
   (gvs [evaluate_def,AllCaseEqs(),EVERY_EL]
    \\ res_tac \\ gvs [])
  >~ [‘evaluate ([Exit _ _ _],env,t1)’] >-
   (gvs [evaluate_def,AllCaseEqs(),EVERY_EL]
    \\ res_tac \\ gvs [])
  >~ [‘Fn’] >-
   (gvs [evaluate_def,AllCaseEqs(),state_rel'_def]
    \\ res_tac \\ gvs [SF ETA_ss]
    \\ imp_res_tac lookup_vars_ok \\ fs [])
  >~ [‘Call’] >-
   (gvs [evaluate_def,AllCaseEqs()]
    \\ res_tac \\ fs [EXISTS_PROD,PULL_EXISTS]
    \\ gvs [find_code_def,state_rel'_def])
  >~ [‘Op’] >-
   (gvs [evaluate_def,CaseEq"prod"]
    \\ rename [‘evaluate (xs,env,s) = (vvv,rr)’]
    \\ Cases_on ‘vvv ≠ Rerr (Rabort Rtype_error)’ \\ gvs []
    \\ first_x_assum drule \\ rw [] \\ fs []
    \\ Cases_on ‘vvv’ \\ fs [] \\ gvs []
    \\ qabbrev_tac ‘vr = λv1 v2. v1 = v2 ∧ v_ok v1’
    \\ ‘simple_val_rel vr’ by
      (fs [simple_val_rel_def]
       \\ rw [] \\ fs [Abbr‘vr’] \\ gvs []
       \\ eq_tac \\ gvs [] \\ rw [] \\ fs []
       \\ pop_assum mp_tac
       >- (rename [‘LIST_REL _ _ xs’] \\ Induct_on ‘xs’ \\ fs [])
       >- (rename [‘LIST_REL _ ys xs’]
           \\ qid_spec_tac ‘xs’ \\ qid_spec_tac ‘ys’
           \\ Induct \\ gvs [PULL_EXISTS])
       >- (rename [‘LIST_REL _ ys xs’]
           \\ qid_spec_tac ‘xs’ \\ qid_spec_tac ‘ys’
           \\ Induct \\ gvs [PULL_EXISTS] \\ rw [] \\ res_tac \\ fs []))
    \\ drule_at (Pos $ el 3) simple_val_rel_do_app
    \\ disch_then drule
    \\ rename [‘Rval vs’]
    \\ disch_then $ qspecl_then [‘REVERSE vs’,‘REVERSE vs’,‘op’] mp_tac
    \\ impl_tac >-
     (reverse conj_tac >-
        (qpat_x_assum ‘EVERY _ _’ mp_tac
         \\ qid_spec_tac ‘vs’ \\ Induct \\ gvs [Abbr‘vr’])
      \\ fs [simple_state_rel_def] \\ simp [Abbr‘vr’] \\ rpt $ pop_assum kall_tac
      \\ rw [] \\ gvs [state_rel'_def]
      >- (
        imp_res_tac FEVERY_FLOOKUP \\ pairarg_tac
        \\ gvs [EVERY_EL, LIST_REL_EL_EQN])
      >- (
        imp_res_tac FEVERY_FLOOKUP \\ pairarg_tac
        \\ gvs [EVERY_EL, LIST_REL_EL_EQN])
      >- (qpat_x_assum ‘EVERY _ _’ mp_tac
          \\ rename [‘EVERY _ xs’] \\ qid_spec_tac ‘xs’ \\ Induct
          \\ fs [] \\ Cases \\ fs [])
      >- (gvs [FEVERY_DEF,SF DNF_ss,FAPPLY_FUPDATE_THM] \\ rw []
          \\ res_tac \\ fs [])
      >- (gvs [FEVERY_DEF,SF DNF_ss,FAPPLY_FUPDATE_THM]
          \\ ‘xs = ys ∧ EVERY v_ok xs’ by
            (pop_assum mp_tac \\ qid_spec_tac ‘xs’ \\ qid_spec_tac ‘ys’
             \\ Induct \\ fs [PULL_EXISTS] \\ rw [] \\ gvs [] \\ res_tac \\ fs [])
          \\ gvs [] \\ rw [] \\ fs [] \\ res_tac \\ fs [])
      >- (gvs [FEVERY_DEF,SF DNF_ss,FAPPLY_FUPDATE_THM] \\ rw []
          \\ res_tac \\ fs [])
      \\ pop_assum mp_tac
      \\ qid_spec_tac ‘xs’
      \\ qid_spec_tac ‘ys’
      \\ Induct \\ fs [PULL_EXISTS]
      \\ rw [] \\ res_tac \\ fs []
      \\ Cases_on ‘h’ \\ fs []
      \\ Cases_on ‘x’ \\ fs [] \\ gvs [])
    \\ strip_tac
    \\ Cases_on `op = ThunkOp ForceThunk` \\ gvs []
    >- (
      gvs [oneline dest_thunk_def, AllCaseEqs(), PULL_EXISTS]
      \\ imp_res_tac state_rel'_refs \\ gvs []
      \\ imp_res_tac state_rel'_clock \\ gvs [PULL_EXISTS]
      >- (
        gvs [state_rel'_def]
        \\ imp_res_tac FEVERY_FLOOKUP
        \\ rpt (pairarg_tac \\ gvs []))
      \\ (
        gvs [AppUnit_def, has_install_def]
        \\ imp_res_tac state_rel'_dec_clock
        \\ last_x_assum drule
        \\ impl_tac
        >- (
          gvs [state_rel'_def]
          \\ imp_res_tac FEVERY_FLOOKUP
          \\ rpt (pairarg_tac \\ gvs []))
        \\ rw [] \\ gvs []
        \\ gvs [oneline update_thunk_def, AllCaseEqs()]
        \\ gvs [oneline dest_thunk_def, AllCaseEqs()]
        \\ gvs [oneline store_thunk_def, AllCaseEqs(), PULL_EXISTS]
        \\ imp_res_tac state_rel'_refs \\ gvs []
        \\ gvs [state_rel'_def]
        \\ gvs [FEVERY_DEF,FAPPLY_FUPDATE_THM] \\ rw []
        \\ res_tac \\ fs []))
    \\ gvs [AllCaseEqs()]
    \\ gvs [Abbr‘vr’]
    \\ Cases_on ‘err’ \\ gvs []
    \\ rename [‘raised_rel _ x’] \\ Cases_on ‘x’
    \\ gvs [res_ok_def,LIST_REL_EL_EQN,EVERY_EL,LIST_EQ_REWRITE])
  >~ [‘Letrec’] >-
   (gvs [evaluate_def,AllCaseEqs()]
    \\ first_x_assum drule
    \\ (impl_tac >-
     (gvs [EVERY_GENLIST,SF ETA_ss] \\ gvs [EVERY_EL]
      \\ rw []
      \\ TRY (drule lookup_vars_ok)
      \\ gvs [has_install_list_eq,EVERY_EL] \\ rw []
      \\ first_x_assum drule
      \\ Cases_on ‘EL n fns’ \\ fs []
      \\ gvs [EL_MAP]))
    \\ strip_tac \\ fs []
    \\ gvs [EVERY_EL] \\ rw [] \\ res_tac \\ gvs [state_rel'_def])
  >~ [‘App’] >-
   (gvs [evaluate_def,AllCaseEqs()]
    \\ res_tac \\ fs [EXISTS_PROD,PULL_EXISTS]
    \\ res_tac \\ fs []
    \\ imp_res_tac evaluate_SING \\ gvs [])
  >~ [‘evaluate_app’] >-
   (gvs [evaluate_def,AllCaseEqs(),block_exits_cases]
    \\ ‘s.max_app = t1.max_app’ by fs [state_rel'_def] \\ fs []
    \\ TRY (fs [state_rel'_def,dec_clock_def] \\ NO_TAC)
    >-
     (fs [state_rel'_def,dec_clock_def]
      \\ Cases_on ‘f’ \\ gvs [dest_closure_def,AllCaseEqs(),SF ETA_ss]
      \\ pairarg_tac \\ gvs [dest_closure_def,AllCaseEqs(),SF ETA_ss])
    \\ gvs [PULL_EXISTS]
    \\ rename [‘SUC (LENGTH vs)’]
    \\ ‘state_rel' (dec_clock (SUC (LENGTH vs) − LENGTH rest_args) s)
                   (dec_clock (SUC (LENGTH vs) − LENGTH rest_args) t1)’ by
             gvs [dec_clock_def,state_rel'_def]
    \\ rpt $ first_x_assum drule
    \\ ‘~has_install exp ∧ EVERY v_ok env ∧ EVERY v_ok rest_args’ by
     (Cases_on ‘f’ \\ gvs [dest_closure_def,AllCaseEqs(),SF ETA_ss]
      \\ rpt (pairarg_tac \\ gvs [dest_closure_def,AllCaseEqs(),SF ETA_ss])
      \\ rpt $ irule_at Any EVERY_TAKE
      \\ rpt $ irule_at Any EVERY_DROP \\ fs []
      \\ gvs [EVERY_GENLIST]
      \\ gvs [EVERY_EL]
      \\ res_tac
      \\ qpat_x_assum ‘EL n _ = _’ assume_tac \\ fs [])
    \\ fs []
    \\ strip_tac \\ gvs []
    \\ imp_res_tac state_rel'_clock
    \\ res_tac \\ fs []
    \\ first_x_assum $ irule_at $ Pos last
    \\ fs [])
QED

(* ------------------------------------------------------------------------- *
   preservation of observable semantics
 * ------------------------------------------------------------------------- *)

Theorem init_globals[local]:
  (initial_state ffi max_app f co cc pe ck).globals = []
Proof
  EVAL_TAC
QED

Theorem exc_rel_T_refl[local,simp]:
  exc_rel (raised_rel (λx y. T)) e e
Proof
  Cases_on ‘e’ \\ fs [] \\ rename1 ‘raised_rel _ x _’
  \\ Cases_on ‘x’ \\ simp [LIST_REL_EL_EQN]
QED

Theorem semantics_attach_interpreter:
   semantics (ffi:'ffi ffi_state) max_app FEMPTY
     co (pure_cc (insert_interp ## I) cc) pe (attach_interpreter xs) <> Fail ==>
   (∀n. SND (SND (co n)) = []) ∧ 0 < max_app ==>
   semantics (ffi:'ffi ffi_state) max_app FEMPTY
     (pure_co (insert_interp ## I) ∘ co) cc pe (attach_interpreter xs) =
   semantics (ffi:'ffi ffi_state) max_app FEMPTY
     co (pure_cc (insert_interp ## I) cc) pe (attach_interpreter xs)
Proof
  strip_tac
  \\ ho_match_mp_tac IMP_semantics_eq \\ rw []
  \\ fs [] \\ fs [eval_sim_def] \\ rw []
  \\ Cases_on ‘has_install_list xs’ \\ fs []
  >-
   (gvs [attach_interpreter_def]
    \\ last_x_assum kall_tac
    \\ last_x_assum mp_tac
    \\ once_rewrite_tac [evaluate_CONS]
    \\ fs [compile_init_def,evaluate_def,do_app_def,do_int_app_def,
           init_globals,get_global_def,
           LUPDATE_def,EVAL “REPLICATE 1 x”]
    \\ qmatch_goalsub_abbrev_tac ‘evaluate (_,_,iis)’
    \\ CASE_TAC \\ strip_tac
    \\ qspecl_then [‘xs’,‘[]’,‘iis’] mp_tac evaluate_interp_thm
    \\ disch_then drule \\ fs []
    \\ disch_then $ qspec_then ‘initial_state ffi max_app
                                FEMPTY (pure_co (insert_interp ## I) ∘ co) cc pe k with
                        globals := [SOME (Closure NONE [] [] 1 clos_interpreter)]’ mp_tac
    \\ impl_tac
    >- (simp [Abbr‘iis’,state_rel_def,initial_state_def]
        \\ strip_tac \\ gvs [])
    \\ strip_tac \\ fs [closPropsTheory.initial_state_clock]
    \\ qexists_tac ‘ck’ \\ fs []
    \\ gvs [AllCaseEqs()]
    \\ fs [state_rel_def])
  >-
   (qmatch_asmsub_abbrev_tac ‘evaluate (_,_,iis) = _’
    \\ qspecl_then [‘attach_interpreter xs’,‘[]’,‘iis’] mp_tac
                   (evaluate_change_oracle |> SIMP_RULE std_ss [] |> CONJUNCT1)
    \\ fs []
    \\ disch_then $ qspec_then ‘initial_state ffi max_app
                                FEMPTY (pure_co (insert_interp ## I) ∘ co) cc pe k’ mp_tac
    \\ impl_tac
    >- (simp [Abbr‘iis’,state_rel'_def,initial_state_def,FEVERY_FEMPTY]
        \\ fs [attach_interpreter_def,has_install_def] \\ EVAL_TAC)
    \\ strip_tac \\ fs [closPropsTheory.initial_state_clock]
    \\ qexists_tac ‘0’ \\ fs []
    \\ fs [state_rel'_def])
QED

(* ------------------------------------------------------------------------- *
   syntactic lemmas
 * ------------------------------------------------------------------------- *)

Theorem opt_interp_lemma[local]:
  opt_interp x = SOME x' ⇒
  set_globals x' = {||} ∧
  set_globals x = {||} ∧
  (1 ≤ max_app ⇒ ¬contains_App_SOME max_app [x']) ∧
  every_Fn_vs_NONE [x'] ∧
  no_mti x' ∧
  esgc_free x ∧
  esgc_free x'
Proof
  strip_tac \\ gvs [opt_interp_def,AllCaseEqs()]
  \\ fs [no_mti_def,contains_App_SOME_def,op_gbag_def]
  \\ qsuff_tac ‘
    (∀x. can_interpret x ⇒ set_globals x = {||} ∧ esgc_free x) ∧
    (∀x. can_interpret_list x ⇒ elist_globals x = {||} ∧ EVERY esgc_free x)’
  >- (rw [] \\ res_tac \\ fs [])
  \\ rpt $ pop_assum kall_tac
  \\ ho_match_mp_tac can_interpret_ind \\ fs [can_interpret_def]
  \\ Cases \\ fs [can_interpret_op_def,op_gbag_def]
  \\ rename1 ‘GlobOp gop’
  \\ Cases_on ‘gop’ \\ fs [can_interpret_op_def,op_gbag_def]
QED

Theorem elist_globals_insert_interp:
  closProps$elist_globals (insert_interp xs) =
  closProps$elist_globals xs
Proof
  fs [insert_interp_def]
  \\ Induct_on ‘xs’ \\ fs [] \\ rw []
  \\ rename [‘insert_interp1 x’]
  \\ Cases_on ‘insert_interp1 x = x’ >- fs []
  \\ fs [insert_interp1_def,AllCaseEqs()]
  \\ reverse $ Cases_on ‘opt_interp x’ \\ gvs []
  >- (imp_res_tac opt_interp_lemma \\ fs [])
  \\ Cases_on ‘x’ \\ gvs []
  \\ qid_spec_tac ‘l’ \\ Induct \\ fs [] \\ rw []
  \\ rename [‘opt_interp1 hh’]
  \\ fs [opt_interp1_def]
  \\ Cases_on ‘opt_interp hh’ \\ fs []
  \\ imp_res_tac opt_interp_lemma \\ fs []
QED

Theorem contains_App_SOME_insert_interp:
  ¬contains_App_SOME max_app xs ∧ 1 ≤ max_app ⇒
  ¬contains_App_SOME max_app (insert_interp xs)
Proof
  Cases_on ‘1 ≤ max_app’ \\ fs []
  \\ fs [insert_interp_def]
  \\ once_rewrite_tac [contains_App_SOME_EXISTS]
  \\ fs [EVERY_MAP,o_DEF]
  \\ qid_spec_tac ‘xs’
  \\ match_mp_tac listTheory.EVERY_MONOTONIC \\ rw []
  \\ Cases_on ‘insert_interp1 x = x’ >- fs []
  \\ fs [insert_interp1_def,AllCaseEqs()]
  \\ reverse $ Cases_on ‘opt_interp x’ \\ gvs []
  >- (imp_res_tac opt_interp_lemma \\ fs [])
  \\ Cases_on ‘x’ \\ gvs []
  \\ fs [contains_App_SOME_def]
  \\ qpat_x_assum ‘¬contains_App_SOME max_app l’ mp_tac
  \\ once_rewrite_tac [contains_App_SOME_EXISTS]
  \\ fs [EVERY_MAP,o_DEF]
  \\ qid_spec_tac ‘l’
  \\ match_mp_tac listTheory.EVERY_MONOTONIC \\ rw []
  \\ rename [‘opt_interp1 hh’]
  \\ fs [opt_interp1_def]
  \\ Cases_on ‘opt_interp hh’ \\ fs []
  \\ imp_res_tac opt_interp_lemma \\ fs []
QED

Theorem every_Fn_vs_NONE_insert_interp:
  every_Fn_vs_NONE xs ⇒ every_Fn_vs_NONE (insert_interp xs)
Proof
  fs [insert_interp_def]
  \\ once_rewrite_tac [every_Fn_vs_NONE_EVERY]
  \\ fs [EVERY_MAP,o_DEF]
  \\ qid_spec_tac ‘xs’
  \\ match_mp_tac listTheory.EVERY_MONOTONIC \\ rw []
  \\ Cases_on ‘insert_interp1 x = x’ >- fs []
  \\ fs [insert_interp1_def,AllCaseEqs()]
  \\ reverse $ Cases_on ‘opt_interp x’ \\ gvs []
  >- (imp_res_tac opt_interp_lemma \\ fs [])
  \\ Cases_on ‘x’ \\ gvs []
  \\ qpat_x_assum ‘every_Fn_vs_NONE l’ mp_tac
  \\ once_rewrite_tac [every_Fn_vs_NONE_EVERY]
  \\ fs [EVERY_MAP,o_DEF]
  \\ qid_spec_tac ‘l’
  \\ match_mp_tac listTheory.EVERY_MONOTONIC \\ rw []
  \\ rename [‘opt_interp1 hh’]
  \\ fs [opt_interp1_def]
  \\ Cases_on ‘opt_interp hh’ \\ fs []
  \\ imp_res_tac opt_interp_lemma \\ fs []
QED

Theorem insert_interp_no_mti:
  MEM e (insert_interp xs) ⇒ EVERY no_mti xs ⇒ no_mti e
Proof
  qsuff_tac ‘EVERY no_mti xs ⇒ EVERY no_mti (insert_interp xs)’
  >- fs [EVERY_MEM]
  \\ fs [insert_interp_def]
  \\ fs [EVERY_MAP,o_DEF]
  \\ qid_spec_tac ‘xs’
  \\ match_mp_tac listTheory.EVERY_MONOTONIC \\ rw []
  \\ Cases_on ‘insert_interp1 x = x’ >- fs []
  \\ fs [insert_interp1_def,AllCaseEqs()]
  \\ reverse $ Cases_on ‘opt_interp x’ \\ gvs []
  >- (imp_res_tac opt_interp_lemma \\ fs [])
  \\ Cases_on ‘x’ \\ gvs []
  \\ gvs [no_mti_def,SF ETA_ss]
  \\ qpat_x_assum ‘EVERY no_mti l’ mp_tac
  \\ fs [EVERY_MAP,o_DEF]
  \\ qid_spec_tac ‘l’
  \\ match_mp_tac listTheory.EVERY_MONOTONIC \\ rw []
  \\ rename [‘opt_interp1 hh’]
  \\ fs [opt_interp1_def]
  \\ Cases_on ‘opt_interp hh’ \\ fs []
  \\ imp_res_tac opt_interp_lemma \\ fs []
QED

Theorem insert_interp_esgc_free:
  EVERY esgc_free (insert_interp xs) = EVERY esgc_free xs
Proof
  fs [insert_interp_def]
  \\ fs [EVERY_MAP,o_DEF]
  \\ qid_spec_tac ‘xs’
  \\ Induct \\ fs []
  \\ qsuff_tac ‘∀h. esgc_free (insert_interp1 h) = esgc_free h’ >- fs []
  \\ rw []
  \\ Cases_on ‘insert_interp1 h = h’ >- fs []
  \\ fs [insert_interp1_def,AllCaseEqs()]
  \\ reverse $ Cases_on ‘opt_interp h’ \\ gvs []
  >- (imp_res_tac opt_interp_lemma \\ fs [])
  \\ Cases_on ‘h’ \\ gvs []
  \\ gvs [no_mti_def,SF ETA_ss]
  \\ qsuff_tac ‘EVERY esgc_free (MAP opt_interp1 l) = EVERY esgc_free l’ >- fs []
  \\ qid_spec_tac ‘l’
  \\ Induct \\ fs []
  \\ qsuff_tac ‘∀h. esgc_free (opt_interp1 h) = esgc_free h’ >- fs []
  \\ rw []
  \\ fs [opt_interp1_def]
  \\ Cases_on ‘opt_interp h’ \\ fs []
  \\ imp_res_tac opt_interp_lemma \\ fs []
QED

