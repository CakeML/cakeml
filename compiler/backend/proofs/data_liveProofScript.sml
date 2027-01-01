(*
  Correctness proof for data_live
*)
Theory data_liveProof
Ancestors
  data_live dataSem dataProps
Libs
  preamble

val _ = temp_delsimps ["lift_disj_eq", "lift_imp_disj"]

val _ = temp_bring_to_front_overload"get_vars"{Name="get_vars",Thy="dataSem"};
val _ = temp_bring_to_front_overload"cut_env"{Name="cut_env",Thy="dataSem"};

Theorem SPLIT_PAIR[local]:
  !x y z. (x = (y,z)) <=> (y = FST x) /\ (z = SND x)
Proof
  Cases \\ SRW_TAC [] [] \\ METIS_TAC []
QED

Definition state_rel_def:
  state_rel (s1:('a,'ffi) dataSem$state) (t1:('a,'ffi) dataSem$state) (live:num_set) <=>
    s1.code = t1.code /\ s1.clock = t1.clock /\ s1.space = t1.space /\
    s1.arch_width = t1.arch_width /\
    s1.ffi = t1.ffi /\ s1.refs = t1.refs /\ s1.global = t1.global /\
    s1.handler = t1.handler /\ (LENGTH s1.stack = LENGTH t1.stack) /\
    s1.compile = t1.compile /\ s1.compile_oracle = t1.compile_oracle /\
    s1.ptr_eq_oracle = t1.ptr_eq_oracle /\
    (!x. x IN domain live ==> (lookup x s1.locals = lookup x t1.locals))
End

Theorem state_rel_ID[local]:
  !s live. state_rel s s live
Proof
  fs [state_rel_def]
QED

Theorem jump_exc_IMP_state_rel[local]:
  !s1 t1 s2 t2.
      (jump_exc s1 = SOME s2) /\ (jump_exc t1 = SOME t2) /\
      state_rel s1 t1 LN /\ (LENGTH s2.stack = LENGTH t2.stack) ==>
      state_rel (s2 with handler := s1.handler)
                (t2 with handler := t1.handler) LN
Proof
  REPEAT STRIP_TAC
  \\ FULL_SIMP_TAC std_ss [jump_exc_def]
  \\ every_case_tac >> fs[]
  \\ SRW_TAC [] [] \\ fs [state_rel_def]
QED

Theorem state_rel_IMP_eq[local]:
  state_rel s1 t1 anything ==>
  t1 = s1 with <| locals := t1.locals; stack := t1.stack |>
Proof
  rw [state_rel_def, state_component_equality]
QED

Theorem state_rel_IMP_do_app[local]:
  (do_app op args s1 = Rval (v,s2)) /\
    state_rel s1 t1 anything ==>
    (s1.handler = s2.handler) /\ (s1.stack = s2.stack) /\
    do_app op args t1 = Rval (v,s2 with <| locals := t1.locals ;
                                           stack := t1.stack |>)
Proof
  strip_tac \\ imp_res_tac do_app_const
  \\ drule state_rel_IMP_eq \\ disch_then SUBST1_TAC
  \\ simp [do_app_with_locals, do_app_with_stack]
QED

Theorem state_rel_IMP_do_app_err[local]:
  (do_app op args s1 = Rerr e) /\ state_rel s1 t1 anything ==>
    (do_app op args t1 = Rerr e)
Proof
  strip_tac
  \\ drule state_rel_IMP_eq \\ disch_then SUBST1_TAC
  \\ simp [do_app_with_locals, do_app_with_stack]
QED

Theorem state_rel_IMP_get_vars[local]:
  !args s1 t1 t xs.
      state_rel s1 t1 (list_insert args t) /\
      (get_vars args s1.locals = SOME xs) ==>
      (get_vars args t1.locals = SOME xs)
Proof
  Induct \\ fs [get_vars_def] \\ REPEAT STRIP_TAC
  \\ `state_rel s1 t1 (list_insert args t) /\
      (get_var h s1.locals = get_var h t1.locals)` by
   (fs [state_rel_def,list_insert_def,domain_list_insert,get_var_def]
    \\ METIS_TAC []) \\ fs []
  \\ every_case_tac >> fs[]
  \\ RES_TAC \\ fs [] \\ SRW_TAC [] []
QED

Theorem is_pure_do_app_Rerr_IMP[local]:
  is_pure op /\ do_app op xs s = Rerr e ==>
    Rabort Rtype_error = e
Proof
  rpt strip_tac \\ drule do_app_err \\ rw [] \\ gvs [is_pure_def]
QED

Theorem is_pure_do_app_Rval_IMP[local]:
  is_pure op /\ do_app op x s = Rval (q,r) ⇒ r = s
Proof
  strip_tac
  \\ gvs [oneline is_pure_def, AllCaseEqs(), AllCasePreds()]
  \\ gvs [do_app_def, do_space_def, dataLangTheory.op_space_reset_def,
          data_spaceTheory.op_space_req_def, do_app_aux_def, do_int_op_def,
          do_block_op_def, do_glob_op_def, do_mem_op_def, AllCaseEqs()]
QED

Theorem domain_list_delete[local]:
  domain (list_delete xs l) = domain l DIFF set xs
Proof
  rw [EXTENSION, domain_lookup, backend_commonTheory.lookup_list_delete]
  \\ Cases_on `MEM x xs` \\ fs []
QED

Theorem jump_exc_with_locals[local]:
  jump_exc (s with locals := env) = jump_exc s
Proof
  simp [jump_exc_def]
QED

Theorem jump_exc_LIFT[local]:
  (!s3. SOME s3 = jump_exc s ==>
        ?t3. SOME t3 = jump_exc t /\ state_rel s3 t3 LN /\
             s3.handler = t3.handler /\ LENGTH s3.stack = LENGTH t3.stack) /\
  s1.handler = s.handler /\ s1.stack = s.stack /\
  t1.handler = t.handler /\ t1.stack = t.stack /\ state_rel s1 t1 live ==>
  (!s3. SOME s3 = jump_exc s1 ==>
        ?t3. SOME t3 = jump_exc t1 /\ state_rel s3 t3 LN /\
             s3.handler = t3.handler /\ LENGTH s3.stack = LENGTH t3.stack)
Proof
  rw [jump_exc_def]
  \\ every_case_tac \\ gvs [state_rel_def]
QED

Theorem evaluate_ExitTo_stack[local]:
  evaluate (c,s) = (SOME (Rerr (Rraise (ExitTo k vs))),s1) ==>
  s1.handler = s.handler /\ s1.stack = s.stack
Proof
  strip_tac \\ qspecl_then [`c`,`s`] mp_tac evaluate_stack \\ simp []
QED

Theorem state_rel_cut_env[local]:
  !s t names live env.
  state_rel s t (inter names live) /\ cut_env names s.locals = SOME env ==>
  cut_env (inter names live) t.locals = SOME (inter t.locals (inter names live)) /\
  state_rel (s with locals := env)
            (t with locals := inter t.locals (inter names live)) live
Proof
  rw [cut_env_def,state_rel_def,SUBSET_DEF,domain_inter]
  \\ gvs [lookup_inter_alt,domain_inter]
  \\ metis_tac [domain_lookup]
QED

Theorem jump_exc_push_Env[local]:
  jump_exc (s with <| locals := l; stack := Env e :: xs; clock := c |>) =
  jump_exc (s with <| stack := xs; clock := c |>)
Proof
  rw [jump_exc_def] \\ gvs []
  >- (‘s.handler + 1 ≤ LENGTH xs’ by decide_tac
      \\ drule LASTN_CONS \\ simp [])
  \\ ‘s.handler = LENGTH xs’ by decide_tac
  \\ gvs [LASTN_LEMMA]
QED

Theorem jump_exc_cong[local]:
  s1.handler = s2.handler ∧ s1.stack = s2.stack ⇒
  jump_exc s1 =
  OPTION_MAP (λx. s1 with <| locals := x.locals; stack := x.stack;
                             handler := x.handler |>) (jump_exc s2)
Proof
  rw [jump_exc_def] \\ rpt CASE_TAC \\ simp []
QED

Theorem evaluate_compile[local]:
  !c s1 res s2 js l2 t1 l1 d.
      (evaluate (c,s1) = (res,s2)) /\ state_rel s1 t1 l1 /\
      (compile c js l2 = (d,l1)) /\ (res <> SOME (Rerr (Rabort Rtype_error))) /\
      (!s3. (jump_exc s1 = SOME s3) ==>
            ?t3. (jump_exc t1 = SOME t3) /\ state_rel s3 t3 LN /\
                 (t3.handler = s3.handler) /\
                 (LENGTH t3.stack = LENGTH s3.stack)) ==>
      ?t2. (evaluate (d,t1) = (res,t2)) /\
           state_rel s2 t2
             (case res of
              | NONE => l2
              | SOME (Rerr (Rraise (ExitTo k _))) =>
                  (case LLOOKUP js k of NONE => LN | SOME l => l)
              | _ => LN)
Proof
  ONCE_REWRITE_TAC [EQ_SYM_EQ]
  \\ recInduct evaluate_ind \\ REPEAT STRIP_TAC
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
  >- suspend "Call"
QED

Resume evaluate_compile[Skip]:
  (fs [evaluate_def,compile_def])
QED

Resume evaluate_compile[Move]:
  (fs [evaluate_def,compile_def,get_var_def,state_rel_def]
     \\ Cases_on `lookup src t1.locals`
     \\ fs [set_var_def,lookup_insert])
QED

Resume evaluate_compile[Assign]:
  (Cases_on `names_opt` THEN1
      (qpat_x_assum ‘(d,l1) = _’ mp_tac
       \\ fs [compile_def]
       \\ IF_CASES_TAC
       THEN1
        (strip_tac \\ fs []
         \\ rpt var_eq_tac \\ fs [evaluate_def,cut_state_opt_def]
         \\ every_case_tac \\ fs [] \\ rpt var_eq_tac
         \\ imp_res_tac is_pure_do_app_Rerr_IMP \\ fs []
         \\ imp_res_tac is_pure_do_app_Rval_IMP \\ fs [] \\ rpt var_eq_tac
         \\ fs [state_rel_def,set_var_def,lookup_insert,domain_lookup] \\ rw [])
       \\ pop_assum kall_tac \\ fs [] \\ strip_tac \\ rpt var_eq_tac
       \\ fs [evaluate_def,get_var_def,LET_DEF,cut_state_opt_def]
       \\ every_case_tac >> fs[] \\ SRW_TAC [] []
       \\ fs [compile_def,LET_DEF,evaluate_def,cut_state_opt_def] \\ rw[]
       \\ qmatch_assum_rename_tac`get_vars args _ = SOME xx`
       \\ `get_vars args t1.locals = SOME xx` by IMP_RES_TAC state_rel_IMP_get_vars
       \\ fs [] \\ IMP_RES_TAC state_rel_IMP_do_app
       \\ fs [] \\ IMP_RES_TAC state_rel_IMP_do_app_err
       \\ fs [state_rel_def,set_var_def,lookup_insert]
       \\ SRW_TAC [] [call_env_def,flush_state_def] \\ IMP_RES_TAC do_app_const
       \\ fs [domain_list_insert,state_component_equality] \\ rfs [])
     \\ fs [evaluate_def,get_var_def,LET_DEF]
     \\ every_case_tac >> fs[] \\ SRW_TAC [] []
     \\ fs [compile_def,LET_DEF,evaluate_def,cut_state_opt_def]
     \\ Q.MATCH_ASSUM_RENAME_TAC `do_app op vs t = _`
     \\ Cases_on `domain (list_insert args x) SUBSET domain s.locals` \\ fs []
     \\ fs [cut_state_def,cut_env_def]
     \\ Cases_on ‘domain x ⊆ domain r.locals’ \\ gvs []
     \\ (`domain (list_insert args (inter x (delete dest l2))) ⊆
                 domain t1.locals` by
      (`domain (list_insert args x) ⊆ domain s.locals` by
         (Cases_on `domain x ⊆ domain s.locals` \\ gvs []
          \\ gvs [sptreeTheory.domain_list_insert,SUBSET_DEF]
          \\ rw [] \\ drule_all get_vars_IMP_domain \\ simp [])
       \\ simp [SUBSET_DEF] \\ qx_gen_tac `v` \\ strip_tac
       \\ `v ∈ domain s.locals` by gvs [SUBSET_DEF,domain_list_insert,domain_inter]
       \\ fs [state_rel_def] \\ res_tac \\ gvs [domain_lookup]))
     \\ `domain (list_insert args x) ⊆ domain s.locals` by
          (Cases_on `domain x ⊆ domain s.locals` \\ gvs []
           \\ gvs [sptreeTheory.domain_list_insert,SUBSET_DEF]
           \\ rw [] \\ drule_all get_vars_IMP_domain \\ simp [])
     \\ fs []
     \\ `domain x ⊆ domain s.locals` by
          gvs [sptreeTheory.domain_list_insert,SUBSET_DEF]
     \\ `get_vars args t1.locals = SOME vs` by
          (irule state_rel_IMP_get_vars \\ metis_tac [])
     \\ fs [cut_state_def,cut_env_def]
     \\ `domain x ∩ (domain l2 DELETE dest) ⊆ domain t1.locals` by
          (qpat_x_assum `domain (list_insert args (inter x (delete dest l2))) ⊆ _` mp_tac
           \\ rewrite_tac [sptreeTheory.domain_list_insert,sptreeTheory.domain_inter,
                           sptreeTheory.domain_delete,SUBSET_DEF]
           \\ rw [] \\ metis_tac [])
     \\ simp []
     \\ `state_rel t (t1 with locals := inter t1.locals (inter x (delete dest l2))) LN` by
          gvs [state_rel_def]
     \\ IMP_RES_TAC state_rel_IMP_do_app
     \\ IMP_RES_TAC state_rel_IMP_do_app_err
     \\ gvs []
     \\ imp_res_tac do_app_const
     \\ qpat_x_assum `state_rel s t1 _` (strip_assume_tac o REWRITE_RULE [state_rel_def])
     \\ rewrite_tac [state_rel_def, set_var_def, flush_state_def]
     \\ rpt conj_tac
     \\ rpt strip_tac
     \\ gvs [lookup_insert, lookup_inter_alt, domain_inter, domain_delete,
             sptreeTheory.domain_list_insert])
QED

Resume evaluate_compile[Tick]:
  (fs [evaluate_def,compile_def,state_rel_def] \\ SRW_TAC [] []
     \\ fs [call_env_def,dec_clock_def,flush_state_def]
     \\ BasicProvers.FULL_CASE_TAC \\ fs [])
QED

Resume evaluate_compile[MakeSpace]:
  (fs [evaluate_def,compile_def,get_var_def,state_rel_def,LET_DEF,cut_env_def]
    \\ Cases_on `domain names SUBSET domain s.locals` \\ fs []
    \\ SRW_TAC [] [add_space_def]
    \\ fs [domain_inter,lookup_inter_assoc,lookup_inter_alt]
    \\ fs [domain_lookup,PULL_EXISTS,lookup_inter_EQ,SUBSET_DEF]
    \\ Cases_on `lookup x names` \\ fs [lookup_inter,oneTheory.one]
    \\ REPEAT BasicProvers.CASE_TAC \\ METIS_TAC [])
QED

Resume evaluate_compile[Raise]:
  (fs [evaluate_def,compile_def] \\ Cases_on `get_var n s.locals` \\ fs []
    \\ fs [state_rel_def]
    \\ Q.PAT_X_ASSUM `lookup n s.locals = lookup n t1.locals`
         (ASSUME_TAC o GSYM) \\ fs [get_var_def]
    \\ SRW_TAC [] [call_env_def]
    \\ Cases_on `jump_exc s` \\ fs [] \\ SRW_TAC [] []
    \\ Cases_on `jump_exc t1` \\ fs [] \\ SRW_TAC [] [])
QED

Resume evaluate_compile[Return]:
  (gvs [compile_def,evaluate_def]
    \\ Cases_on `get_vars ns s.locals` \\ gvs []
    \\ imp_res_tac state_rel_IMP_get_vars \\ gvs []
    \\ gvs [flush_state_def,state_rel_def])
QED

Resume evaluate_compile[Seq]:
  (fs [evaluate_def]
    \\ `?res1 u1. evaluate (c1,s) = (res1,u1)` by METIS_TAC [PAIR]
    \\ `?res2 u2. evaluate (c2,u1) = (res2,u2)` by METIS_TAC [PAIR]
    \\ `?x2 l5. compile c2 js l2 = (x2,l5)` by METIS_TAC [PAIR]
    \\ `?x1 l6. compile c1 js l5 = (x1,l6)` by METIS_TAC [PAIR]
    \\ fs [LET_DEF,compile_def,evaluate_def]
    \\ FIRST_X_ASSUM (MP_TAC o GSYM o Q.SPECL [`js`,`l5`,`t1`]) \\ fs []
    \\ Cases_on `res1 = SOME (Rerr (Rabort Rtype_error))` \\ fs []
    \\ MATCH_MP_TAC IMP_IMP \\ STRIP_TAC THEN1 (METIS_TAC [])
    \\ REPEAT STRIP_TAC
    \\ reverse (Cases_on `res1 = NONE`) \\ fs []
    THEN1 (SRW_TAC [] [] \\ Cases_on `res` \\ fs [])
    \\ Q.PAT_X_ASSUM `!x y. bb` (MP_TAC o GSYM o Q.SPECL [`js`,`l2`,`t2`]) \\ fs []
    \\ REV_FULL_SIMP_TAC std_ss []
    \\ MATCH_MP_TAC IMP_IMP \\ REPEAT STRIP_TAC \\ fs []
    \\ Q.PAT_X_ASSUM `!x.bbb` (ASSUME_TAC o GSYM)
    \\ IMP_RES_TAC evaluate_NONE_jump_exc \\ Q.PAT_X_ASSUM `!x.bbb` (K ALL_TAC)
    \\ RES_TAC
    \\ IMP_RES_TAC evaluate_NONE_jump_exc_ALT \\ POP_ASSUM (K ALL_TAC)
    \\ POP_ASSUM (K ALL_TAC) \\ fs []
    \\ `state_rel u1 t2 LN` by fs [state_rel_def]
    \\ MP_TAC (Q.SPECL [`u1`,`t2`] jump_exc_IMP_state_rel) \\ fs []
    \\ ASM_SIMP_TAC (srw_ss()) [state_rel_def])
QED

Resume evaluate_compile[If]:
  (Q.ABBREV_TAC `l9 = l2` \\ POP_ASSUM (K ALL_TAC)
    \\ `?d3 l3. compile c2 js l9 = (d3,l3)` by METIS_TAC [PAIR]
    \\ `?d2 l2. compile c1 js l9 = (d2,l2)` by METIS_TAC [PAIR]
    \\ fs [compile_def,LET_DEF] \\ rw []
    \\ fs [evaluate_def] \\ REPEAT STRIP_TAC
    \\ Cases_on `get_var n s.locals` \\ fs []
    \\ `(get_var n s.locals = get_var n t1.locals)` by
         (fs [state_rel_def,domain_union,domain_insert,get_var_def]
          \\ METIS_TAC [])
    \\ Cases_on `isBool T x` \\ fs [] THEN1
     (Q.PAT_X_ASSUM `xxx = evaluate (c1,s)` (ASSUME_TAC o GSYM) \\ fs []
      \\ FIRST_X_ASSUM (MP_TAC o Q.SPECL [`js`,`l9`,`t1`]) \\ fs []
      \\ MATCH_MP_TAC IMP_IMP \\ STRIP_TAC
      \\ ONCE_REWRITE_TAC [EQ_SYM_EQ] \\ REPEAT STRIP_TAC \\ fs []
      \\ fs [state_rel_def,domain_union])
    \\ Cases_on `isBool F x` \\ fs [] THEN1
     (Q.PAT_X_ASSUM `xxx = evaluate (c2,s)` (ASSUME_TAC o GSYM) \\ fs []
      \\ FIRST_X_ASSUM (MP_TAC o Q.SPECL [`js`,`l9`,`t1`]) \\ fs []
      \\ MATCH_MP_TAC IMP_IMP \\ STRIP_TAC
      \\ ONCE_REWRITE_TAC [EQ_SYM_EQ] \\ REPEAT STRIP_TAC \\ fs []
      \\ fs [state_rel_def,domain_union]))
QED

Resume evaluate_compile[Force]:
  Cases_on ‘ret’ \\ gvs [evaluate_def, compile_def]
  >- suspend "Force_NONE"
  >- suspend "Force_SOME"
QED

Resume evaluate_compile[Force_NONE]:
  Cases_on ‘get_var src s.locals’ \\ gvs []
  \\ ‘get_var src t1.locals = get_var src s.locals’
    by gvs [state_rel_def, get_var_def] \\ gvs []
  \\ ‘t1.refs = s.refs’ by gvs [state_rel_def] \\ gvs []
  \\ Cases_on ‘dest_thunk x s.refs’ \\ gvs []
  \\ Cases_on ‘t’ \\ gvs []
  >- gvs [state_rel_def, flush_state_def]
  \\ ‘t1.code = s.code’
    by gvs [state_rel_def] \\ gvs []
  \\ Cases_on ‘find_code (SOME loc) [x; v] s.code’
  \\ gvs []
  \\ Cases_on ‘x'’ \\ gvs []
  \\ rename1 ‘find_code _ _ _ = SOME (args1,prog)’
  \\ ‘t1.clock = s.clock’ by gvs [state_rel_def] \\ gvs []
  \\ Cases_on ‘s.clock = 0’ \\ gvs []
  >- gvs [state_rel_def, flush_state_def]
  \\ Cases_on ‘evaluate (prog,call_env args1 (dec_clock s))’
  \\ rename1 ‘evaluate (prog,call_env args1 (dec_clock s)) = (res1,u2)’
  \\ Cases_on ‘res1’ \\ gvs []
  \\ rename1 ‘evaluate (prog,_) = (SOME res2,s4)’
  \\ ‘res = SOME res2 ∧ s4 = s2 ∧ ∀k vs. res2 ≠ Rerr (Rraise (ExitTo k vs))’
        by (every_case_tac \\ gvs [])
      \\ qpat_x_assum ‘(res,s2) = _’ kall_tac
      \\ gvs []
      \\ qspecl_then [‘prog’,‘call_env args1 (dec_clock s)’] mp_tac
                 evaluate_stack_swap
  \\ fs []
  \\ ‘call_env args1 (dec_clock t1) = call_env args1 (dec_clock s)
        with <| stack := t1.stack |>’
    by fs [call_env_def, dec_clock_def, state_rel_def,
           state_component_equality, flush_state_def]
  \\ Cases_on ‘res2’ \\ fs []
  >- (
    fs [call_env_def,dec_clock_def] \\ rpt strip_tac
    \\ ‘LENGTH s.stack = LENGTH t1.stack’ by fs [state_rel_def]
    \\ first_x_assum $ qspec_then ‘t1.stack’ mp_tac \\ fs []
    \\ strip_tac
    \\ fs [state_rel_def])
  \\ Cases_on ‘e’ \\ fs []
  >- (
    Cases_on ‘a’ \\ fs []
    \\ rpt strip_tac
    \\ pop_assum $ qspec_then ‘t1.stack’ mp_tac
    \\ qpat_x_assum ‘!x.bbb’ (mp_tac o GSYM)
    \\ rename1
         ‘jump_exc (call_env args1 (dec_clock s)) = SOME s3’
    \\ qpat_x_assum ‘jump_exc (call_env args1 (dec_clock s)) = SOME s3’
          (mp_tac o GSYM)
    \\ simp [call_env_def, dec_clock_def, Once jump_exc_def, LET_THM]
    \\ ntac 2 CASE_TAC \\ strip_tac
    \\ pop_assum (fn th => full_simp_tac std_ss [GSYM th])
    \\ asm_simp_tac (srw_ss()) [Once jump_exc_def]
    \\ simp [Once jump_exc_def]
    \\ strip_tac
    \\ ‘s.handler = t1.handler ∧ LENGTH s.stack = LENGTH t1.stack’ by
      (qpat_x_assum ‘state_rel s t1 _’ mp_tac \\ simp [state_rel_def])
    \\ Cases_on ‘LASTN (t1.handler + 1) t1.stack’ \\ gvs []
    \\ rename1 ‘LASTN _ t1.stack = fr::rest’
    \\ Cases_on ‘fr’ \\ gvs []
    \\ rename1 ‘LASTN _ t1.stack = Exc env1 h1::rest’
    \\ disch_then (qspec_then ‘s with <|locals := env1; stack := rest;
                                 handler := h1; clock := s.clock − 1|>’ mp_tac)
    \\ impl_tac >- simp [jump_exc_def]
    \\ strip_tac \\ simp []
    \\ gvs [state_rel_def]
    \\ qspecl_then [‘prog’,‘call_env args1 (dec_clock s)’] mp_tac evaluate_stack
    \\ simp [jump_exc_def, call_env_def, dec_clock_def])
  \\ Cases_on ‘a’ \\ fs []
  \\ fs [call_env_def,dec_clock_def] \\ rpt strip_tac
  \\ ‘LENGTH s.stack = LENGTH t1.stack’ by fs [state_rel_def]
  \\ first_x_assum $ qspec_then ‘t1.stack’ mp_tac \\ fs []
  \\ rw [state_rel_def]
QED

Resume evaluate_compile[Force_SOME]:
  Cases_on ‘x’
    \\ rename1 ‘(d,l1) = compile (Force (SOME (v,names)) loc src) js l2’
    \\ fs [compile_def, LET_DEF, evaluate_def]
    \\ ‘get_var src t1.locals = get_var src s.locals’
      by gvs [state_rel_def, get_var_def] \\ gvs []
    \\ Cases_on ‘get_var src s.locals’ \\ gvs []
    \\ ‘t1.refs = s.refs’ by gvs [state_rel_def] \\ gvs []
    \\ Cases_on ‘dest_thunk x s.refs’ \\ gvs []
    \\ Cases_on ‘t’ \\ gvs []
    >- (
      gvs [AllCaseEqs(), PULL_EXISTS, cut_env_def, state_rel_def, set_var_def]
      \\ gvs [SF DNF_ss, lookup_insert, lookup_inter_alt]
      \\ gvs [SUBSET_DEF, domain_lookup] \\ rw []
      \\ ntac 2 (first_x_assum drule_all \\ rw []))

    \\ ‘t1.code = s.code ∧ t1.clock = s.clock’
      by gvs [state_rel_def] \\ gvs []
    \\ Cases_on ‘find_code (SOME loc) [x; v'] s.code’
    \\ gvs []
    \\ Cases_on ‘x'’ \\ gvs []
    \\ rename1 ‘find_code _ _ _ = SOME (args1,prog)’
    \\ Cases_on ‘cut_env names s.locals’ \\ fs []
    \\ fs [cut_env_def] \\ reverse (srw_tac [] [])
    >- (
      pop_assum mp_tac \\ fs []
      \\ fs [SUBSET_DEF,domain_list_insert,domain_inter,
             domain_delete,state_rel_def]
      \\ rpt strip_tac \\ imp_res_tac get_vars_IMP_domain
      \\ fs [domain_lookup] \\ metis_tac [])
    \\ Cases_on ‘s.clock = 0’ \\ gvs []
    >- (gvs [state_rel_def, call_env_def, push_env_def, dec_clock_def,
            flush_state_def])
    \\ qabbrev_tac `t5 = call_env args1 (push_env
             ((inter t1.locals (inter names (delete v l2)))) F (dec_clock t1))`
    \\ qabbrev_tac `t4 =
         call_env args1 (push_env ((inter s.locals names)) F (dec_clock s))`
    \\ ‘t5 = t4 with stack := t5.stack’ by
     (unabbrev_all_tac
      \\ fs [call_env_def,push_env_def,dec_clock_def,state_rel_def,
             state_component_equality])
    \\ ‘LENGTH t4.stack = LENGTH t5.stack’ by
     (unabbrev_all_tac \\ fs [call_env_def, push_env_def, dec_clock_def]
      \\ fs [state_rel_def])
    \\ qspecl_then [‘prog’,‘t4’] mp_tac evaluate_stack_swap
    \\ Cases_on ‘evaluate (prog,t4)’ \\ fs []
    \\ rename1 ‘evaluate (prog,t4) = (res1,u1)’
    \\ Cases_on ‘res1’ \\ fs []
    \\ rename1 ‘evaluate (prog,t4) = (SOME res2,u1)’
    \\ Cases_on ‘res2’ \\ fs []
    >- (
      rpt strip_tac
      \\ first_x_assum (qspec_then ‘t5.stack’ mp_tac) \\ simp []
      \\ qpat_x_assum ‘t5 = _’ (fn th => rewrite_tac [GSYM th]) \\ strip_tac
      \\ simp []
      \\ Cases_on ‘LENGTH a = 1’ \\ gvs []
      \\ unabbrev_all_tac
      \\ gvs [pop_env_def, call_env_def, push_env_def, dec_clock_def, set_var_def,
              state_rel_def]
      \\ rw [lookup_insert, lookup_inter_alt, domain_inter, domain_delete])
    \\ Cases_on ‘e’ \\ fs []
    >- (
      Cases_on ‘a’ \\ fs []
      \\ rpt strip_tac
      \\ ‘s.handler = t1.handler ∧ LENGTH s.stack = LENGTH t1.stack’ by
        (qpat_x_assum ‘state_rel s t1 _’ mp_tac \\ simp [state_rel_def])
      \\ unabbrev_all_tac
      \\ gvs [call_env_def, push_env_def, dec_clock_def, jump_exc_push_Env,
              jump_exc_with_const]
      \\ qpat_x_assum ‘jump_exc _ = SOME s2'’ mp_tac
      \\ simp [Once jump_exc_def, AllCaseEqs()] \\ strip_tac \\ gvs []
      \\ rename1 ‘LASTN _ s.stack = Exc se sn::sxs’
      \\ qpat_x_assum ‘∀s3. SOME s3 = jump_exc s ⇒ _’
           (qspec_then ‘s with <|locals := se; stack := sxs; handler := sn|>’ mp_tac)
      \\ impl_tac >- simp [jump_exc_def]
      \\ simp [Once jump_exc_def, AllCaseEqs()] \\ strip_tac \\ gvs []
      \\ rename1 ‘LASTN _ t1.stack = Exc te tn::txs’
      \\ qpat_x_assum ‘∀xs s7. _’
           (qspecl_then [‘Env (inter t1.locals (inter names (delete v l2)))::t1.stack’,
                         ‘s with <|locals := te; stack := txs; handler := tn;
                                   clock := s.clock − 1|>’] mp_tac)
      \\ impl_tac >- simp [jump_exc_push_Env, jump_exc_def]
      \\ strip_tac \\ simp []
      \\ gvs [state_rel_def]
      \\ qspecl_then [‘prog’,‘s with <|locals := fromList args1;
                        stack := Env (inter s.locals names)::s.stack;
                        clock := s.clock − 1|>’] mp_tac evaluate_stack
      \\ simp [jump_exc_push_Env, jump_exc_def] \\ rw [] \\ simp [])
    \\ Cases_on ‘a’ \\ gvs []
    \\ rpt strip_tac
    \\ first_x_assum (qspec_then ‘t5.stack’ mp_tac) \\ simp []
    \\ qpat_x_assum ‘t5 = _’ (fn th => rewrite_tac [GSYM th])
    \\ simp [state_rel_def]
QED

Resume evaluate_compile[Call]:
  (* Call from here onwards *)
  Cases_on `ret` \\ fs [evaluate_def,compile_def]
  >- suspend "Call_tail"
  (* Call with SOME ret *)
  \\ Cases_on `x` \\ Q.MATCH_ASSUM_RENAME_TAC
       `(d,l1) = compile (Call (SOME (v,names)) dest args handler) js l2`
  \\ Cases_on `handler`
  >- suspend "Call_returning_no_handler"
  >- suspend "Call_returning_with_handler"
QED

Resume evaluate_compile[Call_tail]:
  ‘s.clock = t1.clock ∧ s.code = t1.code’ by fs [state_rel_def]
  \\ Cases_on ‘get_vars args s.locals’ \\ gvs []
  \\ ‘get_vars args t1.locals = get_vars args s.locals’ by
    (irule EVERY_get_vars
     \\ fs [EVERY_MEM,state_rel_def,domain_list_to_num_set])
  \\ gvs []
  \\ Cases_on ‘find_code dest x s.code’ \\ gvs []
  \\ Cases_on ‘x'’ \\ gvs []
  \\ rename1 ‘find_code _ _ _ = SOME (args1,prog)’
  \\ Cases_on ‘handler’ \\ gvs []
  \\ Cases_on ‘s.clock = 0’ \\ gvs []
  >- gvs [state_rel_def, flush_state_def]
  \\ Cases_on ‘evaluate (prog,call_env args1 (dec_clock s))’
  \\ rename1 ‘evaluate (prog,call_env args1 (dec_clock s)) = (res1,u2)’
  \\ Cases_on ‘res1’ \\ gvs []
  \\ rename1 ‘evaluate (prog,_) = (SOME res2,s4)’
  \\ ‘res = SOME res2 ∧ s4 = s2 ∧ ∀k vs. res2 ≠ Rerr (Rraise (ExitTo k vs))’
        by (every_case_tac \\ gvs [])
  \\ qpat_x_assum ‘(res,s2) = _’ kall_tac
  \\ gvs []
  \\ qspecl_then [‘prog’,‘call_env args1 (dec_clock s)’] mp_tac
                 evaluate_stack_swap
  \\ fs []
  \\ ‘call_env args1 (dec_clock t1) = call_env args1 (dec_clock s)
        with <| stack := t1.stack |>’
    by fs [call_env_def, dec_clock_def, state_rel_def,
           state_component_equality]
  \\ Cases_on ‘res2’ \\ fs []
  >- (
    fs [call_env_def,dec_clock_def] \\ rpt strip_tac
    \\ ‘LENGTH s.stack = LENGTH t1.stack’ by fs [state_rel_def]
    \\ first_x_assum $ qspec_then ‘t1.stack’ mp_tac \\ fs []
    \\ strip_tac
    \\ fs [state_rel_def])
  \\ Cases_on ‘e’ \\ fs []
  >- (
    Cases_on ‘a’ \\ fs []
    \\ rpt strip_tac
    \\ pop_assum $ qspec_then ‘t1.stack’ mp_tac
    \\ qpat_x_assum ‘!x.bbb’ (mp_tac o GSYM)
    \\ rename1
         ‘jump_exc (call_env args1 (dec_clock s)) = SOME s3’
    \\ qpat_x_assum ‘jump_exc (call_env args1 (dec_clock s)) = SOME s3’
          (mp_tac o GSYM)
    \\ simp [call_env_def, dec_clock_def, Once jump_exc_def, LET_THM]
    \\ ntac 2 CASE_TAC \\ strip_tac
    \\ pop_assum (fn th => full_simp_tac std_ss [GSYM th])
    \\ asm_simp_tac (srw_ss()) [Once jump_exc_def]
    \\ simp [Once jump_exc_def]
    \\ strip_tac
    \\ ‘s.handler = t1.handler ∧ LENGTH s.stack = LENGTH t1.stack’ by
      (qpat_x_assum ‘state_rel s t1 _’ mp_tac \\ simp [state_rel_def])
    \\ Cases_on ‘LASTN (t1.handler + 1) t1.stack’ \\ gvs []
    \\ rename1 ‘LASTN _ t1.stack = fr::rest’
    \\ Cases_on ‘fr’ \\ gvs []
    \\ rename1 ‘LASTN _ t1.stack = Exc env1 h1::rest’
    \\ disch_then (qspec_then ‘s with <|locals := env1; stack := rest;
                                 handler := h1; clock := s.clock − 1|>’ mp_tac)
    \\ impl_tac >- simp [jump_exc_def]
    \\ strip_tac \\ simp []
    \\ gvs [state_rel_def]
    \\ qspecl_then [‘prog’,‘call_env args1 (dec_clock s)’] mp_tac evaluate_stack
    \\ simp [jump_exc_def, call_env_def, dec_clock_def])
  \\ Cases_on ‘a’ \\ fs []
  \\ fs [call_env_def,dec_clock_def] \\ rpt strip_tac
  \\ ‘LENGTH s.stack = LENGTH t1.stack’ by fs [state_rel_def]
  \\ first_x_assum $ qspec_then ‘t1.stack’ mp_tac \\ fs []
  \\ rw [state_rel_def]
QED

Resume evaluate_compile[Call_returning_no_handler]:
  fs [compile_def,LET_DEF,evaluate_def]
  \\ `t1.clock = s.clock /\ t1.code = s.code` by fs [state_rel_def]
  \\ Cases_on `get_vars args s.locals` \\ fs []
  \\ IMP_RES_TAC state_rel_IMP_get_vars \\ fs []
  \\ Cases_on `find_code dest x s.code` \\ fs []
  \\ Cases_on `x'` \\ fs []
  \\ rename1 ‘find_code _ _ _ = SOME (args1,prog)’
  \\ Cases_on `cut_env names s.locals` \\ fs []
  \\ fs [cut_env_def] \\ reverse (SRW_TAC [] []) >- (POP_ASSUM MP_TAC \\ fs []
    \\ fs [SUBSET_DEF,domain_list_insert,domain_inter,
           domain_delete,domain_list_delete,state_rel_def]
    \\ REPEAT STRIP_TAC \\ IMP_RES_TAC get_vars_IMP_domain
    \\ fs [domain_lookup] \\ METIS_TAC [])
  \\ Cases_on ‘ALL_DISTINCT v’ \\ gvs []
  \\ Cases_on ‘s.clock = 0’ \\ gvs []
  >- gvs [state_rel_def, call_env_def, push_env_def, dec_clock_def]
  \\ qabbrev_tac `t5 = call_env args1 (push_env
           ((inter t1.locals (inter names (list_delete v l2)))) F (dec_clock t1))`
  \\ qabbrev_tac `t4 =
       call_env args1 (push_env ((inter s.locals names)) F (dec_clock s))`
  \\ ‘t5 = t4 with stack := t5.stack’ by
   (unabbrev_all_tac
    \\ fs [call_env_def,push_env_def,dec_clock_def,state_rel_def,
           state_component_equality])
  \\ ‘LENGTH t4.stack = LENGTH t5.stack’ by
   (unabbrev_all_tac \\ fs [call_env_def, push_env_def, dec_clock_def]
    \\ fs [state_rel_def])
  \\ qspecl_then [‘prog’,‘t4’] mp_tac evaluate_stack_swap
  \\ Cases_on ‘evaluate (prog,t4)’ \\ fs []
  \\ rename1 ‘evaluate (prog,t4) = (res1,u1)’
  \\ Cases_on ‘res1’ \\ fs []
  \\ rename1 ‘evaluate (prog,t4) = (SOME res2,u1)’
  \\ Cases_on ‘res2’ \\ fs []
  >- (
    rpt strip_tac
    \\ first_x_assum (qspec_then ‘t5.stack’ mp_tac) \\ simp []
    \\ qpat_x_assum ‘t5 = _’ (fn th => rewrite_tac [GSYM th]) \\ strip_tac
    \\ simp []
    \\ Cases_on ‘LENGTH a = LENGTH v’ \\ gvs []
    \\ unabbrev_all_tac
    \\ gvs [pop_env_def, call_env_def, push_env_def, dec_clock_def, set_vars_def,
            state_rel_def]
    \\ qx_gen_tac ‘z’ \\ strip_tac
    \\ simp [lookup_union, lookup_fromAList]
    \\ Cases_on ‘ALOOKUP (ZIP (v,a)) z’ \\ fs []
    \\ ‘¬MEM z v’ by
      (‘MAP FST (ZIP (v,a)) = v’ by metis_tac [MAP_ZIP] \\ fs [ALOOKUP_NONE])
    \\ simp [lookup_inter_alt, domain_inter, domain_list_delete]
    \\ rw []
    \\ qpat_x_assum ‘∀x. _ ∈ domain (list_insert _ _) ⇒ _’ irule
    \\ simp [domain_list_insert, domain_inter, domain_list_delete])
  \\ Cases_on ‘e’ \\ fs []
  >- (
    Cases_on ‘a’ \\ fs []
    \\ strip_tac
    \\ ‘s.handler = t1.handler ∧ LENGTH s.stack = LENGTH t1.stack’ by
      (qpat_x_assum ‘state_rel s t1 _’ mp_tac \\ simp [state_rel_def])
    \\ unabbrev_all_tac
    \\ gvs [call_env_def, push_env_def, dec_clock_def, jump_exc_push_Env,
            jump_exc_with_const]
    \\ qpat_x_assum ‘jump_exc _ = SOME s2'’ mp_tac
    \\ simp [Once jump_exc_def, AllCaseEqs()] \\ strip_tac \\ gvs []
    \\ rename1 ‘LASTN _ s.stack = Exc se sn::sxs’
    \\ qpat_x_assum ‘∀s3. SOME s3 = jump_exc s ⇒ _’
         (qspec_then ‘s with <|locals := se; stack := sxs; handler := sn|>’ mp_tac)
    \\ impl_tac >- simp [jump_exc_def]
    \\ simp [Once jump_exc_def, AllCaseEqs()] \\ strip_tac \\ gvs []
    \\ rename1 ‘LASTN _ t1.stack = Exc te tn::txs’
    \\ qpat_x_assum ‘∀xs s7. _’
         (qspecl_then [‘Env (inter t1.locals (inter names (list_delete v l2)))::t1.stack’,
                       ‘s with <|locals := te; stack := txs; handler := tn;
                                 clock := s.clock − 1|>’] mp_tac)
    \\ impl_tac >- simp [jump_exc_push_Env, jump_exc_def]
    \\ strip_tac \\ simp []
    \\ gvs [state_rel_def]
    \\ qspecl_then [‘prog’,‘s with <|locals := fromList args1;
                      stack := Env (inter s.locals names)::s.stack;
                      clock := s.clock − 1|>’] mp_tac evaluate_stack
    \\ simp [jump_exc_push_Env, jump_exc_def] \\ rw [] \\ simp [])
  \\ Cases_on ‘a’ \\ gvs []
  \\ rpt strip_tac
  \\ first_x_assum (qspec_then ‘t5.stack’ mp_tac) \\ simp []
  \\ qpat_x_assum ‘t5 = _’ (fn th => rewrite_tac [GSYM th])
  \\ simp [state_rel_def]
QED

Resume evaluate_compile[Call_returning_with_handler]:
  `?var handle. x = (var,handle)` by METIS_TAC [PAIR]
  \\ POP_ASSUM (fn th => fs [th])
  \\ `?d6 l6. compile handle js l2 = (d6,l6)` by METIS_TAC [PAIR]
  \\ fs [compile_def,LET_DEF,evaluate_def]
  \\ `t1.clock = s.clock /\ t1.code = s.code` by fs [state_rel_def]
  \\ Cases_on `get_vars args s.locals` \\ fs []
  \\ IMP_RES_TAC state_rel_IMP_get_vars \\ fs []
  \\ Cases_on `find_code dest x s.code` \\ fs []
  \\ Cases_on `x'` \\ fs []
  \\ rename1 ‘find_code _ _ _ = SOME (args1,prog)’
  \\ Cases_on `cut_env names s.locals` \\ fs []
  \\ fs [cut_env_def] \\ reverse (SRW_TAC [] []) >- (POP_ASSUM MP_TAC \\ fs []
    \\ fs [SUBSET_DEF,domain_list_insert,domain_inter,
           domain_delete,domain_list_delete,state_rel_def]
    \\ REPEAT STRIP_TAC \\ IMP_RES_TAC get_vars_IMP_domain
    \\ fs [domain_lookup] \\ METIS_TAC [])
  \\ Cases_on ‘ALL_DISTINCT v’ \\ gvs []
  \\ Cases_on ‘s.clock = 0’ \\ gvs []
  >- gvs [state_rel_def, call_env_def, push_env_def, dec_clock_def]
  \\ qabbrev_tac `t5 = call_env args1 (push_env
           ((inter t1.locals (inter names
              (union (list_delete v l2) (delete var l6))))) T (dec_clock t1))`
  \\ qabbrev_tac `t4 =
       call_env args1 (push_env ((inter s.locals names)) T (dec_clock s))`
  \\ ‘t5 = t4 with stack := t5.stack’ by
   (unabbrev_all_tac
    \\ fs [call_env_def,push_env_def,dec_clock_def,state_rel_def,
           state_component_equality])
  \\ ‘LENGTH t4.stack = LENGTH t5.stack’ by
   (unabbrev_all_tac \\ fs [call_env_def, push_env_def, dec_clock_def]
    \\ fs [state_rel_def])
  \\ qspecl_then [‘prog’,‘t4’] mp_tac evaluate_stack_swap
  \\ Cases_on ‘evaluate (prog,t4)’ \\ fs []
  \\ rename1 ‘evaluate (prog,t4) = (res1,u1)’
  \\ Cases_on ‘res1’ \\ fs []
  \\ rename1 ‘evaluate (prog,t4) = (SOME res2,u1)’
  \\ Cases_on ‘res2’ \\ fs []
  >- (
    rpt strip_tac
    \\ first_x_assum (qspec_then ‘t5.stack’ mp_tac) \\ simp []
    \\ qpat_x_assum ‘t5 = _’ (fn th => rewrite_tac [GSYM th]) \\ strip_tac
    \\ simp []
    \\ Cases_on ‘LENGTH a = LENGTH v’ \\ gvs []
    \\ unabbrev_all_tac
    \\ gvs [pop_env_def, call_env_def, push_env_def, dec_clock_def, set_vars_def,
            state_rel_def]
    \\ qx_gen_tac ‘z’ \\ strip_tac
    \\ simp [lookup_union, lookup_fromAList]
    \\ Cases_on ‘ALOOKUP (ZIP (v,a)) z’ \\ fs []
    \\ ‘¬MEM z v’ by
      (‘MAP FST (ZIP (v,a)) = v’ by metis_tac [MAP_ZIP] \\ fs [ALOOKUP_NONE])
    \\ simp [lookup_inter_alt, domain_inter, domain_list_delete, domain_union]
    \\ rw []
    \\ qpat_x_assum ‘∀x. _ ∈ domain (list_insert _ _) ⇒ _’ irule
    \\ simp [domain_list_insert, domain_inter, domain_list_delete, domain_union])
  \\ Cases_on ‘e’ \\ fs []
  >- (
    namedCases_on ‘a’ ["w", "k ws"] \\ fs []
    \\ strip_tac
    \\ ‘s.handler = t1.handler ∧ LENGTH s.stack = LENGTH t1.stack’ by
      (qpat_x_assum ‘state_rel s t1 _’ mp_tac \\ simp [state_rel_def])
    \\ qabbrev_tac ‘tenv = inter t1.locals
                    (inter names (union (list_delete v l2) (delete var l6)))’
    \\ qpat_x_assum ‘∀xs s7. _’
         (qspecl_then [‘t5.stack’, ‘t5 with <|locals := tenv; stack := t1.stack;
                                              handler := t1.handler|>’] mp_tac)
    \\ impl_tac
    >- (qpat_x_assum ‘t5 = _’ (fn th => rewrite_tac [GSYM th])
        \\ unabbrev_all_tac
        \\ simp [call_env_def, push_env_def, dec_clock_def, jump_exc_def,
                 LASTN_LEMMA])
    \\ qpat_x_assum ‘t5 = _’ (fn th => rewrite_tac [GSYM th])
    \\ strip_tac \\ simp []
    \\ ‘u1.locals = inter s.locals names ∧ u1.stack = s.stack ∧
        u1.handler = s.handler’ by
      (qpat_x_assum ‘jump_exc t4 = _’ mp_tac
       \\ simp_tac (srw_ss()) [Abbr ‘t4’, call_env_def, push_env_def,
                               dec_clock_def, jump_exc_def, LASTN_LEMMA]
       \\ rw [] \\ gvs [])
    \\ qpat_x_assum ‘∀res' s2'' js' l2' t1' l1' d'. _’
         (qspecl_then [‘res’,‘s2’,‘js’,‘l2’,
                       ‘set_var var w (u1 with <|locals := tenv; stack := t1.stack;
                                                 handler := t1.handler|>)’,
                       ‘l6’,‘d6’] mp_tac)
    \\ impl_tac
    >- (
      rpt conj_tac \\ simp []
      >- (
        qpat_x_assum ‘state_rel s t1 _’ mp_tac
        \\ simp [state_rel_def, set_var_def, lookup_insert, Abbr ‘tenv’,
                 lookup_inter_alt, domain_inter, domain_union, domain_delete,
                 domain_list_delete, domain_list_insert]
        \\ rw [] \\ gvs [lookup_inter_alt])
      \\ rpt strip_tac
      \\ ‘jump_exc (set_var var w u1) =
          OPTION_MAP (λx. set_var var w u1 with <| locals := x.locals;
                        stack := x.stack; handler := x.handler |>) (jump_exc s)’ by
        (irule jump_exc_cong \\ simp [set_var_def])
      \\ ‘jump_exc (set_var var w (u1 with <|locals := tenv; stack := t1.stack;
                                              handler := t1.handler|>)) =
          OPTION_MAP (λx. set_var var w (u1 with <|locals := tenv; stack := t1.stack;
                                              handler := t1.handler|>) with
                        <| locals := x.locals; stack := x.stack;
                           handler := x.handler |>) (jump_exc t1)’ by
        (irule jump_exc_cong \\ simp [set_var_def])
      \\ Cases_on ‘jump_exc s’ \\ gvs []
      \\ qpat_x_assum ‘SOME t3 = _’ (assume_tac o GSYM)
      \\ gvs [state_rel_def, set_var_def])
    \\ strip_tac \\ qexists_tac ‘t2’ \\ simp [])
  \\ Cases_on ‘a’ \\ gvs []
  \\ rpt strip_tac
  \\ first_x_assum (qspec_then ‘t5.stack’ mp_tac) \\ simp []
  \\ qpat_x_assum ‘t5 = _’ (fn th => rewrite_tac [GSYM th])
  \\ simp [state_rel_def]
QED

Resume evaluate_compile[Exit]:
  gvs [evaluate_def,compile_def]
QED

Resume evaluate_compile[Join]:
  fs [evaluate_def,compile_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ rename1 `compile c2 js _ = (d2,m2)`
  \\ rename1 `compile c1 _ _ = (d1,m1)`
  \\ Cases_on `cut_env names0 s.locals` \\ gvs []
  \\ rename1 `cut_env names0 s.locals = SOME env0`
  \\ drule_all state_rel_cut_env \\ strip_tac \\ fs []
  \\ Cases_on `evaluate (c1,s with locals := env0)`
  \\ rename1 `evaluate (c1,_) = (res1,s1)`
  \\ `res1 <> SOME (Rerr (Rabort Rtype_error))` by (strip_tac \\ gvs [])
  \\ first_x_assum
       (qspecl_then [`res1`,`s1`,`inter names1 m2::js`,`inter names2 l2`,
          `t1 with locals := inter t1.locals (inter names0 m1)`] mp_tac)
  \\ simp [jump_exc_with_locals]
  \\ disch_then (qx_choose_then `t2` strip_assume_tac)
  \\ qpat_x_assum `_ = evaluate (d1,_)` (assume_tac o GSYM) \\ simp [evaluate_def]
  \\ Cases_on `res1` \\ fs []
  >- (
    Cases_on `cut_env names2 s1.locals` \\ gvs []
    \\ qspecl_then [`s1`,`t2`,`names2`,`l2`] mp_tac state_rel_cut_env
    \\ simp [] \\ strip_tac \\ simp []
    \\ fs [state_rel_def,domain_inter])
  \\ rename1 `evaluate (c1,_) = (SOME res3,s1)`
  \\ reverse (Cases_on `?k vs. res3 = Rerr (Rraise (ExitTo k vs))`)
  >- (every_case_tac \\ gvs [])
  \\ gvs []
  \\ Cases_on `k <> 0`
  >- gvs [LLOOKUP_def]
  \\ gvs [LLOOKUP_def]
  \\ Cases_on `cut_env names1 s1.locals` \\ gvs []
  \\ rename1 `cut_env names1 s1.locals = SOME env1`
  \\ qspecl_then [`s1`,`t2`,`names1`,`m2`] mp_tac state_rel_cut_env
  \\ simp [] \\ strip_tac \\ simp []
  \\ Cases_on `evaluate (c2,s1 with locals := env1)`
  \\ rename1 `evaluate (c2,_) = (res2,s3)`
  \\ `res2 <> SOME (Rerr (Rabort Rtype_error))` by (strip_tac \\ gvs [])
  \\ first_x_assum
       (qspecl_then [`res2`,`s3`,`js`,`inter names2 l2`,
          `t2 with locals := inter t2.locals (inter names1 m2)`] mp_tac)
  \\ simp [jump_exc_with_locals]
  \\ impl_tac
  >- (
    match_mp_tac (GEN_ALL jump_exc_LIFT)
    \\ qexistsl_tac [`t1`,`s`,`inter names1 m2`]
    \\ imp_res_tac evaluate_ExitTo_stack \\ fs [])
  \\ disch_then (qx_choose_then `t3` strip_assume_tac)
  \\ qpat_x_assum `_ = evaluate (d2,_)` (assume_tac o GSYM) \\ simp []
  \\ reverse (Cases_on `res2`) \\ fs []
  \\ Cases_on `cut_env names2 s3.locals` \\ gvs []
  \\ qspecl_then [`s3`,`t3`,`names2`,`l2`] mp_tac state_rel_cut_env
  \\ simp [] \\ strip_tac \\ simp []
  \\ fs [state_rel_def,domain_inter]
QED

Finalise evaluate_compile;


Theorem compile_correct:
   !c s. FST (evaluate (c,s)) <> SOME (Rerr(Rabort Rtype_error)) /\
         FST (evaluate (c,s)) <> NONE /\
         (!k vs. FST (evaluate (c,s)) <> SOME (Rerr(Rraise (ExitTo k vs)))) ==>
           evaluate (FST (compile c [] LN),s) = evaluate (c,s)
Proof
  REPEAT STRIP_TAC
  \\ (evaluate_compile |> ONCE_REWRITE_RULE [SPLIT_PAIR]
       |> SIMP_RULE std_ss [] |> Q.SPECL [`c`,`s`,`[]`,`LN`,`s`]
       |> SIMP_RULE std_ss [state_rel_ID] |> MP_TAC)
  \\ fs [] \\ REPEAT STRIP_TAC
  \\ Cases_on `evaluate (c,s)` \\ fs []
  \\ Cases_on `evaluate (FST (compile c [] LN),s)` \\ fs []
  \\ SRW_TAC [] [] \\ Cases_on `q` \\ fs []
  \\ IMP_RES_TAC evaluate_locals_LN
  \\ fs [state_rel_def,state_component_equality]
  \\ (Q.ISPECL_THEN [`c`,`s`] mp_tac evaluate_stack)
  \\ (Q.ISPECL_THEN [`FST (compile c [] LN)`,`s`]mp_tac evaluate_stack)
  \\ fs [] \\ Cases_on `x` \\ fs []
  \\ Cases_on`e`>>fs[] \\ Cases_on`a`>>gvs[]
  \\ REPEAT STRIP_TAC \\ fs [] \\ SRW_TAC [] [] \\ fs []
QED

Theorem get_code_labels_compile:
   ∀x js y. get_code_labels (FST (compile x js y)) ⊆ get_code_labels x
Proof
  recInduct data_liveTheory.compile_ind
  \\ rw[data_liveTheory.compile_def]
  \\ rpt(pairarg_tac \\ fs[])
  \\ fs[SUBSET_DEF]
QED

