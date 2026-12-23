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

Theorem do_stack_arch_width[simp,local]:
  (do_stack op args s).arch_width = s.arch_width
Proof
  simp [do_stack_def]
QED

Definition state_rel_def:
  state_rel (s1:('a,'ffi) dataSem$state) (t1:('a,'ffi) dataSem$state) (live:num_set) <=>
    s1.code = t1.code /\ s1.clock = t1.clock /\ s1.space = t1.space /\
    s1.arch_width = t1.arch_width /\
    s1.ffi = t1.ffi /\ s1.refs = t1.refs /\ s1.global = t1.global /\
    s1.handler = t1.handler /\ (LENGTH s1.stack = LENGTH t1.stack) /\
    s1.compile = t1.compile /\ s1.compile_oracle = t1.compile_oracle /\
    s1.tstamps = t1.tstamps /\
    s1.limits  = t1.limits /\
    s1.stack_frame_sizes  = t1.stack_frame_sizes /\
    s1.ptr_eq_oracle = t1.ptr_eq_oracle /\
    (* s1.safe_for_space = t1.safe_for_space /\ *) (* ASK: Probably don't need it *)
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

fun cases_on_op q = Cases_on q >|
  map (MAP_EVERY Cases_on) [[], [], [], [], [`b`], [`g`], [`m`], [], [`t`]];

Theorem state_rel_IMP_do_app_aux[local]:
  (do_app_aux op args s1 = Rval (v,s2)) /\
    state_rel s1 t1 anything ==>
    (s1.handler = s2.handler) /\ (s1.stack = s2.stack) /\
    (∃safe peak smx lss.
       do_app_aux op args t1 =
         Rval (v,s2 with <| locals := t1.locals ;
                            locals_size := lss ;
                            stack := t1.stack ;
                            stack_max := smx ;
                            handler := t1.handler ;
                            safe_for_space := safe ;
                            peak_heap_length := peak ;
                            |>))
Proof
  STRIP_TAC
  \\ cases_on_op `op` \\ TRY (rename [‘EqualConst cc’] \\ Cases_on ‘cc’)
  \\ fs [do_app_aux_def,do_space_def,with_fresh_ts_def,state_rel_def,check_lim_def]
  \\ fs [state_rel_def,consume_space_def,case_eq_thms,do_install_def,UNCURRY]
  \\ ASM_SIMP_TAC (srw_ss()) [dataSemTheory.state_component_equality]
  \\ SRW_TAC [] [] \\ fs[]
  \\ gvs [AllCaseEqs()]
  \\ ASM_SIMP_TAC (srw_ss()) [dataSemTheory.state_component_equality]
QED

Theorem state_rel_IMP_do_app[local]:
  (do_app op args s1 = Rval (v,s2)) /\
    state_rel s1 t1 anything ==>
    (s1.handler = s2.handler) /\ (s1.stack = s2.stack) /\
    (∃safe peak smx lss. do_app op args t1 = Rval (v,s2 with <| locals := t1.locals ;
                                                   locals_size := lss ;
                                                   stack := t1.stack ;
                                                   stack_max := smx ;
                                                   handler := t1.handler ;
                                                   safe_for_space := safe ;
                                                   peak_heap_length := peak|>))
Proof
  STRIP_TAC
  \\ IMP_RES_TAC do_app_const
  \\ fs [do_app_def, do_space_def, do_install_def
        , state_rel_def, consume_space_def
        , UNCURRY, case_eq_thms]
 \\ ASM_SIMP_TAC (srw_ss()) [dataSemTheory.state_component_equality]
 >- (rveq \\ fs [] \\ rfs [])
 \\ qmatch_goalsub_abbrev_tac `do_app_aux op args t1'`
 \\ TRY (qpat_x_assum `_ = s1'` (ASSUME_TAC o GSYM))
 \\ `state_rel s1' t1' anything` by (UNABBREV_ALL_TAC \\ fs [state_rel_def])
 \\ drule_then (qspecl_then [`t1'`,`anything`] mp_tac) state_rel_IMP_do_app_aux
 \\ fs [state_rel_def] \\ rfs [] \\ rveq
 \\ fs [Abbr `t1'`]
QED

Theorem state_rel_IMP_do_app_aux_err[local]:
  (do_app_aux op args s1 = Rerr e) /\ state_rel s1 t1 anything ==>
    (do_app_aux op args t1 = Rerr e)
Proof
  STRIP_TAC
  \\ cases_on_op `op` \\ TRY (rename [‘EqualConst cc’] \\ Cases_on ‘cc’)
  \\ fs [do_app_aux_def,do_space_def,with_fresh_ts_def]
  \\ fs [state_rel_def,consume_space_def,case_eq_thms,do_install_def,UNCURRY]
  \\ ASM_SIMP_TAC (srw_ss()) [dataSemTheory.state_component_equality]
  \\ SRW_TAC [] [] \\ fs[]
  \\ gvs [AllCaseEqs()]
  \\ ASM_SIMP_TAC (srw_ss()) [dataSemTheory.state_component_equality]
QED

Theorem state_rel_IMP_do_app_err[local]:
  (do_app op args s1 = Rerr e) /\ state_rel s1 t1 anything ==>
    (do_app op args t1 = Rerr e)
Proof
  STRIP_TAC
  \\ fs [do_app_def,do_space_def]
  \\ fs [state_rel_def,consume_space_def,case_eq_thms,do_install_def,UNCURRY]
  \\ TRY (rveq \\ fs [] \\ rfs [] \\ NO_TAC)
  \\ qmatch_goalsub_abbrev_tac `do_app_aux op args t1'`
  \\ TRY (qpat_x_assum `_ = s1'` (ASSUME_TAC o GSYM))
  \\ `state_rel s1' t1' anything` by (UNABBREV_ALL_TAC \\ fs [state_rel_def])
  \\ drule_then (qspecl_then [`t1'`,`anything`] mp_tac) state_rel_IMP_do_app_aux_err
  \\ fs [state_rel_def] \\ rfs []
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
  dsimp [oneline is_pure_def,AllCasePreds()]
  \\ rpt strip_tac \\ gvs [do_app_def,do_app_aux_def]
  \\ gvs [do_space_def,data_spaceTheory.op_space_req_def,
          do_install_def,UNCURRY,AllCaseEqs()]
QED

Theorem is_pure_do_app_Rval_IMP[local]:
  is_pure op /\ do_app op x s = Rval (q,r)
   ⇒  ∃safe smax. r = s with <| safe_for_space := safe;
                                stack_max := smax |>
Proof
  cases_on_op `op` \\ TRY (rename [‘EqualConst cc’] \\ Cases_on ‘cc’)
  \\ dsimp[oneline is_pure_def,do_app_def,do_app_aux_def,AllCaseEqs(),
    AllCasePreds()]
  \\ simp[do_space_def,dataLangTheory.op_space_reset_def,
          data_spaceTheory.op_space_req_def,
          consume_space_def,do_install_def,UNCURRY,AllCaseEqs()]
  \\ rw[] \\ fs [state_component_equality,is_pure_def
                ,dataLangTheory.op_space_reset_def
                ,data_spaceTheory.op_space_req_def,allowed_op_def
                ,do_stack_def,AllCaseEqs()]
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
  (
      Cases_on ‘get_var src s.locals’ \\ gvs []
      \\ ‘get_var src t1.locals = get_var src s.locals’
        by gvs [state_rel_def, get_var_def] \\ gvs []
      \\ ‘t1.refs = s.refs’ by gvs [state_rel_def] \\ gvs []
      \\ Cases_on ‘dest_thunk x s.refs’ \\ gvs []
      \\ Cases_on ‘t’ \\ gvs []
      >- gvs [state_rel_def, flush_state_def]
      \\ ‘t1.code = s.code ∧ t1.stack_frame_sizes = s.stack_frame_sizes’
        by gvs [state_rel_def] \\ gvs []
      \\ Cases_on ‘find_code (SOME loc) [x; v] s.code s.stack_frame_sizes’
      \\ gvs []
      \\ Cases_on ‘x'’ \\ gvs []
      \\ Cases_on ‘r’ \\ gvs []
      \\ ‘t1.clock = s.clock’ by gvs [state_rel_def] \\ gvs []
      \\ Cases_on ‘s.clock = 0’ \\ gvs []
      >- gvs [state_rel_def, flush_state_def]
      \\ Cases_on ‘evaluate (q',call_env q r' (dec_clock s))’ \\ gvs []
      \\ Cases_on ‘q''’ \\ gvs []
      \\ rename1 ‘evaluate (q',call_env q r' (dec_clock s)) = (SOME res2,s4)’
      \\ ‘res = SOME res2 ∧ s4 = s2 ∧ ∀k vs. res2 ≠ Rerr (Rraise (ExitTo k vs))’
        by (every_case_tac \\ gvs [])
      \\ qpat_x_assum ‘(res,s2) = _’ kall_tac
      \\ gvs []
      \\ qspecl_then [‘q'’,‘call_env q r' (dec_clock s)’] mp_tac
                     evaluate_stack_swap
      \\ fs []
      \\ `∃sm sfs. call_env q r' (dec_clock t1) = call_env q r' (dec_clock s)
            with <| stack := t1.stack; stack_max := sm; safe_for_space := sfs;
                    peak_heap_length := t1.peak_heap_length |>`
        by fs [call_env_def, dec_clock_def, state_rel_def,
               state_component_equality, flush_state_def]
      \\ Cases_on ‘res2’ \\ fs []
      >- (
        fs [call_env_def,dec_clock_def] \\ rpt strip_tac
        \\ ‘LENGTH s.stack = LENGTH t1.stack’ by fs [state_rel_def]
        \\ first_x_assum $ qspec_then ‘t1.stack’ mp_tac \\ fs []
        \\ strip_tac
        \\ drule_all_then (qspecl_then
                             [‘sm’,‘sfs’,‘t1.peak_heap_length’]
                             strip_assume_tac)
             evaluate_smx_safe_peak_swap
        \\ fs [state_rel_def])
      \\ Cases_on ‘e’ \\ fs []
      >- (
        Cases_on ‘a’ \\ fs []
        \\ rpt strip_tac
        \\ pop_assum $ qspec_then ‘t1.stack’ mp_tac
        \\ qpat_x_assum ‘!x.bbb’ (mp_tac o GSYM)
        \\ rename1
             ‘jump_exc (call_env q r' (dec_clock s)) = SOME s3’
        \\ qpat_x_assum ‘jump_exc (call_env q r' (dec_clock s)) = SOME s3’
              (mp_tac o GSYM)
        \\ simp [call_env_def, dec_clock_def, Once jump_exc_def, LET_THM]
        \\ ntac 2 CASE_TAC \\ strip_tac
        \\ pop_assum (fn th => full_simp_tac std_ss [GSYM th])
        \\ asm_simp_tac (srw_ss()) [Once jump_exc_def]
        \\ simp [Once jump_exc_def]
        \\ ntac 2 CASE_TAC \\ fs [] \\ strip_tac
        \\ `s.handler = t1.handler /\
            LENGTH s.stack = LENGTH t1.stack` by fs [state_rel_def]
        \\ asm_simp_tac (srw_ss()) [Once jump_exc_def]
        \\ rpt strip_tac \\ fs []
        \\ drule_all_then (qspecl_then
                             [‘sm’,‘sfs’,‘t1.peak_heap_length’]
                             strip_assume_tac)
             evaluate_smx_safe_peak_swap
        \\ fs[state_rel_def])
      \\ Cases_on ‘a’ \\ fs []
      \\ (
        fs [call_env_def,dec_clock_def] \\ rpt strip_tac
        \\ ‘LENGTH s.stack = LENGTH t1.stack’ by fs [state_rel_def]
        \\ first_x_assum $ qspec_then ‘t1.stack’ mp_tac \\ fs []
        \\ rw [state_rel_def]
        \\ drule_all_then (qspecl_then
                             [‘sm’,‘sfs’,‘t1.peak_heap_length’]
                             strip_assume_tac)
            evaluate_smx_safe_peak_swap
        \\ fs[state_rel_def]))
QED

Resume evaluate_compile[Force_SOME]:
  (Cases_on ‘x’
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

    \\ ‘t1.code = s.code ∧ t1.stack_frame_sizes = s.stack_frame_sizes ∧
        t1.clock = s.clock’
      by gvs [state_rel_def] \\ gvs []
    \\ Cases_on ‘find_code (SOME loc) [x; v'] s.code s.stack_frame_sizes’
    \\ gvs []
    \\ Cases_on ‘x'’ \\ gvs []
    \\ Cases_on ‘r’ \\ gvs []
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

    \\ qabbrev_tac `t5 = call_env q r' (push_env
             ((inter t1.locals (inter names (delete v l2)))) F (dec_clock t1))`
    \\ `?sfsp smax lss. (call_env q r' (push_env ((inter s.locals names)) F
                                                 (dec_clock s))
          with <| locals_size := lss;
                  safe_for_space := sfsp;
                  peak_heap_length := t5.peak_heap_length;
                  stack := t5.stack;
                  stack_max := smax |>) = t5` by
     (unabbrev_all_tac
      \\ fs [call_env_def,push_env_def,dec_clock_def,state_rel_def,
             state_component_equality]) \\ fs []
    \\ qabbrev_tac `t4 =
         call_env q r' (push_env ((inter s.locals names)) F (dec_clock s))`
    \\ ‘LENGTH t4.stack = LENGTH t5.stack’ by
     (unabbrev_all_tac \\ fs [call_env_def, push_env_def, dec_clock_def]
      \\ fs [state_rel_def])
    \\ qspecl_then [‘q'’,‘t4’] mp_tac evaluate_stack_swap
    \\ Cases_on ‘evaluate (q',t4)’ \\ fs []
    \\ Cases_on ‘q''’ \\ fs [] \\ Cases_on ‘x'’ \\ fs []
    >- (
      rpt strip_tac
      \\ first_x_assum $ qspec_then ‘t5.stack’ mp_tac \\ fs []
      \\ rpt strip_tac \\ fs []
      \\ Cases_on `LENGTH a = 1` \\ gvs []
      \\ simp [pop_env_def]
      \\ unabbrev_all_tac \\ fs [call_env_def, push_env_def]
      \\ fs [pop_env_def] \\ fs [state_rel_def, set_var_def]
      \\ qmatch_asmsub_abbrev_tac  ‘evaluate (q',p) = (SOME _, ss)’
      \\ qmatch_goalsub_abbrev_tac ‘evaluate (q', ss')’
      \\ drule_all_then (qspecl_then [‘ss'.stack_max’
                                     ,‘ss'.safe_for_space’
                                     ,‘ss'.peak_heap_length’] assume_tac)
                        evaluate_smx_safe_peak_swap
      \\ fs []
      \\ `ss' = p with <| stack_max := ss'.stack_max;
                          safe_for_space := ss'.safe_for_space;
                          peak_heap_length := ss'.peak_heap_length |>`
         by (unabbrev_all_tac \\ rveq \\ fs [state_component_equality])
      \\ pop_assum (fn t => once_rewrite_tac [t]) \\ fs []
      \\ unabbrev_all_tac
      \\ once_asm_rewrite_tac []
      \\ fs []
      \\ fs [lookup_insert, lookup_inter_alt, domain_list_insert,
             domain_inter, domain_delete] \\ rpt strip_tac)

    \\ Cases_on ‘e’ \\ fs []
    >- (
      Cases_on ‘a’ \\ fs []
      \\ rpt strip_tac
      \\ pop_assum $ qspec_then ‘t5.stack’ mp_tac
      \\ qpat_x_assum ‘!x.bbb’ (mp_tac o GSYM)
      \\ rename1 ‘jump_exc t4 = SOME s3’
      \\ qpat_x_assum ‘jump_exc t4 = SOME s3’ (mp_tac o GSYM)
      \\ unabbrev_all_tac
      \\ simp_tac (srw_ss()) [call_env_def, push_env_def, dec_clock_def,
                              Once jump_exc_def]
      \\ ntac 2 CASE_TAC \\ strip_tac
      \\ ‘s.handler < LENGTH s.stack’ by
       (Cases_on ‘s.handler = LENGTH s.stack’
        \\ fs [LASTN_LEMMA] \\ decide_tac)
      \\ imp_res_tac LASTN_TL \\ fs []
      \\ asm_simp_tac (srw_ss()) [Once jump_exc_def]
      \\ SIMP_TAC std_ss [Once jump_exc_def]
      \\ ntac 2 CASE_TAC \\ fs [] \\ strip_tac
      \\ `s.handler = t1.handler ∧
          LENGTH s.stack = LENGTH t1.stack` by fs [state_rel_def]
      \\ asm_simp_tac (srw_ss()) [Once jump_exc_def]
      \\ ‘t1.handler < LENGTH t1.stack’ by fs []
      \\ imp_res_tac LASTN_TL \\ fs [] \\ rpt strip_tac
      \\ qabbrev_tac `env = Env t1.locals_size
                                 ((inter t1.locals
                                   (inter names (delete v l2))))`
      \\ `t1 with <| locals := fromList q; stack := env::t1.stack;
                     clock := s.clock - 1|> =
          s with <| safe_for_space := t1.safe_for_space;
                    peak_heap_length := t1.peak_heap_length;
                    locals_size := t1.locals_size;
                    stack_max := t1.stack_max;
                    locals := fromList q; stack := env::t1.stack;
                    clock := s.clock - 1|>` by
                fs [state_component_equality, state_rel_def]
      \\ qmatch_asmsub_abbrev_tac  ‘evaluate (q',p) = (SOME _, ss)’
      \\ qmatch_goalsub_abbrev_tac ‘evaluate (q', ss')’
      \\ drule_all_then (qspecl_then [‘ss'.stack_max’
                                     ,‘ss'.safe_for_space’
                                     ,‘ss'.peak_heap_length’] assume_tac)
                        evaluate_smx_safe_peak_swap
      \\ fs []
      \\ `ss' = p with <| stack_max := ss'.stack_max;
                          safe_for_space := ss'.safe_for_space;
                          peak_heap_length := ss'.peak_heap_length |>`
          by (
            unabbrev_all_tac \\ rveq
            \\ fs [state_component_equality, state_rel_def])
      \\ pop_assum (fn t => once_rewrite_tac [t])
      \\ unabbrev_all_tac
      \\ once_asm_rewrite_tac []
      \\ fs []
      \\ rev_full_simp_tac std_ss []
      \\ fs [state_rel_def] \\ srw_tac [] [] \\ fs [])

    \\ Cases_on ‘a’ \\ fs []
    \\ (
      rpt strip_tac
      \\ first_x_assum (qspec_then ‘t5.stack’ mp_tac) \\ fs []
      \\ rpt strip_tac
      \\ qmatch_asmsub_abbrev_tac  ‘evaluate (q',p) = (SOME _, ss)’
      \\ qmatch_goalsub_abbrev_tac ‘evaluate (q', ss')’
      \\ drule_all_then (qspecl_then [‘ss'.stack_max’
                                     ,‘ss'.safe_for_space’
                                     ,‘ss'.peak_heap_length’] assume_tac)
                        evaluate_smx_safe_peak_swap
      \\ fs []
      \\ `ss' = p with <| stack_max := ss'.stack_max;
                          safe_for_space := ss'.safe_for_space;
                          peak_heap_length := ss'.peak_heap_length |>`
          by (unabbrev_all_tac \\ rveq \\ fs [state_component_equality]
             \\ fs [call_env_def,push_env_def])
     \\ pop_assum (fn t => once_rewrite_tac [t])
     \\ unabbrev_all_tac
     \\ once_asm_rewrite_tac []
     \\ fs [state_rel_def]))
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
  (`s.clock = t1.clock /\ s.code = t1.code` by fs [state_rel_def]
    \\ REV_FULL_SIMP_TAC std_ss []
    \\ fs [] \\ Cases_on `get_vars args s.locals` \\ fs []
    \\ `get_vars args t1.locals = get_vars args s.locals` by
     (MATCH_MP_TAC EVERY_get_vars
      \\ fs [EVERY_MEM,state_rel_def,domain_list_to_num_set])
    \\ fs [] \\ REV_FULL_SIMP_TAC std_ss []
    \\ Cases_on `find_code dest x t1.code t1.stack_frame_sizes` \\ fs []
    \\ `t1.stack_frame_sizes = s.stack_frame_sizes` by fs[state_rel_def]
    \\ fs[]
    \\ Cases_on `x'` \\ fs []
    \\ Cases_on `r` \\ fs[]
    \\ Cases_on `handler` \\ fs []
    \\ Q.PAT_X_ASSUM `(res,s2) = xxx` (ASSUME_TAC o GSYM) \\ fs []
    \\ Cases_on `t1.clock = 0`
    THEN1 (fs [call_env_def,state_rel_def,flush_state_def] \\ rw [] \\ rfs[])
    \\ Cases_on `evaluate (q',call_env q r' (dec_clock s))` \\ fs []
    \\ Cases_on `q''` \\ fs [] \\ SRW_TAC [] []
    \\ fs [] \\ Q.MATCH_ASSUM_RENAME_TAC
         `evaluate (q',call_env q r' (dec_clock s)) = (SOME res2,s4)`
    \\ `res = SOME res2 /\ s4 = s2 /\ !k vs. res2 <> Rerr (Rraise (ExitTo k vs))`
      by (every_case_tac \\ gvs [])
    \\ qpat_x_assum `_ = (res,s2)` kall_tac
    \\ gvs []
    \\ Q.ISPECL_THEN [`q'`,`call_env q r' (dec_clock s)`] mp_tac evaluate_stack_swap
    \\ fs[]
    \\ `?sm sfs. call_env q r' (dec_clock t1) =
        call_env q r' (dec_clock s) with <| stack := t1.stack;
                                         stack_max := sm;
                                         safe_for_space := sfs;
                                         peak_heap_length := t1.peak_heap_length |>` by
      fs [call_env_def,dec_clock_def,state_rel_def,state_component_equality,flush_state_def]
    \\ Cases_on `res2` \\ fs[]
    THEN1
     (fs [call_env_def,dec_clock_def] \\ REPEAT STRIP_TAC
      \\ `LENGTH s.stack = LENGTH t1.stack` by fs [state_rel_def]
      \\ FIRST_X_ASSUM (MP_TAC o Q.SPEC `t1.stack`) \\ fs []
      \\ strip_tac
      \\ drule_all_then (qspecl_then
                           [`sm`,`sfs`,`t1.peak_heap_length`]
                           strip_assume_tac)
           evaluate_smx_safe_peak_swap
      \\ fs[state_rel_def])
    \\ Cases_on`e` >> fs[]
    THEN1
     (Cases_on `a` \\ fs []
      \\ REPEAT STRIP_TAC
      \\ POP_ASSUM (MP_TAC o Q.SPECL [`t1.stack`])
      \\ Q.PAT_X_ASSUM `!x.bbb` (MP_TAC o GSYM)
      \\ Q.MATCH_ASSUM_RENAME_TAC
           `jump_exc (call_env q r' (dec_clock s)) = SOME s3`
      \\ Q.PAT_X_ASSUM `jump_exc (call_env q r' (dec_clock s)) = SOME s3`
            (MP_TAC o GSYM)
      \\ SIMP_TAC (srw_ss()) [call_env_def,dec_clock_def,Once jump_exc_def,LET_THM]
      \\ NTAC 2 BasicProvers.CASE_TAC \\ STRIP_TAC
      \\ POP_ASSUM (fn th => FULL_SIMP_TAC std_ss [GSYM th])
      \\ ASM_SIMP_TAC (srw_ss()) [Once jump_exc_def]
      \\ SIMP_TAC std_ss [Once jump_exc_def]
      \\ NTAC 2 BasicProvers.CASE_TAC \\ fs [] \\ STRIP_TAC
      \\ `s.handler = t1.handler /\
          LENGTH s.stack = LENGTH t1.stack` by fs [state_rel_def]
      \\ ASM_SIMP_TAC (srw_ss()) [Once jump_exc_def]
      \\ REPEAT STRIP_TAC \\ fs []
      \\ drule_all_then (qspecl_then
                           [`sm`,`sfs`,`t1.peak_heap_length`]
                           strip_assume_tac)
           evaluate_smx_safe_peak_swap
      \\ fs[state_rel_def])
     \\ Cases_on`a`>>fs[]
     THEN
      (fs [call_env_def,dec_clock_def] \\ REPEAT STRIP_TAC
       \\ `LENGTH s.stack = LENGTH t1.stack` by fs [state_rel_def]
       \\ FIRST_X_ASSUM (MP_TAC o Q.SPEC `t1.stack`) \\ fs []
       \\ SRW_TAC [] [state_rel_def]
       \\ drule_all_then (qspecl_then
                             [`sm`,`sfs`,`t1.peak_heap_length`]
                             strip_assume_tac)
            evaluate_smx_safe_peak_swap
       \\ fs[state_rel_def]))
QED

Resume evaluate_compile[Call_returning_no_handler]:
  (fs [compile_def,LET_DEF,evaluate_def]
    \\ `t1.clock = s.clock /\ t1.code = s.code` by fs [state_rel_def]
    \\ Cases_on `get_vars args s.locals` \\ fs []
    \\ IMP_RES_TAC state_rel_IMP_get_vars \\ fs []
    \\ Cases_on `find_code dest x s.code t1.stack_frame_sizes` \\ fs []
    \\ `t1.stack_frame_sizes = s.stack_frame_sizes` by fs[state_rel_def]
    \\ fs[]
    \\ Cases_on `x'` \\ fs []
    \\ Cases_on `r` \\ fs []
    \\ Cases_on `cut_env names s.locals` \\ fs []
    \\ fs [cut_env_def] \\ reverse (SRW_TAC [] []) >- (POP_ASSUM MP_TAC \\ fs []
      \\ fs [SUBSET_DEF,domain_list_insert,domain_inter,
             domain_delete,domain_list_delete,state_rel_def]
      \\ REPEAT STRIP_TAC \\ IMP_RES_TAC get_vars_IMP_domain
      \\ fs [domain_lookup] \\ METIS_TAC [])
    \\ Q.ABBREV_TAC `t5 = call_env q r' (push_env
             ((inter t1.locals (inter names (list_delete v l2)))) F (dec_clock t1))`
    \\ `?sfsp smax lss. (call_env q r' (push_env ((inter s.locals names)) F (dec_clock s))
          with <| locals_size := lss;
                  safe_for_space := sfsp;
                  peak_heap_length := t5.peak_heap_length;
                  stack := t5.stack;
                  stack_max := smax |>) = t5` by
     (UNABBREV_ALL_TAC
      \\ fs [call_env_def,push_env_def,dec_clock_def,state_rel_def,
             state_component_equality] \\ NO_TAC) \\ fs []
    \\ Q.ABBREV_TAC `t4 =
         call_env q r' (push_env ((inter s.locals names)) F (dec_clock s))`
    \\ `LENGTH t4.stack = LENGTH t5.stack` by
     (UNABBREV_ALL_TAC \\ fs [call_env_def,push_env_def,dec_clock_def]
      \\ fs [state_rel_def] \\ NO_TAC)
    \\ Q.ISPECL_THEN [`q'`,`t4`] mp_tac evaluate_stack_swap
    \\ Cases_on `s.clock = 0` \\ fs []
    >- (fs [state_rel_def,call_env_def,state_component_equality])
    \\ Cases_on `evaluate (q',t4)` \\ fs []
    \\ Cases_on `q''` \\ fs [] \\ Cases_on `x'` \\ fs []
    >- (REPEAT STRIP_TAC
      \\ FIRST_X_ASSUM (MP_TAC o Q.SPEC `t5.stack`) \\ fs []
      \\ REPEAT STRIP_TAC \\ fs []
      \\ Cases_on `LENGTH a = LENGTH v ∧ ALL_DISTINCT v` \\ gvs []
      \\ SIMP_TAC (srw_ss()) [pop_env_def]
      \\ UNABBREV_ALL_TAC \\ fs [call_env_def,push_env_def]
      \\ fs [pop_env_def] \\ fs [state_rel_def,set_vars_def]
      \\ qmatch_asmsub_abbrev_tac  `evaluate (q',p) = (SOME _, ss)`
      \\ qmatch_goalsub_abbrev_tac `evaluate (q', ss')`
      \\ drule_all_then (qspecl_then [`ss'.stack_max`
                                     ,`ss'.safe_for_space`
                                     ,`ss'.peak_heap_length`] ASSUME_TAC)
                        evaluate_smx_safe_peak_swap
      \\ fs []
      \\ `ss' = p with <| stack_max := ss'.stack_max;
                          safe_for_space := ss'.safe_for_space;
                          peak_heap_length := ss'.peak_heap_length |>`
         by (UNABBREV_ALL_TAC \\ rveq \\ fs [state_component_equality])
      \\ pop_assum (fn t => ONCE_REWRITE_TAC [t]) \\ fs []
      \\ UNABBREV_ALL_TAC
      \\ ONCE_ASM_REWRITE_TAC []
      \\ fs []
      \\ qx_gen_tac `z` \\ strip_tac
      \\ simp [lookup_union, lookup_fromAList]
      \\ Cases_on `ALOOKUP (ZIP (v,a)) z` \\ fs []
      \\ `¬MEM z v` by (`MAP FST (ZIP (v,a)) = v` by metis_tac [MAP_ZIP] \\ fs [ALOOKUP_NONE])
      \\ `z ∈ domain (list_delete v l2)` by fs [domain_list_delete]
      \\ fs [state_rel_def]
      \\ simp [lookup_inter_alt, domain_inter, domain_list_delete]
      \\ rw [domain_list_insert, domain_inter, domain_list_delete]
      \\ first_x_assum irule
      \\ simp [domain_list_insert, domain_inter, domain_list_delete])
    \\ Cases_on`e` >> fs[]
    >- (Cases_on `a` \\ fs []
      \\ REPEAT STRIP_TAC
      \\ POP_ASSUM (MP_TAC o Q.SPECL [`t5.stack`])
      \\ Q.PAT_X_ASSUM `!x.bbb` (MP_TAC o GSYM)
      \\ Q.MATCH_ASSUM_RENAME_TAC `jump_exc t4 = SOME s3`
      \\ Q.PAT_X_ASSUM `jump_exc t4 = SOME s3` (MP_TAC o GSYM)
      \\ UNABBREV_ALL_TAC
      \\ SIMP_TAC (srw_ss()) [call_env_def,push_env_def,
           dec_clock_def,Once jump_exc_def]
      \\ NTAC 2 BasicProvers.CASE_TAC \\ STRIP_TAC
      \\ `s.handler < LENGTH s.stack` by
       (Cases_on `s.handler = LENGTH s.stack`
        \\ fs [LASTN_LEMMA] \\ DECIDE_TAC)
      \\ IMP_RES_TAC LASTN_TL \\ fs []
      \\ ASM_SIMP_TAC (srw_ss()) [Once jump_exc_def]
      \\ SIMP_TAC std_ss [Once jump_exc_def]
      \\ NTAC 2 BasicProvers.CASE_TAC \\ fs [] \\ STRIP_TAC
      \\ `s.handler = t1.handler /\
          LENGTH s.stack = LENGTH t1.stack` by fs [state_rel_def]
      \\ ASM_SIMP_TAC (srw_ss()) [Once jump_exc_def]
      \\ `t1.handler < LENGTH t1.stack` by (fs [] \\ NO_TAC)
      \\ IMP_RES_TAC LASTN_TL \\ fs [] \\ REPEAT STRIP_TAC
      \\ Q.ABBREV_TAC `env = Env t1.locals_size
                                 ((inter t1.locals
                                   (inter names (list_delete v l2))))`
      \\ `t1 with <| locals := fromList q; stack := env::t1.stack;
                     clock := s.clock - 1|> =
          s with <| safe_for_space := t1.safe_for_space;
                    peak_heap_length := t1.peak_heap_length;
                    locals_size := t1.locals_size;
                    stack_max := t1.stack_max;
                    locals := fromList q; stack := env::t1.stack;
                    clock := s.clock - 1|>` by
                fs [state_component_equality,state_rel_def]
      \\ qmatch_asmsub_abbrev_tac  `evaluate (q',p) = (SOME _, ss)`
      \\ qmatch_goalsub_abbrev_tac `evaluate (q', ss')`
      \\ drule_all_then (qspecl_then [`ss'.stack_max`
                                     ,`ss'.safe_for_space`
                                     ,`ss'.peak_heap_length`] ASSUME_TAC)
                        evaluate_smx_safe_peak_swap
      \\ fs []
      \\ `ss' = p with <| stack_max := ss'.stack_max;
                          safe_for_space := ss'.safe_for_space;
                          peak_heap_length := ss'.peak_heap_length |>`
         by (UNABBREV_ALL_TAC \\ rveq \\ fs [state_component_equality])
      \\ pop_assum (fn t => ONCE_REWRITE_TAC [t])
      \\ UNABBREV_ALL_TAC
      \\ ONCE_ASM_REWRITE_TAC []
      \\ fs []
      \\ REV_FULL_SIMP_TAC std_ss []
      \\ fs [state_rel_def] \\ SRW_TAC [] [] \\ fs [])
    THEN Cases_on`a`>>fs[] THEN
     (REPEAT STRIP_TAC
     \\ FIRST_X_ASSUM (MP_TAC o Q.SPEC `t5.stack`) \\ fs []
     \\ REPEAT STRIP_TAC
     \\ qmatch_asmsub_abbrev_tac  `evaluate (q',p) = (SOME _, ss)`
     \\ qmatch_goalsub_abbrev_tac `evaluate (q', ss')`
     \\ drule_all_then (qspecl_then [`ss'.stack_max`
                                    ,`ss'.safe_for_space`
                                    ,`ss'.peak_heap_length`] ASSUME_TAC)
                       evaluate_smx_safe_peak_swap
     \\ fs []
     \\ `ss' = p with <| stack_max := ss'.stack_max;
                         safe_for_space := ss'.safe_for_space;
                         peak_heap_length := ss'.peak_heap_length |>`
         by (UNABBREV_ALL_TAC \\ rveq \\ fs [state_component_equality]
            \\ fs [call_env_def,push_env_def])
    \\ pop_assum (fn t => ONCE_REWRITE_TAC [t])
    \\ UNABBREV_ALL_TAC
    \\ ONCE_ASM_REWRITE_TAC []
    \\ fs [state_rel_def]))
QED

Resume evaluate_compile[Call_returning_with_handler]:
  ((* Call with SOME handler *)
  `?var handle. x = (var,handle)` by METIS_TAC [PAIR]
  \\ POP_ASSUM (fn th => fs [th])
  \\ `?d6 l6. compile handle js l2 = (d6,l6)` by METIS_TAC [PAIR]
  \\ fs [compile_def,LET_DEF,evaluate_def]
  \\ `t1.clock = s.clock /\ t1.code = s.code` by fs [state_rel_def]
  \\ Cases_on `get_vars args s.locals` \\ fs []
  \\ IMP_RES_TAC state_rel_IMP_get_vars \\ fs []
  \\ `t1.stack_frame_sizes = s.stack_frame_sizes` by fs[state_rel_def]
  \\ fs[]
  \\ Cases_on `find_code dest x s.code s.stack_frame_sizes` \\ fs []
  \\ Cases_on `x'` \\ fs []
  \\ Cases_on `r` \\ fs []
  \\ Cases_on `cut_env names s.locals` \\ fs []
  \\ fs [cut_env_def] \\ reverse (SRW_TAC [] []) >- (POP_ASSUM MP_TAC \\ fs []
    \\ fs [SUBSET_DEF,domain_list_insert,domain_inter,
           domain_delete,domain_list_delete,state_rel_def]
    \\ REPEAT STRIP_TAC \\ IMP_RES_TAC get_vars_IMP_domain
    \\ fs [domain_lookup] \\ METIS_TAC [])
  \\ Q.ABBREV_TAC `t5 = call_env q r' (push_env
           ((inter t1.locals (inter names
              (union (list_delete v l2) (delete var l6))))) T (dec_clock t1))`
  \\ `(call_env q r' (push_env ((inter s.locals names)) T (dec_clock s))
        with <| stack := t5.stack;
                locals_size := t5.locals_size;
                safe_for_space := t5.safe_for_space;
                peak_heap_length := t5.peak_heap_length;
                stack_max := t5.stack_max |>) = t5` by
   (UNABBREV_ALL_TAC
    \\ fs [call_env_def,push_env_def,dec_clock_def,state_rel_def,
           state_component_equality] \\ NO_TAC) \\ fs []
  \\ Q.ABBREV_TAC `t4 =
       call_env q r' (push_env ((inter s.locals names)) T (dec_clock s))`
  \\ `LENGTH t4.stack = LENGTH t5.stack` by
   (UNABBREV_ALL_TAC \\ fs [call_env_def,push_env_def,dec_clock_def]
    \\ fs [state_rel_def] \\ NO_TAC)
  \\ Q.ISPECL_THEN [`q'`,`t4`] mp_tac evaluate_stack_swap
  \\ Cases_on `s.clock = 0` \\ fs []
  >- (UNABBREV_ALL_TAC \\ fs [state_rel_def,call_env_def,push_env_def,dec_clock_def])
  \\ Cases_on `evaluate (q',t4)` \\ fs []
  \\ Cases_on `q''` \\ fs [] \\ Cases_on `x'` \\ fs [] >- (REPEAT STRIP_TAC
    \\ FIRST_X_ASSUM (MP_TAC o Q.SPEC `t5.stack`) \\ fs []
    \\ REPEAT STRIP_TAC \\ fs []
    \\ Cases_on `LENGTH a = LENGTH v ∧ ALL_DISTINCT v` \\ gvs []
    \\ qmatch_asmsub_abbrev_tac  `evaluate (q',p) = (SOME _, ss)`
    \\ qmatch_goalsub_abbrev_tac `evaluate (q', ss')`
    \\ drule_all_then (qspecl_then [`ss'.stack_max`
                                    ,`ss'.safe_for_space`
                                    ,`ss'.peak_heap_length`] ASSUME_TAC)
                       evaluate_smx_safe_peak_swap
     \\ fs []
     \\ `ss' = p with <| stack_max := ss'.stack_max;
                         safe_for_space := ss'.safe_for_space;
                         peak_heap_length := ss'.peak_heap_length |>`
         by (UNABBREV_ALL_TAC \\ rveq \\ fs [state_component_equality]
            \\ fs [call_env_def,push_env_def])
    \\ pop_assum (fn t => ONCE_REWRITE_TAC [t])
    \\ rw [] \\ UNABBREV_ALL_TAC
    \\ fs [] \\ SIMP_TAC (srw_ss()) [pop_env_def]
    \\ UNABBREV_ALL_TAC \\ fs [call_env_def,push_env_def]
    \\ fs [pop_env_def] \\ fs [state_rel_def,set_vars_def]
    \\ conj_tac >- fs [state_rel_def, dec_clock_def]
    \\ qx_gen_tac `z` \\ strip_tac
    \\ simp [lookup_union, lookup_fromAList]
    \\ Cases_on `ALOOKUP (ZIP (v,a)) z` \\ fs []
    \\ `¬MEM z v` by (`MAP FST (ZIP (v,a)) = v` by metis_tac [MAP_ZIP] \\ fs [ALOOKUP_NONE])
    \\ `z ∈ domain (list_delete v l2)` by fs [domain_list_delete]
    \\ fs [state_rel_def]
    \\ simp [lookup_inter_alt, domain_inter, domain_union, domain_list_delete]
    \\ rw [domain_list_insert, domain_inter, domain_union, domain_list_delete]
    \\ first_x_assum irule
    \\ simp [domain_list_insert, domain_inter, domain_union, domain_list_delete])
  \\ Cases_on `e` \\ fs []
  >- (Cases_on `a` \\ fs []
  \\ REPEAT STRIP_TAC
  \\ POP_ASSUM (MP_TAC o Q.SPECL [`t5.stack`])
  \\ UNABBREV_ALL_TAC
  \\ NTAC 3 (SIMP_TAC std_ss [Once dec_clock_def])
  \\ NTAC 3 (SIMP_TAC std_ss [Once push_env_def])
  \\ NTAC 3 (SIMP_TAC std_ss [Once call_env_def])
  \\ fs [] \\ SIMP_TAC (srw_ss()) [Once jump_exc_def]
  \\ `LENGTH s.stack = LENGTH t1.stack` by fs [state_rel_def]
  \\ fs [LASTN_LEMMA]
  \\ `let s0 = call_env q r' (push_env (inter t1.locals
                  (inter names (union (list_delete v l2) (delete var l6)))) T
                    (dec_clock t1))
       in call_env q r' (push_env (inter s.locals names) T (dec_clock s))
          with <| safe_for_space := s0.safe_for_space ;
                  peak_heap_length := s0.peak_heap_length ;
                  stack_max := s0.stack_max ;
                  locals_size := s0.locals_size ;
                  stack := Exc t1.locals_size (inter t1.locals
                    (inter names (union (list_delete v l2) (delete var l6))))
                       t1.handler::t1.stack|> = s0`
     by (fs [call_env_def,push_env_def,dec_clock_def])
  \\ fs [] \\ REPEAT STRIP_TAC
  \\ qmatch_asmsub_abbrev_tac  `evaluate (q',p) = (SOME _, ss)`
  \\ qmatch_goalsub_abbrev_tac `evaluate (q', ss')`
  \\ drule_all_then (qspecl_then [`ss'.stack_max`
                                 ,`ss'.safe_for_space`
                                 ,`ss'.peak_heap_length`] ASSUME_TAC)
                    evaluate_smx_safe_peak_swap
  \\ fs []
  \\ `ss' = p with <| stack_max := ss'.stack_max;
                      safe_for_space := ss'.safe_for_space;
                      peak_heap_length := ss'.peak_heap_length |>`
      by (UNABBREV_ALL_TAC \\ rveq \\ fs [state_component_equality]
         \\ fs [call_env_def,push_env_def])
  \\ pop_assum (fn t => ONCE_REWRITE_TAC [t])
  \\ fs []
  \\ ONCE_ASM_REWRITE_TAC [] \\ fs []
  \\ UNABBREV_ALL_TAC
  \\ rw []
  \\ NTAC 4 (POP_ASSUM (K ALL_TAC))
  \\ FIRST_X_ASSUM MATCH_MP_TAC \\ fs []
  \\ STRIP_TAC THEN1
   (fs [state_rel_def,set_var_def,lookup_insert,call_env_def,
      push_env_def,dec_clock_def,jump_exc_def]
    \\ POP_ASSUM (ASSUME_TAC o GSYM) \\ fs [LASTN_LEMMA]
    \\ SRW_TAC [] [] \\ fs []
    \\ Q.PAT_X_ASSUM `inter s.locals names = r.locals` (ASSUME_TAC o GSYM)
    \\ fs [] \\ fs [lookup_inter_alt,domain_inter,domain_union,
         domain_delete,domain_list_delete,domain_list_insert] \\ SRW_TAC [] [])
  \\ `LENGTH s.stack = LENGTH t1.stack` by fs [state_rel_def]
  \\ fs [state_rel_def,set_var_def,lookup_insert,call_env_def,
        push_env_def,dec_clock_def,jump_exc_def]
  \\ POP_ASSUM (ASSUME_TAC o GSYM) \\ fs [LASTN_LEMMA]
  \\ SRW_TAC [] [] \\ fs []
  \\ Cases_on `LASTN (r.handler + 1) r.stack` \\ fs []
  \\ Cases_on `h` \\ fs []
  \\ SRW_TAC [] [] \\ fs []
  \\ Cases_on `LASTN (t1.handler + 1) t1.stack` \\ fs []
  \\ Cases_on `h` \\ fs []
  \\ SRW_TAC [] [] \\ fs [])
  >- (Cases_on`a` >> fs[] >> (
    REPEAT STRIP_TAC
    \\ FIRST_X_ASSUM (MP_TAC o Q.SPEC `t5.stack`) \\ fs []
    \\ REPEAT STRIP_TAC
    \\ qmatch_asmsub_abbrev_tac  `evaluate (q',p) = (SOME _, ss)`
    \\ qmatch_goalsub_abbrev_tac `evaluate (q', ss')`
    \\ drule_all_then (qspecl_then [`ss'.stack_max`
                                    ,`ss'.safe_for_space`
                                    ,`ss'.peak_heap_length`] ASSUME_TAC)
                       evaluate_smx_safe_peak_swap
     \\ fs []
     \\ `ss' = p with <| stack_max := ss'.stack_max;
                         safe_for_space := ss'.safe_for_space;
                         peak_heap_length := ss'.peak_heap_length |>`
         by (UNABBREV_ALL_TAC \\ rveq \\ rfs [] \\ fs [state_component_equality]
            \\ fs [call_env_def,push_env_def])
    \\ pop_assum (fn t => ONCE_REWRITE_TAC [t])
    \\ rw [] \\ UNABBREV_ALL_TAC
    \\ fs [state_rel_def])))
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
           ∃ls sm safe peak.
             evaluate (FST (compile c [] LN),s) =
               (I ## λs. s with <| locals_size := ls;
                                   stack_max := sm;
                                   safe_for_space := safe;
                                   peak_heap_length := peak; |>)
                 (evaluate (c,s))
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

