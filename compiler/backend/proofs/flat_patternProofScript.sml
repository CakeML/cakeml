(*
  Correctness proof for flat_pattern
*)
Theory flat_patternProof
Libs
  preamble bagSimps[qualified]
Ancestors
  flat_pattern flat_matchProof misc[qualified] raised
  flatProps backendProps backend_common[qualified]
  semanticPrimitives semanticPrimitivesProps flatLang
  flatSem mlstring

val build_rec_env_merge = flatPropsTheory.build_rec_env_merge;

val _ = temp_delsimps ["lift_disj_eq", "lift_imp_disj"]

(* simple properties *)
Theorem op_sets_globals_gbag:
  op_sets_globals op = (op_gbag op <> {||})
Proof
  Cases_on `op` \\ simp [op_sets_globals_def, op_gbag_def]
QED

Theorem compile_exp_set_globals_FST_SND:
  (!cfg x. FST (SND (compile_exp cfg x)) =
    (set_globals x <> {||})) /\
   (!cfg xs. FST (SND (compile_exps cfg xs)) =
    (elist_globals xs <> {||})) /\
  (!cfg ps. FST (SND (compile_match cfg ps)) =
    (elist_globals (row_exps ps) <> {||}))
Proof
  ho_match_mp_tac compile_exp_ind \\ rw [compile_exp_def] \\ fs []
  \\ rpt (pairarg_tac \\ fs [])
  \\ rveq \\ fs []
  \\ fs [flatPropsTheory.elist_globals_REVERSE, op_sets_globals_gbag]
  \\ simp [DISJ_ASSOC]
  \\ simp [EXISTS_MEM, elist_globals_eq_empty, PULL_EXISTS, MEM_MAP]
  \\ simp [EXISTS_PROD, ELIM_UNCURRY]
  \\ metis_tac []
QED

Theorem compile_exp_set_globals_tup:
  (!cfg x i sg y. compile_exp cfg x = (i, sg, y) ==>
    sg = (set_globals x <> {||})) /\
   (!cfg xs i sg ys. compile_exps cfg xs = (i, sg, ys) ==>
    sg = (elist_globals xs <> {||})) /\
  (!cfg ps i sg ps2. compile_match cfg ps = (i, sg, ps2) ==>
    sg = (elist_globals (row_exps ps) <> {||}))
Proof
  metis_tac [compile_exp_set_globals_FST_SND, FST, SND]
QED

val s = ``s:('c, 'ffi) flatSem$state``;
val s1 = mk_var ("s1", type_of s);
val s2 = mk_var ("s2", type_of s);
(* on the right side of the state relation, the pattern compiler's config is
   also needed in the compiler state *)
val t = ``t:('c, 'ffi) flatSem$state``;

val _ = IndDefLib.add_mono_thm ALOOKUP_rel_mono_rel;

Inductive v_rel:
  (!v v'. simple_basic_val_rel v v' /\
    LIST_REL v_rel (v_container_xs v) (v_container_xs v') ==>
    v_rel v v') /\
  (!N env1 n x env2 cfg.
     env_rel N env1 env2 /\
     no_exit x /\
     FST (compile_exp cfg x) < N ==>
     v_rel (Closure env1 n x)
       (Closure env2 n (SND (SND (compile_exp cfg x))))) /\
  (!N env1 fs x env2 cfg.
     env_rel N env1 env2 /\
     EVERY (\(n,m,e). no_exit e /\ FST (compile_exp cfg e) < N) fs ==>
     v_rel (Recclosure env1 fs x) (Recclosure env2
         (MAP (\(n,m,e). (n,m, SND (SND (compile_exp cfg e)))) fs) x))
  /\
  (!N env1 env2.
     ALOOKUP_rel (\x. dec_name_to_num x < N) v_rel env1.v env2.v ==>
     env_rel N env1 env2)
End

Theorem v_rel_l_cases = TypeBase.nchotomy_of ``: v``
  |> concl |> dest_forall |> snd |> strip_disj
  |> map (rhs o snd o strip_exists)
  |> map (curry mk_comb ``v_rel``)
  |> map (fn t => mk_comb (t, ``v2 : v``))
  |> map (SIMP_CONV (srw_ss ()) [Once v_rel_cases])
  |> LIST_CONJ

val env_rel_def = ``env_rel N env1 env2``
    |> SIMP_CONV bool_ss [v_rel_cases]

Definition install_conf_rel_def:
  install_conf_rel pat_cfg ic1 ic2 <=>
    (!n. EVERY no_exit (SND (ic1.compile_oracle n))) /\
    (ic2.compile_oracle =
        pure_co (MAP (compile_dec pat_cfg)) o ic1.compile_oracle) /\
    (ic1.compile = pure_cc (MAP (compile_dec pat_cfg)) ic2.compile)
End

Definition state_rel_def:
  state_rel cfg ^s ^t <=>
    t.clock = s.clock /\
    LIST_REL (sv_rel v_rel) s.refs t.refs /\
    t.ffi = s.ffi /\
    LIST_REL (OPTREL v_rel) s.globals t.globals /\
    install_conf_rel cfg s.eval_config t.eval_config /\
    t.ptr_eq_oracle = s.ptr_eq_oracle
End

Theorem state_rel_initial_state:
  install_conf_rel cfg ic1 ic2 ==>
  state_rel cfg (initial_state ffi k ic1 pe)
    (initial_state ffi k ic2 pe)
Proof
  fs [state_rel_def, initial_state_def]
  \\ metis_tac []
QED

Theorem state_rel_IMP_clock[local]:
  state_rel cfg s t ==> t.clock = s.clock
Proof
  fs [state_rel_def]
QED

Overload nv_rel[local] =
  ``\N. ALOOKUP_rel (\x. dec_name_to_num x < N) v_rel``

Definition match_rel_def:
  (match_rel N (Match env1) (Match env2) <=> nv_rel N env1 env2) /\
  (match_rel N No_match No_match <=> T) /\
  (match_rel N Match_type_error Match_type_error <=> T) /\
  (match_rel N _ _ <=> F)
End

Theorem match_rel_thms[simp]:
   (match_rel N Match_type_error e <=> e = Match_type_error) /\
   (match_rel N e Match_type_error <=> e = Match_type_error) /\
   (match_rel N No_match e <=> e = No_match) /\
   (match_rel N e No_match <=> e = No_match)
Proof
  Cases_on `e` \\ rw [match_rel_def]
QED

Theorem match_rel_IMP:
  match_rel N e e' ==>
    (e = No_match /\ e = e')
    \/ (e = Match_type_error /\ e = e')
    \/ (? env1 env2. e = Match env1 /\ e' = Match env2 /\ nv_rel N env1 env2)
Proof
  Cases_on `e` \\ simp []
  \\ Cases_on `e'` \\ simp [match_rel_def]
QED

Theorem MAX_ADD_LESS:
  (MAX i j + k < l) = (i + k < l /\ j + k < l)
Proof
  rw [MAX_DEF]
QED

Theorem env_rel_mono:
  env_rel i env1 env2 /\ j <= i ==>
  env_rel j env1 env2
Proof
  rw [env_rel_def]
  \\ drule_then irule ALOOKUP_rel_mono
  \\ simp [FORALL_PROD]
QED

Theorem env_rel_ALOOKUP:
  env_rel N env1 env2 /\ dec_name_to_num n < N ==>
  OPTREL v_rel (ALOOKUP env1.v n) (ALOOKUP env2.v n)
Proof
  rw [env_rel_def, ALOOKUP_rel_def]
QED

Theorem ALOOKUP_MAP_3:
  (!x. MEM x xs ==> FST (f x) = FST x) ==>
  ALOOKUP (MAP f xs) x = OPTION_MAP (\y. SND (f (x, y))) (ALOOKUP xs x)
Proof
  Induct_on `xs` \\ rw []
  \\ fs [DISJ_IMP_THM, FORALL_AND_THM]
  \\ Cases_on `f h`
  \\ Cases_on `h`
  \\ rw []
  \\ fs []
QED

Theorem ALOOKUP_rel_MAP_same:
  (!x. MEM x xs ==> FST (f x) = FST (g x) /\
    (P (FST (g x)) ==> R (SND (f x)) (SND (g x)))) ==>
  ALOOKUP_rel P R (MAP f xs) (MAP g xs)
Proof
  Induct_on `xs` \\ rw [ALOOKUP_rel_empty]
  \\ fs [DISJ_IMP_THM, FORALL_AND_THM]
  \\ Cases_on `f h` \\ Cases_on `g h`
  \\ fs [ALOOKUP_rel_cons]
QED

Theorem do_opapp_thm:
  do_opapp vs1 = SOME (env1, exp) /\ LIST_REL v_rel vs1 vs2
  ==>
  ?i sg exp' env2 cfg. compile_exp cfg exp = (i, sg, exp') /\
  no_exit exp /\
  env_rel (i + 1) env1 env2 /\ do_opapp vs2 = SOME (env2, exp')
Proof
  simp [do_opapp_def, pair_case_eq, case_eq_thms, PULL_EXISTS]
  \\ rw []
  \\ fs [v_rel_l_cases]
  \\ rveq \\ fs []
  \\ simp [PAIR_FST_SND_EQ]
  >- (
    qexists_tac `cfg`
    \\ fs [LENGTH_SND_compile_exps, env_rel_def]
    \\ irule ALOOKUP_rel_cons
    \\ simp []
    \\ drule_then irule ALOOKUP_rel_mono
    \\ simp []
  )
  \\ fs [PULL_EXISTS, find_recfun_ALOOKUP, ALOOKUP_MAP]
  \\ `no_exit exp` by (imp_res_tac ALOOKUP_MEM \\ fs [EVERY_MEM] \\ res_tac \\ fs [])
  \\ simp [ALOOKUP_MAP_3, FORALL_PROD]
  \\ qexists_tac `cfg`
  \\ simp [LENGTH_SND_compile_exps]
  \\ simp [MAP_MAP_o, o_DEF, UNCURRY, Q.ISPEC `FST` ETA_THM]
  \\ fs [env_rel_def]
  \\ irule ALOOKUP_rel_cons
  \\ simp [build_rec_env_eq_MAP]
  \\ irule ALOOKUP_rel_append_suff
  \\ simp [MAP_MAP_o, o_DEF, UNCURRY]
  \\ conj_tac
  >- (
    irule ALOOKUP_rel_MAP_same
    \\ rw [UNCURRY, v_rel_l_cases, env_rel_def]
    \\ metis_tac []
  )
  \\ drule_then irule ALOOKUP_rel_mono
  \\ simp []
  \\ imp_res_tac ALOOKUP_MEM
  \\ fs [EVERY_MEM]
  \\ res_tac
  \\ fs []
QED

Theorem do_opapp_thm_REVERSE:
  do_opapp (REVERSE vs1) = SOME (env1, exp) /\ LIST_REL v_rel vs1 vs2
  ==>
  ?i sg exp' env2 cfg.
  compile_exp cfg exp = (i, sg, exp') /\
  no_exit exp /\
  env_rel (i + 1) env1 env2 /\
  do_opapp (REVERSE vs2) = SOME (env2, exp')
Proof
  rw []
  \\ drule_then irule do_opapp_thm
  \\ simp []
QED

Theorem nv_rel_reorder_bindings:
  nv_rel N binds1 binds2 /\ set names SUBSET set (MAP FST binds1) ==>
  nv_rel N (reorder_bindings names binds1) (reorder_bindings names binds2)
Proof
  rw [reorder_bindings_def]
  \\ irule ALOOKUP_rel_MAP_same
  \\ rw [] \\ fs [SUBSET_DEF, ALOOKUP_rel_def]
  \\ first_x_assum drule \\ first_x_assum drule
  \\ simp [GSYM ALOOKUP_NONE]
  \\ rw [OPTREL_def] \\ gvs [ALOOKUP_NONE]
QED

Theorem pmatch_thm:
  (! ^s p v vs r s1 v1 vs1.
    pmatch s p v vs = r /\
    r <> Match_type_error /\
    state_rel cfg s s1 /\
    v_rel v v1 /\
    nv_rel N vs vs1
    ==> ?r1. pmatch s1 p v1 vs1 = r1 /\ match_rel N r r1) /\
  (! ^s ps v vs r s1 v1 vs1.
    pmatch_list s ps v vs = r /\
    r <> Match_type_error /\
    state_rel cfg s s1 ∧
    LIST_REL v_rel v v1 /\
    nv_rel N vs vs1
    ==> ?r1. pmatch_list s1 ps v1 vs1 = r1 /\ match_rel N r r1)
Proof
  ho_match_mp_tac flatSemTheory.pmatch_ind
  \\ simp [flatSemTheory.pmatch_def, match_rel_def, v_rel_l_cases]
  \\ rw [match_rel_def]
  \\ fs [flatSemTheory.pmatch_def]
  \\ rfs []
  \\ imp_res_tac LIST_REL_LENGTH \\ fs []
  >~ [`PERM _ _`]
  >- (
    `nv_rel N [] []` by simp [ALOOKUP_rel_empty]
    \\ rename1 `PERM (pat_bindings p) (pat_bindings q)`
    \\ Cases_on `pmatch s p v vs` \\ Cases_on `pmatch s q v []` \\ fs []
    \\ rpt (first_x_assum drule_all \\ strip_tac)
    \\ imp_res_tac match_rel_IMP \\ gvs [match_rel_def]
    \\ irule ALOOKUP_rel_append_suff \\ simp []
    \\ irule nv_rel_reorder_bindings \\ simp []
    \\ qpat_x_assum `pmatch s q v [] = _` assume_tac
    \\ drule (cj 1 flatPropsTheory.pmatch_extend) \\ rw []
    \\ imp_res_tac PERM_LIST_TO_SET \\ simp [])
  >- ( irule ALOOKUP_rel_cons \\ simp [] )
  >- (
    first_x_assum irule \\ gs []
    \\ irule ALOOKUP_rel_cons \\ gs []
  )
  >- (
    fs [store_lookup_def, bool_case_eq, option_case_eq]
    \\ res_tac
    \\ every_case_tac \\ rfs []
    \\ gvs []
    \\ rpt (first_x_assum drule)
    \\ fs [state_rel_def, LIST_REL_EL_EQN]
    \\ rfs []
    \\ rpt strip_tac
    \\ metis_tac [sv_rel_def]
  )
  >- (
    rpt ((first_x_assum drule ORELSE CASE_TAC) \\ rw [] \\ fs [match_rel_def])
  )
QED

Theorem simple_val_rel_step_isClosure:
  simple_basic_val_rel x y ==> ~ isClosure x /\ ~ isClosure y
Proof
  Cases_on `x` \\ simp [simple_basic_val_rel_def]
  \\ rw [] \\ simp []
QED

Theorem simple_val_rel:
  simple_val_rel v_rel
Proof
  simp [flatPropsTheory.simple_val_rel_def, v_rel_cases]
  \\ rw [] \\ simp []
  \\ EQ_TAC \\ rw [] \\ fs []
  \\ metis_tac [simple_val_rel_step_isClosure]
QED

Theorem simple_state_rel:
  simple_state_rel v_rel (state_rel cfg)
Proof
  simp [simple_state_rel_def, state_rel_def]
QED

Theorem do_app_thm = MATCH_MP simple_do_app_thm
    (CONJ simple_val_rel simple_state_rel)

Theorem do_app_thm_REVERSE:
  do_app s1 op (REVERSE vs1) = SOME (t1, r1) /\
  state_rel cfg s1 s2 /\ LIST_REL v_rel vs1 vs2
  ==>
  ?t2 r2. result_rel v_rel v_rel r1 r2 /\
  state_rel cfg t1 t2 /\ do_app s2 op (REVERSE vs2) = SOME (t2, r2)
Proof
  rw []
  \\ drule_then irule do_app_thm
  \\ simp []
QED

Theorem do_if_helper:
  do_if b x y = SOME e /\ v_rel b b' ==>
  ((b' = Boolv T) = (b = Boolv T)) /\ ((b' = Boolv F) = (b = Boolv F))
Proof
  simp [Once v_rel_cases]
  \\ Cases_on `b`
  \\ rw [Boolv_def]
  \\ EQ_TAC \\ rw [] \\ fs []
QED

Theorem v_rel_Boolv:
  v_rel (Boolv b) w <=> w = Boolv b
Proof
  Cases_on `b` \\ simp [Boolv_def, v_rel_l_cases]
  \\ eq_tac \\ rw [] \\ fs [v_container_xs_def]
QED

Theorem MAX_LIST_LESS_EVERY:
  (MAX_LIST xs < N) = (0 < N /\ EVERY (\x. x < N) xs)
Proof
  Induct_on `xs` \\ simp[] \\ DECIDE_TAC
QED

Theorem max_dec_name_LESS_EVERY:
  (max_dec_name ns < N) = (0 < N /\ EVERY (\n. dec_name_to_num n < N) ns)
Proof
  Induct_on `ns` \\ simp [max_dec_name_def]
  \\ metis_tac []
QED

Theorem can_pmatch_all_thm:
  !ps ^s v ^t w.
    can_pmatch_all s ps v /\ state_rel cfg s t /\ v_rel v w ==>
    can_pmatch_all t ps w
Proof
  Induct \\ rw [can_pmatch_all_def]
  >- (
    `match_rel 0 (pmatch s h v []) (pmatch t h w [])` by
      (irule (cj 1 (SRULE [] pmatch_thm)) \\ simp [ALOOKUP_rel_empty]
       \\ metis_tac [])
    \\ CCONTR_TAC \\ gvs [])
  \\ first_x_assum drule_all \\ simp []
QED

Theorem state_rel_dec_clock:
  state_rel cfg s1 s2 ==> state_rel cfg (dec_clock s1) (dec_clock s2)
Proof
  simp [state_rel_def, dec_clock_def]
QED

Theorem OPTION_ALL_FORALL:
  OPTION_ALL P x = (!y. x = SOME y ==> P y)
Proof
  Cases_on `x` \\ simp []
QED

Theorem do_eval_thm:
  do_eval xs s.eval_config = SOME (decs, eval_config, rv) /\
  state_rel cfg s t /\
  LIST_REL v_rel xs ys ==>
  ?rv' decs' eval_config'.
  do_eval ys t.eval_config = SOME (decs', eval_config', rv') /\
  state_rel cfg
    (s with <| eval_config := eval_config
             ; ptr_eq_oracle := shift_seq 1 s.ptr_eq_oracle |>)
    (t with <| eval_config := eval_config'
             ; ptr_eq_oracle := shift_seq 1 t.ptr_eq_oracle |>) /\
  v_rel rv rv' /\
  EVERY no_exit decs /\
  decs' = MAP (compile_dec cfg) decs
Proof
  rw [state_rel_def]
  \\ fs [do_eval_def, case_eq_thms]
  \\ fs [Q.SPECL [`xs`, `[y1; y2]`] listTheory.SWAP_REVERSE_SYM]
  \\ rpt (pairarg_tac \\ fs [])
  \\ rveq \\ fs []
  \\ rveq \\ fs []
  \\ drule_then drule (MATCH_MP simple_val_rel_v_to_mlstring simple_val_rel)
  \\ drule_then drule (MATCH_MP simple_val_rel_v_to_words simple_val_rel)
  \\ rw []
  \\ fs [option_case_eq, pair_case_eq]
  \\ rveq \\ fs []
  \\ fs [install_conf_rel_def]
  \\ fs [pure_cc_def, PULL_EXISTS]
  \\ rfs []
  \\ fs [pure_co_def]
  \\ rveq \\ fs []
  \\ simp [shift_seq_def, FUN_EQ_THM]
  \\ simp [Unitv_def, v_rel_l_cases]
  \\ first_x_assum (qspec_then `0` mp_tac) \\ simp []
QED

Theorem evaluate_decs_sing:
  evaluate_decs s [d] = evaluate_dec s d
Proof
  simp [flatSemTheory.evaluate_def]
  \\ every_case_tac \\ simp []
QED

Theorem compile_exps_sing:
  compile_exp cfg x = (i,sg,y) ==> compile_exps cfg [x] = (i,sg,[y])
Proof
  simp [compile_exp_def]
QED

Theorem compile_exps_cons:
  compile_exps cfg (x::xs) =
    let (i, sgx, y) = compile_exp cfg x in
    let (j, sgy, ys) = compile_exps cfg xs in
      (MAX i j, sgx \/ sgy, y :: ys)
Proof
  simp [Once compile_exp_def]
QED

Theorem result_rel_is_exit:
  result_rel (LIST_REL v_rel) (raised_rel v_rel) r1 r2 ==>
  (is_exit r1 <=> is_exit r2)
Proof
  Cases_on `r1` \\ Cases_on `r2` \\ simp []
  \\ rename1 `exc_rel _ e1 e2` \\ Cases_on `e1` \\ Cases_on `e2` \\ simp []
  \\ rename1 `raised_rel _ x1 x2` \\ Cases_on `x1` \\ Cases_on `x2` \\ simp []
QED

Theorem compile_match_names_ok:
  !pes i sg pes2 k.
    compile_match cfg pes = (i,sg,pes2) ==>
    MAP FST pes2 = MAP FST pes /\ (i < k ==> names_ok k pes2)
Proof
  Induct \\ simp [compile_exp_def, names_ok_def]
  \\ PairCases \\ rename1 `(p,g,e)` \\ Cases_on `g`
  \\ simp [compile_exp_def] \\ rpt gen_tac
  \\ rpt (pairarg_tac \\ simp []) \\ strip_tac
  \\ gvs [names_ok_def, max_dec_name_LESS_EVERY, MAX_LT]
  \\ first_x_assum drule \\ simp []
QED

Theorem compile_rows_ok_match:
  compile_match cfg pes = (j,sg,pes2) /\ j < k /\
  can_pmatch_all ^s (MAP FST pes) w /\
  ALOOKUP env.v (enc_num_to_name k) = SOME w /\
  (!env (s1:('c,'ffi) flatSem$state).
     ALOOKUP env.v (enc_num_to_name k) = SOME w ==>
     evaluate env s1 [e] = (s1,Rerr (Rraise (Exn x)))) ==>
  ok_match k env.v w (Rerr (Rraise (Exn x))) s pes2
    (evaluate env s
      [compile_rows cfg sg t (k + 2) (Var_local t (enc_num_to_name k)) e pes2])
Proof
  rw [] \\ drule compile_match_names_ok \\ strip_tac
  \\ irule compile_rows_correct \\ simp [fail_ok_def]
QED

Theorem env_rel_agree:
  nv_rel N xs l /\ nv_rel N a b /\ N <= j + 1 /\ agree j env (b ++ l) ==>
  env_rel N <|v := a ++ xs|> env
Proof
  rw [agree_def, env_rel_def]
  \\ `nv_rel N (a ++ xs) (b ++ l)` by (irule ALOOKUP_rel_append_suff \\ simp [])
  \\ fs [ALOOKUP_rel_def] \\ rw []
  \\ rpt (first_x_assum (qspec_then `x` mp_tac)) \\ simp []
QED

Theorem pmatch_row_thm:
  pmatch ^s p v [] <> Match_type_error /\ state_rel cfg s ^t /\ v_rel v w ==>
  match_rel N (pmatch s p v []) (pmatch t p w [])
Proof
  rw [] \\ irule (cj 1 (SRULE [] pmatch_thm))
  \\ simp [ALOOKUP_rel_empty] \\ metis_tac []
QED

Theorem evaluate_related_not_exit:
  evaluate env ^s [e] = (s1,r1) /\ no_exit e /\
  result_rel (LIST_REL v_rel) (raised_rel v_rel) r1 r2 ==>
  ~is_exit r1 /\ ~is_exit r2
Proof
  strip_tac \\ drule result_rel_is_exit
  \\ qspecl_then [`s`,`env`,`e`] mp_tac (Q.GENL [`s`,`env`,`e`] no_exit_thm)
  \\ simp []
QED

Theorem stop_exits_related:
  stop_exits (s1,r1) = (t1,r) /\ r <> Rerr (Rabort Rtype_error) /\
  result_rel (LIST_REL v_rel) (raised_rel v_rel) r1 r2 /\
  state_rel cfg s1 s2 ==>
  s1 = t1 /\ r1 = r /\ stop_exits (s2,r2) = (s2,r2)
Proof
  strip_tac \\ imp_res_tac result_rel_is_exit
  \\ Cases_on `is_exit r1` \\ gvs [is_exit_thm, stop_exits_cases]
QED

Theorem dest_thunk_thm:
  LIST_REL v_rel vs1 vs2 /\ state_rel cfg ^s ^t ==>
  case dest_thunk vs1 s.refs of
  | BadRef => dest_thunk vs2 t.refs = BadRef
  | NotThunk => dest_thunk vs2 t.refs = NotThunk
  | IsThunk m v => ?w. dest_thunk vs2 t.refs = IsThunk m w /\ v_rel v w
Proof
  rw [state_rel_def]
  \\ Cases_on `vs1` \\ gvs [dest_thunk_def]
  \\ rename1 `LIST_REL _ xs ys` \\ Cases_on `xs` \\ gvs [dest_thunk_def]
  \\ rename1 `v_rel x y` \\ Cases_on `x` \\ gvs [dest_thunk_def, v_rel_l_cases]
  \\ gvs [store_lookup_def, LIST_REL_EL_EQN]
  \\ rw [] \\ first_x_assum drule \\ rename1 `n < LENGTH t.refs`
  \\ Cases_on `EL n s.refs` \\ Cases_on `EL n t.refs` \\ simp [sv_rel_def]
  \\ rename1 `Thunk m` \\ Cases_on `m` \\ rw []
QED

Theorem update_thunk_thm:
  update_thunk vs1 s.refs ws1 = SOME refs1 /\
  LIST_REL v_rel vs1 vs2 /\ LIST_REL v_rel ws1 ws2 /\
  state_rel cfg ^s ^t ==>
  ?refs2. update_thunk vs2 t.refs ws2 = SOME refs2 /\
          state_rel cfg (s with refs := refs1) (t with refs := refs2)
Proof
  rw [oneline update_thunk_def, AllCaseEqs()]
  \\ gvs [v_rel_l_cases, PULL_EXISTS]
  \\ rename1 `v_rel w1 w2`
  \\ `LIST_REL v_rel [w1] [w2]` by simp []
  \\ drule_all dest_thunk_thm \\ simp [] \\ strip_tac
  \\ `sv_rel v_rel (Thunk Evaluated w1) (Thunk Evaluated w2)` by simp []
  \\ drule (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO]
               simple_state_rel_store_assign) simple_state_rel)
  \\ disch_then drule \\ disch_then drule \\ simp []
QED

Theorem compile_AppUnit[local]:
  compile_exps cfg [AppUnit (Var_local None «f»)] =
    (0,F,[AppUnit (Var_local None «f»)]) /\
  no_exit (AppUnit (Var_local None «f»))
Proof
  simp [AppUnit_def, compile_exp_def, op_sets_globals_def, dec_name_to_num_def]
QED

Theorem env_rel_AppUnit[local]:
  v_rel v w ==> env_rel 1 <|v := [(«f»,v)]|> <|v := [(«f»,w)]|>
Proof
  simp [env_rel_def, ALOOKUP_rel_cons, ALOOKUP_rel_empty]
QED

Theorem env_rel_extra:
  env_rel N env1 env2 /\ k <= N ==>
  nv_rel k env1.v ((enc_num_to_name k, w) :: env2.v)
Proof
  rw [env_rel_def] \\ simp [ALOOKUP_rel_cons_false, dec_enc]
  \\ drule_then irule ALOOKUP_rel_mono \\ simp []
QED

Theorem compile_exps_evaluate:
  (!env1 ^s1 xs t1 r1 i sg ys N env2 s2 cfg.
    evaluate env1 s1 xs = (t1, r1) /\
    compile_exps cfg xs = (i, sg, ys) /\
    EVERY no_exit xs /\
    env_rel N env1 env2 /\ state_rel s_cfg s1 s2 /\ i < N /\
    r1 <> Rerr (Rabort Rtype_error)
    ==>
    ?t2 r2.
      result_rel (LIST_REL v_rel) (raised_rel v_rel) r1 r2 /\
      state_rel s_cfg t1 t2 /\
      evaluate env2 s2 ys = (t2, r2)
  ) /\
  (!env1 ^s1 v pes err t1 r1 i sg pes2 N l s2 cfg w err2 j res.
    evaluate_match env1 s1 v pes err = (t1, r1) /\
    compile_match cfg pes = (i, sg, pes2) /\
    EVERY no_exit (row_exps pes) /\
    ALOOKUP_rel (\x. dec_name_to_num x < N) v_rel env1.v l /\
    state_rel s_cfg s1 s2 /\ i < N /\ N <= j + 1 /\
    v_rel v w /\ v_rel err err2 /\
    can_pmatch_all s1 (MAP FST pes) v /\
    ok_match j l w (Rerr (Rraise (Exn err2))) s2 pes2 res /\
    r1 <> Rerr (Rabort Rtype_error)
    ==>
    ?t2 r2.
      result_rel (LIST_REL v_rel) (raised_rel v_rel) r1 r2 /\
      state_rel s_cfg t1 t2 /\
      res = (t2, r2)
  ) /\
  (!^s1 d s2 t1 cfg res.
    evaluate_dec s1 d = (t1, res) /\
    no_exit d /\
    state_rel s_cfg s1 s2 /\
    res <> SOME (Rabort Rtype_error)
    ==>
    ?t2 res'.
      evaluate_dec s2 (compile_dec cfg d) = (t2, res') /\
      OPTREL (exc_rel (raised_rel v_rel)) res res' /\
      state_rel s_cfg t1 t2
  ) /\
  (!^s1 decs s2 t1 cfg res.
    evaluate_decs s1 decs = (t1, res) /\
    EVERY no_exit decs /\
    state_rel s_cfg s1 s2 /\
    res <> SOME (Rabort Rtype_error)
    ==>
    ?t2 res'.
      evaluate_decs s2 (MAP (compile_dec cfg) decs) = (t2, res') /\
      OPTREL (exc_rel (raised_rel v_rel)) res res' /\
      state_rel s_cfg t1 t2
  )
Proof
  ho_match_mp_tac evaluate_ind \\ rpt strip_tac
  >~ [‘evaluate _ _ [Raise _ _] = _’] >- suspend "Raise"
  >~ [‘evaluate _ _ [Handle _ _ _] = _’] >- suspend "Handle"
  >~ [‘evaluate _ _ [Con _ NONE _] = _’] >- suspend "ConNONE"
  >~ [‘evaluate _ _ [Con _ (SOME _) _] = _’] >- suspend "ConSOME"
  >~ [‘evaluate _ _ [Var_local _ _] = _’] >- suspend "Var"
  >~ [‘evaluate _ _ [Fun _ _ _] = _’] >- suspend "Fun"
  >~ [‘evaluate _ _ [App _ _ _] = _’] >- suspend "App"
  >~ [‘evaluate _ _ [If _ _ _ _] = _’] >- suspend "If"
  >~ [‘evaluate _ _ [Mat _ _ _] = _’] >- suspend "Mat"
  >~ [‘evaluate _ _ [Let _ _ _ _] = _’] >- suspend "Let"
  >~ [‘evaluate _ _ [Letrec _ _ _] = _’] >- suspend "Letrec"
  >~ [‘evaluate _ _ [Tick _ _] = _’] >- suspend "Tick"
  >~ [‘evaluate _ _ (_::_::_) = _’] >- suspend "cons"
  >~ [‘evaluate_match _ _ _ (_::_) _ = _’] >- suspend "match_cons"
  >~ [‘evaluate_dec _ _ = _’] >- suspend "dec"
  >~ [‘evaluate_decs _ (_::_) = _’] >- suspend "decs_cons"
  \\ gvs [evaluate_def, compile_exp_def, ok_match_def, OPTREL_def]
  \\ simp [v_rel_l_cases]
QED

Resume compile_exps_evaluate[Raise]:
  qpat_x_assum `compile_exps _ _ = _` mp_tac
  \\ simp [compile_exp_def] \\ rpt (pairarg_tac \\ fs []) \\ strip_tac
  \\ gvs [] \\ imp_res_tac compile_exps_sing
  \\ Cases_on `evaluate env1 s1 [e]` \\ rename1 `_ = (s3,r3)`
  \\ `r3 <> Rerr (Rabort Rtype_error)` by (strip_tac \\ gvs [evaluate_def])
  \\ fs []
  \\ first_x_assum drule_all \\ strip_tac
  \\ Cases_on `r3` \\ gvs [evaluate_def]
  \\ imp_res_tac evaluate_sing \\ gvs []
QED

Resume compile_exps_evaluate[Handle]:
  qpat_x_assum `compile_exps _ _ = _` mp_tac
  \\ simp [compile_exp_def] \\ rpt (pairarg_tac \\ fs []) \\ strip_tac
  \\ gvs [MAX_ADD_LESS] \\ imp_res_tac compile_exps_sing
  \\ imp_res_tac (DECIDE ``n + 2 < m ==> n < m:num``)
  \\ Cases_on `evaluate env1 s1 [e]` \\ rename1 `_ = (s3,r3)`
  \\ `r3 <> Rerr (Rabort Rtype_error)` by (strip_tac \\ gvs [evaluate_def])
  \\ fs []
  \\ first_x_assum drule_all \\ strip_tac
  \\ Cases_on `r3` >- gvs [evaluate_def]
  \\ rename1 `result_rel _ _ (Rerr err) _` \\ reverse $ Cases_on `err`
  >- gvs [evaluate_def]
  \\ rename1 `Rraise x` \\ reverse $ Cases_on `x` >- gvs [evaluate_def]
  \\ Cases_on `r2` \\ gvs []
  \\ rename1 `raised_rel _ _ x` \\ Cases_on `x` \\ gvs []
  \\ rename1 `v_rel v w`
  \\ gvs [evaluate_def, pmatch_def]
  \\ `can_pmatch_all s3 (MAP FST pes) v` by (CCONTR_TAC \\ gvs [])
  \\ gvs [can_pmatch_all_def, pmatch_def]
  \\ simp [pat_bindings_def]
  \\ first_x_assum irule
  \\ qabbrev_tac `k = MAX i'' j + 2`
  \\ `MAX i'' j + 4 = k + 2 /\ j < k /\ k <= N` by
    rw [Abbr`k`, MAX_DEF]
  \\ simp [] \\ irule_at Any compile_rows_ok_match
  \\ simp [PULL_EXISTS]
  \\ rpt $ first_assum $ irule_at Any
  \\ simp [evaluate_def]
  \\ drule_all can_pmatch_all_thm \\ simp [] \\ strip_tac
  \\ irule_at Any env_rel_extra \\ simp []
  \\ metis_tac []
QED

Resume compile_exps_evaluate[ConNONE]:
  qpat_x_assum `compile_exps _ _ = _` mp_tac
  \\ simp [compile_exp_def] \\ rpt (pairarg_tac \\ fs []) \\ strip_tac
  \\ gvs [] \\ imp_res_tac compile_exps_sing
  \\ Cases_on `evaluate env1 s1 (REVERSE es)` \\ rename1 `_ = (s3,r3)`
  \\ `r3 <> Rerr (Rabort Rtype_error)` by (strip_tac \\ gvs [evaluate_def])
  \\ fs []
  \\ first_x_assum drule_all \\ strip_tac
  \\ Cases_on `r3` \\ gvs [evaluate_def] \\ simp [v_rel_rules]
QED

Resume compile_exps_evaluate[ConSOME]:
  qpat_x_assum `compile_exps _ _ = _` mp_tac
  \\ simp [compile_exp_def] \\ rpt (pairarg_tac \\ fs []) \\ strip_tac
  \\ gvs [] \\ imp_res_tac compile_exps_sing
  \\ Cases_on `evaluate env1 s1 (REVERSE es)` \\ rename1 `_ = (s3,r3)`
  \\ `r3 <> Rerr (Rabort Rtype_error)` by (strip_tac \\ gvs [evaluate_def])
  \\ fs []
  \\ first_x_assum drule_all \\ strip_tac
  \\ Cases_on `r3` \\ gvs [evaluate_def] \\ simp [v_rel_rules]
QED

Resume compile_exps_evaluate[Var]:
  gvs [evaluate_def, compile_exp_def]
  \\ drule_then drule env_rel_ALOOKUP
  \\ strip_tac \\ fs [optionTheory.OPTREL_def]
QED

Resume compile_exps_evaluate[Fun]:
  qpat_x_assum `compile_exps _ _ = _` mp_tac
  \\ simp [compile_exp_def] \\ rpt (pairarg_tac \\ fs []) \\ strip_tac
  \\ gvs [] \\ imp_res_tac compile_exps_sing
  \\ gvs [evaluate_def] \\ simp [Once v_rel_cases]
  \\ first_assum $ irule_at Any \\ qexists_tac `cfg` \\ simp []
QED

Resume compile_exps_evaluate[App]:
  qpat_x_assum `compile_exps _ _ = _` mp_tac
  \\ simp [compile_exp_def] \\ rpt (pairarg_tac \\ fs []) \\ strip_tac
  \\ gvs []
  \\ Cases_on `evaluate env1 s1 (REVERSE es)` \\ rename1 `_ = (s3,r3)`
  \\ `r3 <> Rerr (Rabort Rtype_error)` by (strip_tac \\ gvs [evaluate_def])
  \\ fs [EVERY_REVERSE] \\ first_x_assum drule_all \\ strip_tac
  \\ reverse $ Cases_on `r3` >- gvs [evaluate_def]
  \\ gvs []
  \\ Cases_on `op = Src Opapp` >- (
    gvs [evaluate_def, option_case_eq, pair_case_eq]
    \\ drule_all do_opapp_thm_REVERSE \\ strip_tac \\ gvs []
    \\ imp_res_tac state_rel_IMP_clock
    \\ Cases_on `s3.clock = 0` \\ gvs []
    \\ rename1 `do_opapp (REVERSE a) = SOME (env3,exp)`
    \\ Cases_on `evaluate env3 (dec_clock s3) [exp]` \\ rename1 `_ = (s4,r4)`
    \\ `r4 <> Rerr (Rabort Rtype_error)` by (strip_tac \\ gvs [])
    \\ imp_res_tac state_rel_dec_clock \\ imp_res_tac compile_exps_sing
    \\ fs [] \\ first_x_assum drule
    \\ rpt $ disch_then drule \\ simp [] \\ strip_tac
    \\ drule_all stop_exits_related \\ strip_tac \\ gvs [])
  \\ Cases_on `op = Src Eval` >- (
    gvs [evaluate_def, option_case_eq, pair_case_eq]
    \\ `LIST_REL v_rel (REVERSE a) (REVERSE v')` by simp []
    \\ drule_all do_eval_thm \\ strip_tac \\ gvs []
    \\ imp_res_tac state_rel_IMP_clock
    \\ gvs [bool_case_eq]
    \\ imp_res_tac state_rel_dec_clock
    \\ rename1 `evaluate_decs s4 decs`
    \\ Cases_on `evaluate_decs s4 decs` \\ rename1 `_ = (s5,r5)`
    \\ `r5 <> SOME (Rabort Rtype_error)` by (strip_tac \\ gvs [])
    \\ fs [] \\ first_x_assum drule
    \\ disch_then $ qspec_then `s_cfg` strip_assume_tac
    \\ Cases_on `r5` \\ gvs [OPTREL_def])
  \\ Cases_on `op = Src (ThunkOp ForceThunk)` >- (
    gvs [evaluate_def, AllCaseEqs(), dec_clock_def, PULL_EXISTS]
    >- (
      gvs [oneline dest_thunk_def, AllCaseEqs(), PULL_EXISTS, store_lookup_def]
      \\ rgs [Once v_rel_cases]
      \\ gvs [state_rel_def, LIST_REL_EL_EQN]
      \\ `sv_rel v_rel (Thunk Evaluated v) (EL n t2.refs)` by
        (qpat_x_assum `!n. n < LENGTH t2.refs ==> _` drule \\ rw [])
      \\ Cases_on `EL n t2.refs` \\ gvs [])
    >- (
      drule_all dest_thunk_thm \\ simp [] \\ strip_tac
      \\ simp [PULL_EXISTS]
      \\ imp_res_tac env_rel_AppUnit
      \\ first_x_assum $ qspecl_then [`0`,`F`,`[AppUnit (Var_local None «f»)]`,
           `1`,`<|v := [(«f»,w)]|>`,`t2`,`cfg`] mp_tac
      \\ simp [compile_AppUnit] \\ strip_tac
      \\ drule_all update_thunk_thm \\ strip_tac \\ simp [])
    >- (
      drule_all dest_thunk_thm \\ simp [] \\ strip_tac
      \\ simp [PULL_EXISTS]
      \\ imp_res_tac env_rel_AppUnit
      \\ Cases_on `evaluate <|v := [(«f»,v)]|> s3 [AppUnit (Var_local None «f»)]`
      \\ rename1 `_ = (s4,r4)`
      \\ `r4 <> Rerr (Rabort Rtype_error)` by (strip_tac \\ gvs [])
      \\ fs [] \\ first_x_assum $ qspecl_then
           [`0`,`F`,`[AppUnit (Var_local None «f»)]`,
            `1`,`<|v := [(«f»,w)]|>`,`t2`,`cfg`] mp_tac
      \\ simp [compile_AppUnit] \\ strip_tac
      \\ drule stop_exits_related \\ simp [] \\ disch_then drule_all
      \\ strip_tac \\ gvs []))
  \\ gvs [evaluate_def, option_case_eq, pair_case_eq]
  \\ drule_all do_app_thm_REVERSE \\ strip_tac \\ gvs []
  \\ Cases_on `r` \\ Cases_on `r2` \\ gvs []
  \\ rename1 `exc_rel _ e1 e2` \\ Cases_on `e1` \\ Cases_on `e2` \\ gvs []
QED

Resume compile_exps_evaluate[If]:
  qpat_x_assum `compile_exps _ _ = _` mp_tac
  \\ simp [compile_exp_def] \\ rpt (pairarg_tac \\ fs []) \\ strip_tac
  \\ gvs [MAX_LT] \\ imp_res_tac compile_exps_sing
  \\ Cases_on `evaluate env1 s1 [e1]` \\ rename1 `_ = (s3,r3)`
  \\ `r3 <> Rerr (Rabort Rtype_error)` by (strip_tac \\ gvs [evaluate_def])
  \\ fs []
  \\ first_x_assum drule_all \\ strip_tac
  \\ `?t3 r4. result_rel (LIST_REL v_rel) (raised_rel v_rel) r1 r4 /\
           state_rel s_cfg t1 t3 /\
           evaluate env2 s2 [If v8 y1 y2 y3] = (t3,r4)` by
    (reverse $ Cases_on `r3` \\ gvs [evaluate_def]
     \\ imp_res_tac evaluate_sing \\ gvs [option_case_eq]
     \\ drule_all do_if_helper \\ strip_tac
     \\ gvs [do_if_def, bool_case_eq]
     \\ first_x_assum drule_all \\ simp [])
  \\ `no_exit (If v8 e1 e2 e3)` by simp []
  \\ `~is_exit r4` by metis_tac [evaluate_related_not_exit]
  \\ simp [evaluate_cond_exp]
QED

Resume compile_exps_evaluate[Mat]:
  qpat_x_assum `compile_exps _ _ = _` mp_tac
  \\ simp [compile_exp_def] \\ rpt (pairarg_tac \\ fs []) \\ strip_tac
  \\ gvs [MAX_ADD_LESS] \\ imp_res_tac compile_exps_sing
  \\ imp_res_tac (DECIDE ``n + 2 < m ==> n < m:num``)
  \\ Cases_on `evaluate env1 s1 [e]` \\ rename1 `_ = (s3,r3)`
  \\ `r3 <> Rerr (Rabort Rtype_error)` by (strip_tac \\ gvs [evaluate_def])
  \\ fs []
  \\ first_x_assum drule_all \\ strip_tac
  \\ reverse $ Cases_on `r3` \\ gvs [evaluate_def]
  \\ imp_res_tac evaluate_sing \\ gvs [miscTheory.opt_bind_def]
  \\ rename1 `v_rel v w`
  \\ `can_pmatch_all s3 (MAP FST pes) v` by (CCONTR_TAC \\ gvs [])
  \\ gvs [] \\ first_x_assum irule
  \\ qabbrev_tac `k = MAX i'' j + 2`
  \\ `MAX i'' j + 4 = k + 2 /\ j < k /\ k <= N` by
    rw [Abbr`k`, MAX_DEF]
  \\ simp [] \\ irule_at Any compile_rows_ok_match
  \\ simp [PULL_EXISTS, miscTheory.opt_bind_def]
  \\ rpt $ first_assum $ irule_at Any
  \\ simp [evaluate_def, bind_exn_v_def, v_rel_rules]
  \\ qexists_tac `Conv (SOME (bind_tag,NONE)) []` \\ simp [v_rel_rules]
  \\ drule_all can_pmatch_all_thm \\ simp [] \\ strip_tac
  \\ irule env_rel_extra \\ metis_tac []
QED

Resume compile_exps_evaluate[Let]:
  qpat_x_assum `compile_exps _ _ = _` mp_tac
  \\ simp [compile_exp_def] \\ rpt (pairarg_tac \\ fs []) \\ strip_tac
  \\ gvs [MAX_LT] \\ imp_res_tac compile_exps_sing
  \\ Cases_on `evaluate env1 s1 [e1]` \\ rename1 `_ = (s3,r3)`
  \\ `r3 <> Rerr (Rabort Rtype_error)` by (strip_tac \\ gvs [evaluate_def])
  \\ fs []
  \\ first_x_assum drule_all \\ strip_tac
  \\ reverse $ Cases_on `r3` \\ gvs [evaluate_def]
  \\ imp_res_tac evaluate_sing \\ gvs []
  \\ first_x_assum irule \\ simp []
  \\ rpt $ first_assum $ irule_at Any
  \\ fs [env_rel_def, miscTheory.opt_bind_def]
  \\ CASE_TAC \\ simp [ALOOKUP_rel_cons]
QED

Resume compile_exps_evaluate[Letrec]:
  qpat_x_assum `compile_exps _ _ = _` mp_tac
  \\ simp [compile_exp_def] \\ rpt (pairarg_tac \\ fs []) \\ strip_tac
  \\ gvs [MAX_LT] \\ imp_res_tac compile_exps_sing
  \\ gvs [evaluate_def, bool_case_eq, MAP_MAP_o, o_DEF, UNCURRY, ETA_THM]
  \\ first_x_assum irule \\ simp []
  \\ rpt $ first_assum $ irule_at Any
  \\ fs [env_rel_def, build_rec_env_eq_MAP]
  \\ irule ALOOKUP_rel_append_suff
  \\ simp [UNCURRY, MAP_MAP_o, o_DEF]
  \\ irule ALOOKUP_rel_eq_fst
  \\ rw [LIST_REL_EL_EQN, EL_MAP, UNCURRY]
  \\ simp [Once v_rel_cases]
  \\ fs [ELIM_UNCURRY, MAX_LIST_LESS_EVERY, EVERY_MAP, env_rel_def]
  \\ rpt $ first_assum $ irule_at Any
  \\ qexists_tac `cfg` \\ gvs [EVERY_MEM]
QED

Resume compile_exps_evaluate[Tick]:
  qpat_x_assum `compile_exps _ _ = _` mp_tac
  \\ simp [compile_exp_def] \\ rpt (pairarg_tac \\ fs []) \\ strip_tac
  \\ gvs [] \\ imp_res_tac compile_exps_sing
  \\ Cases_on `evaluate env1 s1 [e]` \\ rename1 `_ = (s3,r3)`
  \\ `r3 <> Rerr (Rabort Rtype_error)` by (strip_tac \\ gvs [evaluate_def])
  \\ fs []
  \\ first_x_assum drule_all \\ strip_tac
  \\ `t2.clock = s3.clock` by fs [state_rel_def]
  \\ Cases_on `r3` \\ gvs [evaluate_def]
  \\ IF_CASES_TAC \\ gvs [state_rel_dec_clock]
QED

Resume compile_exps_evaluate[cons]:
  qpat_x_assum `compile_exps _ _ = _` mp_tac
  \\ ONCE_REWRITE_TAC [compile_exps_cons]
  \\ Cases_on `compile_exp cfg e1` \\ PairCases_on `r`
  \\ Cases_on `compile_exps cfg (e2::es)` \\ PairCases_on `r`
  \\ simp [] \\ strip_tac
  \\ gvs [MAX_LT] \\ imp_res_tac compile_exps_sing
  \\ Cases_on `evaluate env1 s1 [e1]` \\ rename1 `_ = (s3,r3)`
  \\ `r3 <> Rerr (Rabort Rtype_error)` by (strip_tac \\ gvs [evaluate_def])
  \\ fs []
  \\ first_x_assum drule_all \\ strip_tac
  \\ once_rewrite_tac [evaluate_cons]
  \\ reverse $ Cases_on `r3` \\ gvs [evaluate_def]
  \\ Cases_on `evaluate env1 s3 (e2::es)` \\ rename1 `_ = (s4,r4)`
  \\ `r4 <> Rerr (Rabort Rtype_error)` by (strip_tac \\ gvs [])
  \\ fs []
  \\ first_x_assum drule_all \\ strip_tac
  \\ Cases_on `r4` \\ gvs []
  \\ imp_res_tac evaluate_sing \\ gvs []
QED

Resume compile_exps_evaluate[match_cons]:
  Cases_on `g` \\ gvs [evaluate_def, compile_exp_def]
  \\ rpt (pairarg_tac \\ fs []) \\ gvs [ok_match_def]
  \\ Cases_on `ALL_DISTINCT (pat_bindings p)` \\ gvs []
  \\ `pmatch s1 p v [] <> Match_type_error` by (strip_tac \\ gvs [])
  \\ `match_rel N (pmatch s1 p v []) (pmatch s2 p w [])` by
    (irule pmatch_row_thm \\ metis_tac [])
  \\ (Cases_on `pmatch s1 p v []` \\ Cases_on `pmatch s2 p w []`
      \\ gvs [match_rel_def]
      >- (
        first_x_assum irule \\ rpt $ first_assum $ irule_at $ Pat `ok_match _ _ _ _ _ _ _`
        \\ gvs [can_pmatch_all_def] \\ metis_tac []))
  >- (
    gvs [ok_eval_def]
    \\ drule_all env_rel_agree \\ strip_tac
    \\ first_x_assum $ qspecl_then [`i'`,`sgx`,`[y]`,`N`,`env`,`s2`,`cfg`] mp_tac
    \\ simp [] \\ strip_tac
    \\ drule_all evaluate_related_not_exit \\ strip_tac \\ gvs [])
  \\ fs [PULL_FORALL]
  \\ drule_all env_rel_agree \\ strip_tac
  \\ Cases_on `evaluate <|v := a ++ env1.v|> s1 [x]` \\ rename1 `_ = (s3,r3)`
  \\ `r3 <> Rerr (Rabort Rtype_error)` by (strip_tac \\ gvs [])
  \\ first_x_assum $ qspecl_then
       [`s3`,`r3`,`h`,`sgg`,`[g1]`,`N`,`env`,`s2`,`cfg`] mp_tac
  \\ simp [] \\ strip_tac \\ rename1 `result_rel _ _ r3 r4`
  \\ drule_all evaluate_related_not_exit \\ strip_tac
  \\ reverse $ Cases_on `r3` \\ Cases_on `r4` \\ gvs []
  \\ imp_res_tac evaluate_sing \\ gvs []
  \\ rename1 `v_rel gv gw`
  \\ Cases_on `gv = Boolv T` \\ gvs [v_rel_Boolv]
  >- (
    gvs [ok_eval_def]
    \\ rename1 `agree j env3 _`
    \\ `env_rel N <|v := a ++ env1.v|> env3` by metis_tac [env_rel_agree]
    \\ first_x_assum $ qspecl_then [`i'`,`sgx`,`[y]`,`N`,`env3`,`t2`,`cfg`] mp_tac
    \\ simp [] \\ strip_tac
    \\ drule_all evaluate_related_not_exit \\ strip_tac \\ gvs [])
  \\ Cases_on `gv = Boolv F` \\ gvs [v_rel_Boolv, bool_case_eq]
  \\ drule_then (qspec_then `N` strip_assume_tac) compile_match_names_ok
  \\ fs []
  \\ first_x_assum irule
  \\ rpt $ first_assum $ irule_at $ Pat `ok_match _ _ _ _ _ _ _`
  \\ rpt $ first_assum $ irule_at Any
  \\ irule can_pmatch_all_thm \\ metis_tac []
QED

Resume compile_exps_evaluate[dec]:
  Cases_on `compile_exp cfg d` \\ PairCases_on `r`
  \\ rename1 `_ = (i,sg,y)` \\ gvs [compile_dec_def]
  \\ imp_res_tac compile_exps_sing
  \\ Cases_on `evaluate <|v := []|> s1 [d]` \\ rename1 `_ = (s3,r3)`
  \\ `r3 <> Rerr (Rabort Rtype_error)` by (strip_tac \\ gvs [evaluate_def])
  \\ fs []
  \\ first_x_assum $ qspecl_then
       [`i`,`sg`,`[y]`,`i+1`,`<|v := []|>`,`s2`,`cfg`] mp_tac
  \\ simp [env_rel_def, ALOOKUP_rel_empty] \\ strip_tac
  \\ simp [evaluate_def] \\ gvs [evaluate_def]
  \\ Cases_on `r3` \\ gvs []
  >- (
    imp_res_tac evaluate_sing
    \\ gvs [AllCaseEqs(), OPTREL_def, Unitv_def, v_rel_l_cases])
  \\ rename1 `exc_rel _ e1 e2` \\ Cases_on `e1` \\ gvs []
  \\ rename1 `raised_rel _ x1 x2` \\ Cases_on `x1` \\ Cases_on `x2`
  \\ gvs [OPTREL_def]
QED

Resume compile_exps_evaluate[decs_cons]:
  Cases_on `evaluate_dec s1 d` \\ rename1 `_ = (s3,r3)`
  \\ `r3 <> SOME (Rabort Rtype_error)` by (strip_tac \\ gvs [evaluate_def])
  \\ fs []
  \\ first_x_assum drule
  \\ disch_then $ qspec_then `cfg` strip_assume_tac
  \\ Cases_on `r3` \\ gvs [evaluate_def, OPTREL_def]
QED

Finalise compile_exps_evaluate;

Theorem compile_decs_eval_sim:
  install_conf_rel cfg ic1 ic2 ==>
  eval_sim ffi pe prog prog' ic1 ic2
    (\decs decs'. EVERY no_exit decs /\ MAP (compile_dec cfg2) decs = decs') F
Proof
  simp [eval_sim_def]
  \\ rpt strip_tac
  \\ qexists_tac `0`
  \\ simp []
  \\ drule (last (CONJUNCTS compile_exps_evaluate))
  \\ simp []
  \\ imp_res_tac state_rel_initial_state
  \\ disch_then (qspecl_then
    [`cfg`, `initial_state ffi k ic2 pe`, `cfg2`] mp_tac)
  \\ simp [state_rel_initial_state]
  \\ rw []
  \\ fs [OPTREL_def]
  \\ rw []
  \\ fs [state_rel_def]
QED

Theorem compile_decs_semantics:
  install_conf_rel cfg ic1 ic2 /\ EVERY no_exit prog /\
  semantics ic1 ffi pe prog <> Fail ==>
  semantics ic1 ffi pe prog =
  semantics ic2 ffi pe (MAP (compile_dec cfg1) prog)
Proof
  rw []
  \\ irule (DISCH_ALL (MATCH_MP (hd (RES_CANON IMP_semantics_eq))
        (UNDISCH_ALL compile_decs_eval_sim)))
  \\ simp []
  \\ metis_tac []
QED


(* set_globals, esgc_free and no_Mat *)

(* The code that the pattern-match compiler makes itself is harmless. The
   lemmas below are for any property of expressions with this shape. *)
Definition code_pred_def:
  code_pred P <=>
    (!t a b c. P (If t a b c) <=> P a /\ P b /\ P c) /\
    (!t v a b. P a /\ P b ==> P (Let t v a b)) /\
    (!t xs a b. P a /\ P b ==> P (Join t xs a b)) /\
    (!t n es. EVERY P es ==> P (Exit t n es)) /\
    (!t op es. op_gbag op = {||} /\ EVERY P es ==> P (App t op es)) /\
    (!t tag es. EVERY P es ==> P (Con t tag es)) /\
    (!t l. P (Lit t l)) /\
    (!t v. P (Var_local t v))
End

Theorem code_pred_thms:
  code_pred (\e. set_globals e = {||}) /\
  code_pred esgc_free /\
  code_pred no_Mat
Proof
  simp [code_pred_def, elist_globals_eq_empty, EVERY_MEM]
  \\ metis_tac []
QED

Theorem code_pred_SmartIf:
  code_pred P /\ P a /\ P b /\ P c ==> P (SmartIf t a b c)
Proof
  rw [SmartIf_thm] \\ fs [code_pred_def]
QED

Theorem code_pred_Bool:
  code_pred P ==> P (Bool t b)
Proof
  rw [Bool_def] \\ fs [code_pred_def]
QED

Theorem code_pred_path_exp:
  !pos. code_pred P /\ P v ==> P (path_exp t v pos)
Proof
  Induct \\ rw [path_exp_def] \\ fs [code_pred_def, op_gbag_def]
QED

Theorem code_pred_form_exp:
  !f. code_pred P /\ P v ==> P (form_exp t v f)
Proof
  Induct \\ rw [form_exp_def, code_pred_Bool]
  \\ simp [code_pred_SmartIf, code_pred_Bool]
  \\ rename1 `test_exp t test _` \\ Cases_on `test`
  \\ drule_all code_pred_path_exp \\ strip_tac
  \\ fs [test_exp_def, code_pred_def, op_gbag_def]
QED

Theorem code_pred_FOLDR_Let[local]:
  code_pred P /\ P x /\ P e ==>
  P (FOLDR (\((j,nm),_) exp. Let t (SOME nm) (App t (El j) [x]) exp) e ys)
Proof
  strip_tac \\ Induct_on `ys` \\ simp [FORALL_PROD]
  \\ fs [code_pred_def, op_gbag_def]
QED

Theorem code_pred_compile_pat_bindings:
  !t i m exp.
    code_pred P /\ P exp /\ EVERY (\(_,_,x). P x) m ==>
    P (SND (compile_pat_bindings t i m exp))
Proof
  ho_match_mp_tac compile_pat_bindings_ind
  \\ rw [compile_pat_bindings_def]
  \\ rpt (pairarg_tac \\ fs [])
  >~ [`FOLDR`]
  >- (
    irule code_pred_FOLDR_Let \\ simp []
    \\ first_x_assum irule
    \\ fs [EVERY_MAP, ELIM_UNCURRY, code_pred_def])
  \\ fs [code_pred_def, op_gbag_def]
QED

Theorem atom_exp_set_globals:
  atom_exp e ==> set_globals e = {||}
Proof
  Cases_on `e` \\ simp [atom_exp_def, NULL_EQ]
  \\ rename1 `App _ op _` \\ Cases_on `op` \\ simp [atom_exp_def, op_gbag_def]
  \\ rw [NULL_EQ] \\ simp []
QED

Theorem small_exp_set_globals:
  small_exp e ==> set_globals e = {||}
Proof
  Cases_on `e` \\ rw [small_exp_def, atom_exp_def]
  \\ fs [elist_globals_eq_empty, EVERY_MEM, atom_exp_set_globals]
  \\ rename1 `op_gbag op` \\ Cases_on `op` \\ fs [op_gbag_def]
QED

(* the parts of a row that its leaf copies *)
Definition leaf_ok_def:
  leaf_ok P late (k:num option,p:pat,g,e) <=>
    (k = NONE ==> P e) /\ (late ==> !ge. g = SOME ge /\ k = NONE ==> P ge)
End

Definition no_try_def:
  no_try (dTry n p d) = F /\
  no_try (dTest f d1 d2) = (no_try d1 /\ no_try d2) /\
  no_try _ = T
End

Theorem code_pred_fail_exp:
  code_pred P /\ (!e. fail = SOME e ==> P e) ==> P (fail_exp t fail n)
Proof
  rw [fail_exp_def] \\ CASE_TAC \\ fs [code_pred_def]
QED

Theorem oEL_IMP_MEM[local]:
  oEL n xs = SOME x ==> MEM x xs
Proof
  rw [oEL_THM] \\ simp [EL_MEM]
QED

Theorem code_pred_body_exp:
  code_pred P /\ (!e. fail = SOME e ==> P e) /\ P e /\
  (late ==> !ge. g = SOME ge ==> P ge) ==>
  P (body_exp t late fail n g e)
Proof
  rw [body_exp_def]
  \\ `P (fail_exp t fail n)` by simp [code_pred_fail_exp]
  \\ Cases_on `g` \\ Cases_on `late` \\ fs [code_pred_def]
QED

Theorem code_pred_leaf_exp:
  code_pred P /\ (!e. fail = SOME e ==> P e) /\ EVERY (leaf_ok P late) rows ==>
  P (leaf_exp t late fail m n rows j)
Proof
  rw [leaf_exp_def]
  \\ Cases_on `oEL n rows`
  >- fs [code_pred_def]
  \\ drule oEL_IMP_MEM \\ fs [EVERY_MEM] \\ strip_tac
  \\ first_x_assum drule \\ rename1 `oEL _ _ = SOME row`
  \\ PairCases_on `row` \\ Cases_on `row0`
  \\ simp [leaf_ok_def] \\ rw []
  >- (irule code_pred_body_exp \\ simp [])
  \\ fs [code_pred_def, EVERY_MAP]
QED

Theorem code_pred_tree_exp:
  !d.
    code_pred P /\ (!e. fail = SOME e ==> P e) /\ P v /\
    EVERY (leaf_ok P late) rows /\
    (~no_try d ==> EVERY (\(k,p,g,e). !ge. g = SOME ge ==> P ge) rows) ==>
    P (tree_exp t i v late fail m rows d)
Proof
  Induct \\ rw [tree_exp_def, no_try_def] \\ fs []
  >- simp [compile_pat_rhs_def, code_pred_compile_pat_bindings, code_pred_leaf_exp]
  >- simp [code_pred_fail_exp]
  >- (
    rename1 `leaf_exp t late fail m k rows 1`
    \\ `P (guard_exp t rows k)` by
      (rw [guard_exp_def] \\ Cases_on `oEL k rows`
       >- fs [code_pred_def]
       \\ drule oEL_IMP_MEM \\ fs [EVERY_MEM] \\ strip_tac
       \\ rename1 `oEL _ _ = SOME row`
       \\ `P (Con t NONE [])` by fs [code_pred_def]
       \\ PairCases_on `row` \\ Cases_on `row2` \\ simp []
       \\ first_x_assum drule \\ simp [])
    \\ `P (leaf_exp t late fail m k rows 1)` by simp [code_pred_leaf_exp]
    \\ `P (Exit t 0 [])` by fs [code_pred_def]
    \\ simp [compile_pat_rhs_def]
    \\ qmatch_goalsub_abbrev_tac `SND (compile_pat_bindings _ _ m1 x1)`
    \\ `P (SND (compile_pat_bindings t (i+1) m1 x1))` by
      (irule code_pred_compile_pat_bindings \\ fs [Abbr`m1`, Abbr`x1`]
       \\ fs [code_pred_def])
    \\ fs [code_pred_def])
  \\ irule code_pred_SmartIf \\ simp [code_pred_form_exp]
QED

Theorem code_pred_joins_exp:
  !rows x.
    code_pred P /\ (!e. fail = SOME e ==> P e) /\ P x /\
    EVERY P (row_exps (MAP SND rows)) ==>
    P (joins_exp t late fail m rows x)
Proof
  Induct \\ simp [joins_exp_def, FORALL_PROD] \\ rw []
  \\ rename1 `row_exps ((_,g,e)::_)`
  \\ `P e /\ (!ge. g = SOME ge ==> P ge) /\ EVERY P (row_exps (MAP SND rows))` by
    (Cases_on `g` \\ fs [])
  \\ CASE_TAC \\ simp []
  \\ last_x_assum irule \\ simp []
  \\ qmatch_goalsub_abbrev_tac `Join _ _ b1`
  \\ `P b1` by
    (fs [Abbr`b1`] \\ irule code_pred_body_exp \\ simp [])
  \\ fs [code_pred_def]
QED

Theorem MAP_SND_share_rows:
  !rows n k. MAP SND (share_rows late d n k rows) = rows
Proof
  Induct \\ simp [share_rows_def, FORALL_PROD] \\ rw []
QED

Theorem leaf_ok_share_rows:
  !rows n k.
    EVERY P (row_exps rows) ==>
    EVERY (leaf_ok P late) (share_rows late d n k rows)
Proof
  Induct \\ simp [share_rows_def, FORALL_PROD] \\ rw []
  \\ rename1 `row_exps ((_,g,e)::_)` \\ Cases_on `g` \\ fs [leaf_ok_def]
QED

Theorem code_pred_rows_exp:
  code_pred P /\ (!e. fail = SOME e ==> P e) /\ P v /\
  EVERY P (row_exps rows) ==>
  P (rows_exp t i v late fail rows d)
Proof
  rw [rows_exp_def] \\ irule code_pred_joins_exp
  \\ simp [MAP_SND_share_rows]
  \\ irule code_pred_tree_exp \\ simp [leaf_ok_share_rows]
  \\ strip_tac
  \\ `EVERY (\(p,g,e). !ge. g = SOME ge ==> P ge) rows` by
    (qpat_x_assum `EVERY P _` mp_tac \\ rpt $ pop_assum kall_tac
     \\ Induct_on `rows` \\ simp [FORALL_PROD]
     \\ rpt gen_tac \\ rename1 `row_exps ((_,g,_)::_)`
     \\ Cases_on `g` \\ simp [])
  \\ `EVERY (\(p,g,e). !ge. g = SOME ge ==> P ge)
        (MAP SND (share_rows late d 0 0 rows))` by simp [MAP_SND_share_rows]
  \\ fs [EVERY_MAP, ELIM_UNCURRY]
QED

Theorem code_pred_split_exp:
  !rss.
    code_pred P /\ P v /\ P e /\ EVERY P (row_exps (FLAT rss)) ==>
    P (split_exp t i v e rss)
Proof
  Induct \\ rw [split_exp_def, late_exp_def]
  \\ fs [row_exps_append]
  >- (irule code_pred_rows_exp \\ simp [])
  \\ qmatch_goalsub_abbrev_tac `rows_exp _ _ _ _ _ _ d`
  \\ `P (rows_exp t i v T NONE h d)` by simp [code_pred_rows_exp]
  \\ fs [code_pred_def]
QED

Theorem code_pred_compile_rows:
  code_pred P /\ P v /\ P e /\ EVERY P (row_exps rows) ==>
  P (compile_rows cfg sg t i v e rows)
Proof
  rw [compile_rows_def, match_exp_def]
  \\ `P (split_exp t i v e (split_rows rows))` by
    simp [code_pred_split_exp, split_rows_correct]
  \\ rpt CASE_TAC \\ simp [code_pred_rows_exp]
QED

Theorem code_pred_shift_exit:
  code_pred P /\ shift_exit e = SOME e1 /\ P e ==> P e1
Proof
  rw [shift_exit_def, AllCaseEqs()] \\ fs [code_pred_def]
QED

Theorem code_pred_push_if:
  !t c x y. code_pred P /\ P c /\ P x /\ P y ==> P (push_if t c x y)
Proof
  ho_match_mp_tac push_if_ind \\ rw [push_if_def, code_pred_SmartIf]
  \\ `P (Exit t 0 []) /\ (!a b. P a /\ P b ==> P (Join t [] a b)) /\
      (!t a b c. P (If t a b c) <=> P a /\ P b /\ P c)` by fs [code_pred_def]
  \\ `!b. P (if b then x else y)` by rw []
  \\ fs [] \\ rpt CASE_TAC \\ fs []
  \\ `!e e1. shift_exit e = SOME e1 /\ P e ==> P e1` by
    metis_tac [code_pred_shift_exit]
  \\ metis_tac []
QED

Theorem code_pred_cond_exp:
  code_pred P /\ P c /\ P x /\ P y ==> P (cond_exp t sg c x y)
Proof
  rw [cond_exp_def, code_pred_SmartIf]
  \\ `!n. P (Exit t n [])` by fs [code_pred_def]
  \\ `!a b. P a /\ P b ==> P (Join t [] a b)` by fs [code_pred_def]
  \\ rpt (pairarg_tac \\ fs []) \\ rw []
  \\ simp [code_pred_push_if]
QED

Theorem SUB_BAG_2:
  x ≤ y /\ x' ≤ y' ==>
  x ⊎ x' ≤ y ⊎ y'
Proof
  metis_tac [SUB_BAG_UNION]
QED

Theorem no_guard_assume_rows[local]:
  !rows. EVERY (\(f,g,n,p). ~g) (assume_rows b pos test rows) <=>
         EVERY (\(f,g,n,p). ~g) rows
Proof
  Induct \\ simp [assume_rows_def, FORALL_PROD]
QED

Theorem no_try_comp:
  !fuel rows d k.
    comp fuel rows = SOME (d,k) /\ EVERY (\(f,g,n,p). ~g) rows ==> no_try d
Proof
  ho_match_mp_tac comp_ind \\ rw [comp_def] \\ fs [no_try_def]
  \\ gvs [AllCaseEqs(), no_try_def, no_guard_assume_rows]
QED

Theorem no_try_seq:
  !rows. no_try (seq rows)
Proof
  Induct \\ simp [seq_def, no_try_def, FORALL_PROD] \\ rw [no_try_def]
QED

Theorem set_globals_body_exp:
  (!e. fail = SOME e ==> set_globals e = {||}) ==>
  set_globals (body_exp t late fail n g e) ≤ elist_globals (row_exps [(p,g,e)])
Proof
  rw [body_exp_def]
  \\ `set_globals (fail_exp t fail n) = {||}` by
    (rw [fail_exp_def] \\ CASE_TAC \\ fs [])
  \\ Cases_on `g` \\ rw [SUB_BAG_LEQ, BAG_UNION]
QED

Theorem set_globals_joins_exp:
  !rows x.
    (!e. fail = SOME e ==> set_globals e = {||}) ==>
    set_globals (joins_exp t late fail m rows x) ≤
    set_globals x ⊎
    elist_globals (row_exps (MAP SND (FILTER (\(k,r). IS_SOME k) rows)))
Proof
  Induct >- simp [joins_exp_def]
  \\ simp [FORALL_PROD] \\ rpt strip_tac
  \\ rename1 `joins_exp _ _ _ _ ((k,p,g,e)::rows) _`
  \\ Cases_on `k` \\ simp [joins_exp_def]
  \\ qmatch_goalsub_abbrev_tac `(p,g,e)::rows1`
  \\ `elist_globals (row_exps ((p,g,e)::rows1)) =
      elist_globals (row_exps [(p,g,e)]) ⊎ elist_globals (row_exps rows1)` by
    (Cases_on `g` \\ simp [ASSOC_BAG_UNION])
  \\ pop_assum $ rewrite_tac o single
  \\ irule SUB_BAG_TRANS \\ first_x_assum $ irule_at Any
  \\ simp [SUB_BAG_LEQ, BAG_UNION]
  \\ rename1 `body_exp _ _ _ n _ _`
  \\ drule_then (qspecl_then [`t`,`p`,`n`,`late`,`g`,`e`] mp_tac) set_globals_body_exp
  \\ simp [SUB_BAG_LEQ] \\ strip_tac \\ qx_gen_tac `z`
  \\ pop_assum $ qspec_then `z` mp_tac \\ simp []
QED

Theorem set_globals_FOLDR_Let[local]:
  set_globals x = {||} ==>
  set_globals
    (FOLDR (\((j,nm),_) exp. Let t (SOME nm) (App t (El j) [x]) exp) e ys) =
  set_globals e
Proof
  strip_tac \\ Induct_on `ys` \\ simp [FORALL_PROD, op_gbag_def]
QED

Theorem set_globals_compile_pat_bindings:
  !t i m exp.
    EVERY (\(_,_,x). set_globals x = {||}) m ==>
    set_globals (SND (compile_pat_bindings t i m exp)) = set_globals exp
Proof
  ho_match_mp_tac compile_pat_bindings_ind
  \\ rw [compile_pat_bindings_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ fs [set_globals_FOLDR_Let, op_gbag_def, EVERY_MAP, ELIM_UNCURRY]
QED

(* how many times x is initialised by copies of rows in the leaves of d *)
Definition leaf_globals_def:
  leaf_globals d n [] x = 0:num /\
  leaf_globals d n ((k:num option,r)::rows) x =
    (if IS_SOME k then 0 else uses n d * elist_globals (row_exps [r]) x) +
    leaf_globals d (n+1) rows x
End

Theorem leaf_globals_dTest:
  !rows n. leaf_globals (dTest f d1 d2) n rows x =
           leaf_globals d1 n rows x + leaf_globals d2 n rows x
Proof
  Induct \\ simp [leaf_globals_def, FORALL_PROD]
  \\ rw [uses_def, RIGHT_ADD_DISTRIB]
QED

Theorem leaf_globals_dLeaf:
  !rows n j r.
    oEL j rows = SOME (NONE,r) ==>
    elist_globals (row_exps [r]) x ≤ leaf_globals (dLeaf (n+j) p) n rows x
Proof
  Induct \\ simp [oEL_def, leaf_globals_def, FORALL_PROD]
  \\ rw [] \\ gvs [uses_def]
  \\ first_x_assum drule
  \\ disch_then $ qspec_then `n+1` mp_tac \\ simp []
QED

Theorem set_globals_leaf_exp:
  (!e. fail = SOME e ==> set_globals e = {||}) ==>
  set_globals (leaf_exp t late fail m n rows j) x ≤ leaf_globals (dLeaf n p) 0 rows x
Proof
  rw [leaf_exp_def] \\ Cases_on `oEL n rows` \\ simp [EMPTY_BAG]
  \\ rename1 `_ = SOME row` \\ PairCases_on `row` \\ Cases_on `row0` \\ simp []
  >- (
    drule leaf_globals_dLeaf
    \\ disch_then $ qspecl_then [`x`,`p`,`0`] mp_tac
    \\ drule_then (qspecl_then [`t`,`row1`,`m+j`,`late`,`row2`,`row3`] mp_tac)
         set_globals_body_exp
    \\ simp [SUB_BAG_LEQ] \\ disch_then $ qspec_then `x` mp_tac \\ simp [])
  \\ qmatch_goalsub_abbrev_tac `elist_globals es`
  \\ `elist_globals es = {||}` by
    simp [Abbr`es`, elist_globals_eq_empty, MEM_MAP, PULL_EXISTS]
  \\ simp [EMPTY_BAG]
QED

Theorem set_globals_tree_exp:
  !d.
    (!e. fail = SOME e ==> set_globals e = {||}) /\ set_globals v = {||} /\
    no_try d ==>
    set_globals (tree_exp t i v late fail m rows d) x ≤ leaf_globals d 0 rows x
Proof
  Induct \\ rw [tree_exp_def, no_try_def] \\ fs []
  >- simp [compile_pat_rhs_def, set_globals_compile_pat_bindings, set_globals_leaf_exp]
  >- (rw [fail_exp_def] \\ CASE_TAC \\ fs [EMPTY_BAG])
  \\ rename1 `form_exp t v f`
  \\ `set_globals (form_exp t v f) = {||}` by
    (qspec_then `\e. set_globals e = {||}` mp_tac (Q.GEN `P` code_pred_form_exp)
     \\ simp [code_pred_thms])
  \\ rw [SmartIf_thm, leaf_globals_dTest, BAG_UNION] \\ simp [EMPTY_BAG]
QED

Theorem elist_globals_row_exps_cons:
  elist_globals (row_exps (r::rows)) x =
  elist_globals (row_exps [r]) x + elist_globals (row_exps rows) x
Proof
  PairCases_on `r` \\ Cases_on `r1` \\ simp [BAG_UNION, EMPTY_BAG]
QED

Theorem leaf_globals_share_rows:
  !rows n k.
    leaf_globals d n (share_rows T d n k rows) x +
    elist_globals (row_exps (MAP SND (FILTER (\(k,r). IS_SOME k)
      (share_rows T d n k rows)))) x ≤
    elist_globals (row_exps rows) x
Proof
  Induct \\ simp [share_rows_def, leaf_globals_def, FORALL_PROD]
  \\ qx_genl_tac [`p`,`g`,`e`,`n`,`k`]
  \\ once_rewrite_tac [elist_globals_row_exps_cons]
  \\ reverse IF_CASES_TAC
  >- (
    simp [leaf_globals_def, Once elist_globals_row_exps_cons]
    \\ first_x_assum $ qspecl_then [`n+1`,`k+1`] mp_tac \\ simp [])
  \\ simp [leaf_globals_def]
  \\ `uses n d * elist_globals (row_exps [(p,g,e)]) x ≤
      elist_globals (row_exps [(p,g,e)]) x` by
    (fs []
     >- fs [small_exp_set_globals, EMPTY_BAG]
     \\ `uses n d = 0 \/ uses n d = 1` by decide_tac \\ simp [])
  \\ first_x_assum $ qspecl_then [`n+1`,`k`] mp_tac \\ simp []
QED

Theorem set_globals_rows_exp:
  (!e. fail = SOME e ==> set_globals e = {||}) /\ set_globals v = {||} /\
  no_try d ==>
  set_globals (rows_exp t i v T fail rows d) ≤ elist_globals (row_exps rows)
Proof
  rw [rows_exp_def, SUB_BAG_LEQ]
  \\ qmatch_goalsub_abbrev_tac `joins_exp _ _ _ m rows1 e1`
  \\ drule set_globals_joins_exp
  \\ disch_then $ qspecl_then [`t`,`m`,`T`,`rows1`,`e1`] mp_tac
  \\ simp [SUB_BAG_LEQ, BAG_UNION] \\ disch_then $ qspec_then `x` assume_tac
  \\ `set_globals e1 x ≤ leaf_globals d 0 rows1 x` by
    simp [Abbr`e1`, set_globals_tree_exp]
  \\ qspecl_then [`rows`,`0`,`0`] mp_tac leaf_globals_share_rows
  \\ simp []
QED

Theorem set_globals_late_exp:
  (!e. fail = SOME e ==> set_globals e = {||}) /\ set_globals v = {||} ==>
  set_globals (late_exp t i v fail rows) ≤ elist_globals (row_exps rows)
Proof
  rw [late_exp_def] \\ irule set_globals_rows_exp \\ simp []
  \\ CASE_TAC \\ simp [no_try_seq]
  \\ CASE_TAC \\ drule no_try_comp \\ simp [seq_guards]
QED

Theorem set_globals_split_exp:
  !rss.
    set_globals e = {||} /\ set_globals v = {||} ==>
    set_globals (split_exp t i v e rss) ≤ elist_globals (row_exps (FLAT rss))
Proof
  Induct \\ rw [split_exp_def]
  >- fs [NULL_EQ, set_globals_late_exp]
  \\ fs [row_exps_append, elist_globals_append]
  \\ CONV_TAC (RAND_CONV (REWR_CONV COMM_BAG_UNION))
  \\ irule SUB_BAG_2 \\ simp [set_globals_late_exp]
QED

Theorem set_globals_compile_rows:
  set_globals e = {||} /\ set_globals v = {||} /\
  (~sg ==> elist_globals (row_exps rows) = {||}) ==>
  set_globals (compile_rows cfg sg t i v e rows) ≤ elist_globals (row_exps rows)
Proof
  strip_tac \\ Cases_on `sg`
  >- (
    simp [compile_rows_def, match_exp_def]
    \\ metis_tac [set_globals_split_exp, split_rows_correct])
  \\ qspec_then `\e. set_globals e = {||}` mp_tac
       (code_pred_compile_rows |> Q.INST [`sg`|->`F`] |> Q.GEN `P`)
  \\ fs [code_pred_thms, elist_globals_eq_empty, EVERY_MEM]
QED

Theorem set_globals_cond_exp:
  (~sg ==> set_globals c = {||} /\ set_globals x = {||} /\ set_globals y = {||}) ==>
  set_globals (cond_exp t sg c x y) ≤
  set_globals c ⊎ set_globals x ⊎ set_globals y
Proof
  strip_tac \\ Cases_on `sg`
  >- rw [cond_exp_def, SmartIf_thm, SUB_BAG_LEQ, BAG_UNION]
  \\ qspec_then `\e. set_globals e = {||}` mp_tac
       (code_pred_cond_exp |> Q.INST [`sg`|->`F`] |> Q.GEN `P`)
  \\ fs [code_pred_thms]
QED

Theorem compile_exp_set_globals:
  (!cfg exp N sg exp'. compile_exp cfg exp = (N, sg, exp') ==>
    set_globals exp' ≤ set_globals exp) /\
  (!cfg exps N sg exps'. compile_exps cfg exps = (N, sg, exps') ==>
    elist_globals exps' ≤ elist_globals exps) /\
  (!cfg m N sg m'. compile_match cfg m = (N, sg, m') ==>
    elist_globals (row_exps m') ≤ elist_globals (row_exps m))
Proof
  ho_match_mp_tac compile_exp_ind
  \\ rw [compile_exp_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ gvs [elist_globals_REVERSE, SUB_BAG_2]
  \\ imp_res_tac compile_exp_set_globals_tup
  >~ [`cond_exp`]
  >- (
    irule SUB_BAG_TRANS \\ irule_at (Pos hd) set_globals_cond_exp
    \\ simp [SUB_BAG_2] \\ metis_tac [SUB_BAG_EMPTY])
  >~ [`SND o SND`]
  >- (
    irule SUB_BAG_2 \\ simp []
    \\ qpat_x_assum `!a b exp. MEM _ _ ==> _` mp_tac
    \\ rpt $ pop_assum kall_tac
    \\ Induct_on `fs` \\ simp [FORALL_PROD] \\ rw []
    \\ irule SUB_BAG_2 \\ conj_tac
    >- (
      rename1 `compile_exp cfg e1` \\ Cases_on `compile_exp cfg e1`
      \\ rename1 `_ = (_,r)` \\ Cases_on `r` \\ fs []
      \\ metis_tac [])
    \\ first_x_assum irule \\ metis_tac [])
  \\ irule SUB_BAG_2 \\ simp []
  \\ irule SUB_BAG_TRANS \\ irule_at (Pos hd) set_globals_compile_rows
  \\ simp [] \\ metis_tac [SUB_BAG_EMPTY]
QED

Theorem compile_decs_elist_globals:
  !decs.
    elist_globals (MAP (compile_dec cfg) decs) ≤ elist_globals decs
Proof
  Induct \\ rw [compile_dec_def] \\ irule SUB_BAG_2 \\ simp []
  \\ metis_tac [compile_exp_set_globals, PAIR]
QED

Theorem compile_exp_esgc_free:
  (!cfg exp N sg exp'.
    compile_exp cfg exp = (N, sg, exp') /\ esgc_free exp ==> esgc_free exp') /\
  (!cfg exps N sg exps'.
    compile_exps cfg exps = (N, sg, exps') /\ EVERY esgc_free exps ==>
    EVERY esgc_free exps') /\
  (!cfg m N sg m'.
    compile_match cfg m = (N, sg, m') /\ EVERY esgc_free (row_exps m) ==>
    EVERY esgc_free (row_exps m'))
Proof
  ho_match_mp_tac compile_exp_ind
  \\ rw [compile_exp_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ gvs [EVERY_REVERSE, code_pred_cond_exp, code_pred_compile_rows, code_pred_thms]
  >~ [`SND o SND`]
  >- (
    fs [elist_globals_eq_empty, MEM_MAP, PULL_EXISTS, FORALL_PROD] \\ rw []
    \\ rename1 `compile_exp cfg e1` \\ Cases_on `compile_exp cfg e1`
    \\ rename1 `_ = (_,r)` \\ Cases_on `r` \\ fs []
    \\ metis_tac [compile_exp_set_globals, SUB_BAG_EMPTY])
  \\ metis_tac [compile_exp_set_globals, SUB_BAG_EMPTY]
QED

Theorem compile_decs_esgc_free:
  !decs.
    EVERY esgc_free decs ==> EVERY esgc_free (MAP (compile_dec cfg) decs)
Proof
  Induct \\ rw [compile_dec_def] \\ metis_tac [compile_exp_esgc_free, PAIR]
QED

Theorem compile_exp_no_Mat:
  (!cfg exp N sg exp'.
    compile_exp cfg exp = (N, sg, exp') ==> no_Mat exp') /\
  (!cfg exps N sg exps'.
    compile_exps cfg exps = (N, sg, exps') ==> EVERY no_Mat exps') /\
  (!cfg m N sg m'.
    compile_match cfg m = (N, sg, m') ==> EVERY no_Mat (row_exps m'))
Proof
  ho_match_mp_tac compile_exp_ind
  \\ rw [compile_exp_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ gvs [EVERY_REVERSE, code_pred_cond_exp, code_pred_compile_rows, code_pred_thms]
  \\ rw [EVERY_MEM, MEM_MAP, EXISTS_PROD] \\ simp []
  \\ metis_tac [PAIR]
QED

Theorem compile_decs_no_Mat:
  !decs. no_Mat_decs (MAP (compile_dec cfg) decs)
Proof
  Induct \\ rw [compile_dec_def] \\ metis_tac [compile_exp_no_Mat, PAIR]
QED
