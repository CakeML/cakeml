(*
  Properties about flatLang and its semantics
*)
Theory flatProps
Ancestors
  flatLang flatSem raised lprefix_lub[qualified]
  semanticPrimitivesProps[qualified] evaluateProps[qualified]
Libs
  preamble

val _ = temp_delsimps ["lift_disj_eq", "lift_imp_disj"]

val _ = temp_tight_equality ();

Theorem ctor_same_type_OPTREL:
   ∀c1 c2. ctor_same_type c1 c2 ⇔ OPTREL (inv_image $= SND) c1 c2
Proof
  Cases \\ Cases \\ simp[OPTREL_def,ctor_same_type_def]
  \\ rename1`_ (SOME p1) (SOME p2)`
  \\ Cases_on`p1` \\ Cases_on`p2`
  \\ EVAL_TAC
QED

Theorem pats_bindings_FLAT_MAP:
  ∀ps. pats_bindings ps = FLAT (REVERSE (MAP (λp. pat_bindings p) ps))
Proof
  Induct
  \\ rw[flatLangTheory.pat_bindings_def, FLAT_APPEND]
QED

val s =  ``s:('c,'ffi) state``
val st = ``st:('c,'ffi) state``
val st' = ``st':('d,'ffi) state``

Theorem pmatch_state:
  (∀ ^st p v l ^st' res .
    pmatch st p v l = res ∧
    st.refs = st'.refs
  ⇒ pmatch st' p v l = res) ∧
  (∀ ^st p vs l ^st' res .
    pmatch_list st p vs l = res ∧
    st.refs = st'.refs
  ⇒ pmatch_list st' p vs l = res)
Proof
  ho_match_mp_tac pmatch_ind >>
  rw[pmatch_def] >>
  EVERY_CASE_TAC >> fs[] >> res_tac >> fs []
QED

Theorem pmatch_extend:
   (! ^s p v env env' env''.
    pmatch s p v env = Match env'
    ⇒
    ?env''. env' = env'' ++ env ∧ MAP FST env'' = pat_bindings p) ∧
   (! ^s ps vs env env' env''.
    pmatch_list s ps vs env = Match env'
    ⇒
    ?env''. env' = env'' ++ env ∧ MAP FST env'' = pats_bindings ps)
Proof
  ho_match_mp_tac pmatch_ind >>
  srw_tac[][flatLangTheory.pat_bindings_def, pmatch_def] >>
  every_case_tac >>
  full_simp_tac(srw_ss())[] >>
  srw_tac[][] >>
  res_tac >>
  rfs [] >>
  fs []
QED

Theorem pmatch_bindings:
   (∀ ^s p v env r.
      flatSem$pmatch s p v env = Match r
      ⇒
      MAP FST r = pat_bindings p ++ MAP FST env) ∧
   ∀ ^s ps vs env r.
     flatSem$pmatch_list s ps vs env = Match r
     ⇒
     MAP FST r = pats_bindings ps ++ MAP FST env
Proof
  ho_match_mp_tac flatSemTheory.pmatch_ind >>
  rw [pmatch_def, flatLangTheory.pat_bindings_def] >>
  gvs [AllCaseEqs()]
QED

Theorem pmatch_length:
   ∀ ^s p v env r.
      flatSem$pmatch s p v env = Match r
      ⇒
      LENGTH r = LENGTH (pat_bindings p) + LENGTH env
Proof
  rw [] >>
  imp_res_tac pmatch_bindings >>
  metis_tac [LENGTH_APPEND, LENGTH_MAP]
QED

Theorem map_match_eq_case:
  map_match f v = (case v of Match m => Match (f m) | _ => v)
Proof
  Cases_on `v` \\ fs []
QED

Theorem pmatch_append:
    (∀ ^s p v env pred_env.
      map_match (combin$C APPEND tail_env) (pmatch s p v env) =
        pmatch s p v (env ++ tail_env)) ∧
    (∀ ^s ps vs env n.
      map_match (combin$C APPEND tail_env) (pmatch_list s ps vs env) =
       pmatch_list s ps vs (env ++ tail_env))
Proof
  ho_match_mp_tac pmatch_ind >>
  srw_tac[][pmatch_def] >> fs[] >> rfs [] >>
  every_case_tac >> fs []
QED

Theorem pmatch_nil = pmatch_append
    |> BODY_CONJUNCTS
    |> map (GEN_ALL o GSYM o Q.INST [`env` |-> `[]`])
    |> LIST_CONJ
    |> SIMP_RULE list_ss []

Theorem pmatch_any_match:
    (∀ ^s p v env env'. pmatch s p v env = Match env' ⇒
       ∀env. ∃env'. pmatch s p v env = Match env') ∧
    (∀ ^s ps vs env env'. pmatch_list s ps vs env = Match env' ⇒
       ∀env. ∃env'. pmatch_list s ps vs env = Match env')
Proof
  rpt strip_tac >> pop_assum mp_tac >>
  once_rewrite_tac [pmatch_nil] >>
  simp [map_match_eq_case, AllCaseEqs(), PULL_EXISTS] >>
  rw [] >> gvs []
QED

Theorem pmatch_any_no_match:
   (∀ ^s p v env. pmatch s p v env = No_match ⇒
       ∀env. pmatch s p v env = No_match) ∧
    (∀ ^s ps vs env. pmatch_list s ps vs env = No_match ⇒
       ∀env. pmatch_list s ps vs env = No_match)
Proof
  rpt strip_tac >> pop_assum mp_tac >>
  once_rewrite_tac [pmatch_nil] >>
  simp [map_match_eq_case, AllCaseEqs(), PULL_EXISTS] >>
  rw [] >> gvs []
QED

Theorem pmatch_any_match_error:
   (∀ ^s p v env. pmatch s p v env = Match_type_error ⇒
       ∀env. pmatch s p v env = Match_type_error) ∧
   (∀ ^s ps vs env. pmatch_list s ps vs env = Match_type_error ⇒
       ∀env. pmatch_list s ps vs env = Match_type_error)
Proof
  srw_tac[][] >> qmatch_abbrev_tac`X = Y` >> Cases_on`X` >> full_simp_tac(srw_ss())[markerTheory.Abbrev_def] >>
  metis_tac[semanticPrimitivesTheory.match_result_distinct
           ,pmatch_any_no_match,pmatch_any_match]
QED

Theorem pmatch_list_pairwise:
  ∀ps vs ^s env env'.
     pmatch_list s ps vs env = Match env' ⇒
     EVERY2 (λp v. ∀env. ∃env'. pmatch s p v env = Match env') ps vs
Proof
  Induct >> Cases_on`vs` >> simp[pmatch_def] >>
  rpt gen_tac >> BasicProvers.CASE_TAC >> strip_tac >>
  fs [CaseEq"match_result"] >>
  res_tac >> simp[] >> metis_tac[pmatch_any_match]
QED

Theorem pmatch_list_snoc_nil[simp]:
  ∀p ps v vs ^s env.
      (pmatch_list s [] (SNOC v vs) env = Match_type_error) ∧
      (pmatch_list s (SNOC p ps) [] env = Match_type_error)
Proof
  Cases_on`ps`>>Cases_on`vs`>>simp[pmatch_def]
QED

Theorem pmatch_list_append:
   ∀ps vs ps' vs' s env. LENGTH ps = LENGTH vs ⇒
      pmatch_list s (ps ++ ps') (vs ++ vs') env =
      case pmatch_list s ps vs env of
      | Match env' => pmatch_list s ps' vs' env'
      | Match_type_error => Match_type_error
      | No_match =>
          case pmatch_list s ps' vs' env of
          | Match_type_error => Match_type_error
          | _ => No_match
Proof
  Induct >> Cases_on`vs` >> simp[pmatch_def] >> srw_tac[][]
  \\ reverse (Cases_on `pmatch s h' h env`) \\ fs []
  \\ first_x_assum (qspec_then `t` mp_tac) \\ fs []
  \\ rpt (CASE_TAC \\ fs [])
  \\ imp_res_tac pmatch_any_no_match \\ fs []
  \\ imp_res_tac pmatch_any_match_error \\ fs []
QED

Theorem pmatch_list_snoc:
   ∀ps vs p v ^s env. LENGTH ps = LENGTH vs ⇒
      pmatch_list s (SNOC p ps) (SNOC v vs) env =
      case pmatch_list s ps vs env of
      | Match env' => pmatch s p v env'
      | Match_type_error => Match_type_error
      | No_match =>
          case pmatch s p v env of
          | Match_type_error => Match_type_error
          | _ => No_match
Proof
  fs [SNOC_APPEND,pmatch_list_append]
  \\ fs [pmatch_def] \\ rw []
  \\ Cases_on `pmatch s p v env` \\ fs []
  \\ every_case_tac
QED

Theorem pmatch_ignore_clock:
  pmatch (s with clock := s') p v env = pmatch s p v env ∧
  pmatch_list (s with clock := s') ps vs env =
    pmatch_list s ps vs env
Proof
  simp [pmatch_state |> SIMP_RULE bool_ss []]
QED

Theorem can_pmatch_all_ignore_clock[simp]:
  ∀ps s v c.
    can_pmatch_all (s with clock := c) ps v = can_pmatch_all s ps v
Proof
  Induct \\ simp [can_pmatch_all_def, pmatch_ignore_clock]
QED

Theorem can_pmatch_all_EVERY:
  ∀ps s v.
    can_pmatch_all s ps v ⇔ EVERY (λp. pmatch s p v [] ≠ Match_type_error) ps
Proof
  Induct \\ simp [can_pmatch_all_def]
QED

Theorem build_rec_env_help_lem[local]:
  ∀funs env funs'.
  FOLDR (λ(f,x,e) env'. (f, flatSem$Recclosure env funs' f)::env') env' funs =
  MAP (λ(fn,n,e). (fn, Recclosure env funs' fn)) funs ++ env'
Proof
  Induct >>
  srw_tac[][] >>
  PairCases_on `h` >>
  srw_tac[][]
QED

(* Alternate definition for build_rec_env *)
Theorem build_rec_env_merge:
   ∀funs funs' env env'.
    build_rec_env funs env env' =
    MAP (λ(fn,n,e). (fn, Recclosure env funs fn)) funs ++ env'
Proof
  srw_tac[][build_rec_env_def, build_rec_env_help_lem]
QED

Theorem evaluate_length:
   (∀env ^s ls s' vs.
      evaluate env s ls = (s',Rval vs) ⇒ LENGTH vs = LENGTH ls) ∧
   (∀env ^s v pes err s' vs.
      evaluate_match env s v pes err = (s',Rval vs) ⇒ LENGTH vs = 1)
Proof
  ho_match_mp_tac (evaluate_ind
    |> Q.SPECL [`P`, `P1`, `\_ _. T`, `\_ _. T`]
    |> SIMP_RULE bool_ss [] |> Q.GEN `P1` |> Q.GEN `P`) >>
  rw [evaluate_def] >> gvs [AllCaseEqs()]
QED

Theorem evaluate_cons:
   flatSem$evaluate env s (e::es) =
   (case evaluate env s [e] of
    | (s,Rval v) =>
      (case evaluate env s es of
       | (s,Rval vs) => (s,Rval (v++vs))
       | r => r)
    | r => r)
Proof
  Cases_on`es`>>srw_tac[][evaluate_def] >>
  every_case_tac >> full_simp_tac(srw_ss())[evaluate_def] >>
  imp_res_tac evaluate_length >>
  full_simp_tac(srw_ss())[SING_HD]
QED

Theorem evaluate_sing:
   (evaluate env s [e] = (s',Rval vs) ⇒ ∃y. vs = [y])
Proof
  srw_tac[][] >> imp_res_tac evaluate_length >> full_simp_tac(srw_ss())[] >> metis_tac[SING_HD]
QED

Theorem evaluate_append:
   evaluate env s (l1 ++ l2) =
   case evaluate env s l1 of
   | (s,Rval v1) =>
     (case evaluate env s l2 of
      | (s,Rval v2) => (s,Rval(v1++v2))
      | r => r)
   | r => r
Proof
  map_every qid_spec_tac[`l2`,`s`] >> Induct_on`l1` >>
  srw_tac[][evaluate_def] >- (
    every_case_tac >> full_simp_tac(srw_ss())[] ) >>
  srw_tac[][Once evaluate_cons] >>
  match_mp_tac EQ_SYM >>
  srw_tac[][Once evaluate_cons] >>
  BasicProvers.CASE_TAC >> full_simp_tac(srw_ss())[] >>
  Cases_on`r`>>full_simp_tac(srw_ss())[] >>
  every_case_tac  >> full_simp_tac(srw_ss())[]
QED

Theorem do_app_state_unchanged:
  !c s op vs s' r. do_app s op vs = SOME (s', r) ⇒
     s'.eval_config = s.eval_config
Proof
  rw [do_app_def,AllCaseEqs()] \\ gvs []
  \\ rpt (pairarg_tac \\ gvs [])
QED

Theorem do_app_ptr_eq_oracle:
  !s op vs s' r. do_app s op vs = SOME (s', r) ∧ op ≠ Src PtrEq ⇒
     s'.ptr_eq_oracle = s.ptr_eq_oracle
Proof
  rw [do_app_def,AllCaseEqs()] \\ gvs []
  \\ rpt (pairarg_tac \\ gvs [])
QED

Theorem evaluate_decs_append:
  !s ds1 s1 s2 r ds2.
    evaluate_decs s (ds1++ds2) =
    (case evaluate_decs s ds1 of
      | (s1, NONE) => evaluate_decs s1 ds2
      | (s1, SOME err) => (s1, SOME err))
Proof
  induct_on `ds1` >>
  rw [evaluate_def] >>
  every_case_tac
QED

Theorem do_app_add_to_clock[local]:
  do_app ^s op es = SOME (t, r)
   ==>
   do_app (s with clock := s.clock + k) op es =
     SOME (t with clock := t.clock + k, r)
Proof
  rw [Once do_app_def,AllCaseEqs(),semanticPrimitivesTheory.store_alloc_def] \\ gvs []
  \\ simp [do_app_def,semanticPrimitivesTheory.store_alloc_def]
QED

Theorem do_app_add_to_clock_NONE[local]:
  do_app ^s op es = NONE
   ==>
   do_app (s with clock := s.clock + k) op es = NONE
Proof
  strip_tac
  \\ Cases_on `op` \\ TRY (Cases_on `o'`)
  \\ gvs [do_app_def,AllCaseEqs(),semanticPrimitivesTheory.store_alloc_def]
  \\ rw [] \\ gvs []
  \\ fs [IS_SOME_EXISTS,CaseEq"option",CaseEq"store_v"]
QED

Theorem evaluate_add_to_clock:
   (∀env ^s es s' r.
       evaluate env s es = (s',r) ∧
       r ≠ Rerr (Rabort Rtimeout_error) ⇒
       evaluate env (s with clock := s.clock + extra) es =
         (s' with clock := s'.clock + extra,r)) ∧
   (∀env ^s v pes err s' r.
       evaluate_match env s v pes err = (s',r) ∧
       r ≠ Rerr (Rabort Rtimeout_error) ⇒
       evaluate_match env (s with clock := s.clock + extra) v pes err =
         (s' with clock := s'.clock + extra,r)) ∧
   (∀^s d s' r.
       evaluate_dec s d = (s',r) ∧
       r ≠ SOME (Rabort Rtimeout_error) ⇒
       evaluate_dec (s with clock := s.clock + extra) d =
         (s' with clock := s'.clock + extra,r)) ∧
   (∀^s ds s' r.
       evaluate_decs s ds = (s',r) ∧
       r ≠ SOME (Rabort Rtimeout_error) ⇒
       evaluate_decs (s with clock := s.clock + extra) ds =
         (s' with clock := s'.clock + extra,r))
Proof
  ho_match_mp_tac evaluate_ind \\ rpt strip_tac
  >~ [‘evaluate_match _ _ _ (_::_) _ = _’]
  >- (
    Cases_on ‘ALL_DISTINCT (pat_bindings p)’ \\ gvs [evaluate_def]
    \\ Cases_on ‘pmatch s p v []’ \\ gvs [pmatch_ignore_clock]
    \\ Cases_on ‘g’ \\ gvs []
    \\ qmatch_asmsub_rename_tac ‘evaluate _ _ [ge]’
    \\ qmatch_asmsub_abbrev_tac ‘evaluate env1 s [ge]’
    \\ Cases_on ‘evaluate env1 s [ge]’ \\ gvs []
    \\ rename1 ‘evaluate env1 s [ge] = (s1,r1)’
    \\ reverse (Cases_on ‘r1’) \\ gvs []
    \\ rw [] \\ gvs [])
  \\ rpt (pop_assum mp_tac) \\ rw [evaluate_def]
  \\ fs [case_eq_thms, pair_case_eq] \\ rw [] \\ fs [PULL_EXISTS]
  \\ gvs [dec_clock_def, stop_exits_cases, AllCaseEqs()]
  \\ map_every imp_res_tac
      [do_app_add_to_clock_NONE,
       do_app_add_to_clock] \\ fs []
  \\ metis_tac []
QED

Theorem evaluate_decs_add_to_clock:
  ∀decs s s' r.
   r ≠ SOME (Rabort Rtimeout_error) ∧
   evaluate_decs s decs = (s',r) ⇒
   evaluate_decs (s with clock := s.clock + extra) decs =
   (s' with clock := s'.clock + extra,r)
Proof
  metis_tac [evaluate_add_to_clock]
QED

Theorem do_app_io_events_mono:
   do_app ^s op vs = SOME (t, r) ⇒
   s.ffi.io_events ≼ t.ffi.io_events
Proof
  rw [do_app_def] \\ gvs [AllCaseEqs()]
  \\ gvs [semanticPrimitivesTheory.store_alloc_def,
          ffiTheory.call_FFI_def]
  \\ gvs [AllCaseEqs()]
QED

Theorem evaluate_io_events_mono:
   (∀env ^s es.
      s.ffi.io_events ≼ (FST (evaluate env s es)).ffi.io_events) ∧
   (∀env ^s v pes err.
      s.ffi.io_events ≼
      (FST (evaluate_match env s v pes err)).ffi.io_events) ∧
   (∀^s d.
      s.ffi.io_events ≼ (FST (evaluate_dec s d)).ffi.io_events) ∧
   (∀^s ds.
      s.ffi.io_events ≼ (FST (evaluate_decs s ds)).ffi.io_events)
Proof
  ho_match_mp_tac evaluate_ind \\ rpt strip_tac
  \\ simp [evaluate_def]
  \\ rpt (TOP_CASE_TAC \\ gvs [])
  \\ gvs [dec_clock_def, stop_exits_cases]
  \\ imp_res_tac do_app_io_events_mono
  \\ gvs [evaluate_def]
  \\ metis_tac [IS_PREFIX_TRANS]
QED

Theorem evaluate_io_events_mono_IMP:
   (evaluate env s es = (s', r) ==>
      s.ffi.io_events ≼ s'.ffi.io_events) ∧
   (evaluate_match env s v pes err = (s', r) ==>
      s.ffi.io_events ≼ s'.ffi.io_events) ∧
   (evaluate_dec s d = (s', r') ==>
      s.ffi.io_events ≼ s'.ffi.io_events) ∧
   (evaluate_decs s ds = (s', r'') ==>
      s.ffi.io_events ≼ s'.ffi.io_events)
Proof
  metis_tac [evaluate_io_events_mono, FST]
QED

Theorem with_clock_ffi:
   (s with clock := k).ffi = s.ffi
Proof
  EVAL_TAC
QED

Theorem evaluate_extra_clock[local]:
  evaluate env s es = (q,r) ⇒
  ∀extra.
    ∃q1 r1.
      evaluate env (s with clock := extra + s.clock) es = (q1,r1) ∧
      (r ≠ Rerr (Rabort Rtimeout_error) ⇒
       q1 = q with clock := extra + q.clock ∧ r1 = r)
Proof
  rw [] \\ Cases_on ‘evaluate env (s with clock := extra + s.clock) es’
  \\ rw [] \\ imp_res_tac evaluate_add_to_clock \\ gvs []
QED

Theorem evaluate_add_to_clock_io_events_mono:
   (∀env ^s es.
       (FST (evaluate env s es)).ffi.io_events ≼
       (FST (evaluate env (s with clock := s.clock + extra) es)).ffi.io_events)
   ∧
   (∀env ^s v pes err.
       (FST (evaluate_match env s v pes err)).ffi.io_events ≼
       (FST (evaluate_match env (s with clock := s.clock + extra) v pes err)).
          ffi.io_events) ∧
   (∀^s d.
       (FST (evaluate_dec s d)).ffi.io_events ≼
       (FST (evaluate_dec (s with clock := s.clock + extra) d)).ffi.io_events) ∧
   (∀^s ds.
       (FST (evaluate_decs s ds)).ffi.io_events ≼
       (FST (evaluate_decs (s with clock := s.clock + extra) ds)).ffi.io_events)
Proof
  ho_match_mp_tac evaluate_ind \\ rpt strip_tac
  >~ [‘evaluate_match _ _ _ (_::_) _’]
  >- (
    Cases_on ‘ALL_DISTINCT (pat_bindings p)’ \\ gvs [evaluate_def]
    \\ Cases_on ‘pmatch s p v []’ \\ gvs [pmatch_ignore_clock]
    \\ Cases_on ‘g’ \\ gvs []
    \\ qmatch_goalsub_rename_tac ‘evaluate _ _ [ge]’
    \\ qmatch_goalsub_abbrev_tac ‘evaluate env1 s [ge]’
    \\ Cases_on ‘evaluate env1 s [ge]’ \\ gvs []
    \\ rename1 ‘evaluate env1 s [ge] = (s1,r1)’
    \\ Cases_on ‘r1 = Rerr (Rabort Rtimeout_error)’ \\ gvs []
    >- (
      Cases_on ‘evaluate env1 (s with clock := extra + s.clock) [ge]’ \\ gvs []
      \\ rpt (TOP_CASE_TAC \\ gvs [])
      \\ metis_tac [IS_PREFIX_TRANS, evaluate_io_events_mono])
    \\ imp_res_tac evaluate_add_to_clock \\ gvs []
    \\ rpt TOP_CASE_TAC \\ gvs [])
  >~ [‘evaluate_decs _ (_::_)’]
  >- (
    simp [evaluate_def |> CONJUNCTS |> last]
    \\ Cases_on ‘evaluate_dec s d’ \\ gvs []
    \\ rename1 ‘evaluate_dec s d = (q,r)’
    \\ Cases_on ‘r = SOME (Rabort Rtimeout_error)’ \\ gvs []
    >- (
      Cases_on ‘evaluate_dec (s with clock := extra + s.clock) d’ \\ gvs []
      \\ rpt (TOP_CASE_TAC \\ gvs [])
      \\ metis_tac [IS_PREFIX_TRANS, evaluate_io_events_mono])
    \\ imp_res_tac evaluate_add_to_clock \\ gvs []
    \\ CASE_TAC \\ gvs [])
  >~ [‘evaluate_dec _ _’]
  >- (
    simp [evaluate_def]
    \\ Cases_on ‘evaluate <|v := []|> s [d]’
    \\ imp_res_tac evaluate_extra_clock
    \\ first_x_assum $ qspec_then ‘extra’ strip_assume_tac
    \\ rename1 ‘evaluate _ s [d] = (q,r)’
    \\ Cases_on ‘r = Rerr (Rabort Rtimeout_error)’ \\ gvs []
    \\ rpt (TOP_CASE_TAC \\ gvs [stop_exits_cases]))
  \\ simp [evaluate_def]
  \\ TOP_CASE_TAC \\ gvs []
  \\ imp_res_tac evaluate_extra_clock
  \\ first_x_assum $ qspec_then ‘extra’ strip_assume_tac
  \\ Cases_on ‘r = Rerr (Rabort Rtimeout_error)’ \\ gvs []
  \\ rpt (TOP_CASE_TAC \\ gvs [])
  \\ gvs [dec_clock_def, stop_exits_cases]
  \\ imp_res_tac do_app_io_events_mono \\ gvs []
  \\ imp_res_tac do_app_add_to_clock_NONE
  \\ imp_res_tac do_app_add_to_clock \\ gvs []
  \\ imp_res_tac evaluate_io_events_mono_IMP \\ gvs []
  \\ metis_tac [IS_PREFIX_TRANS, evaluate_io_events_mono, with_clock_ffi]
QED

Theorem evaluate_dec_io_events_mono:
  ∀z y.
     y.ffi.io_events ≼ (FST (evaluate_dec y z)).ffi.io_events
Proof
  simp [evaluate_io_events_mono]
QED

Theorem evaluate_dec_add_to_clock_io_events_mono:
  ∀prog ^s extra.
   (FST (evaluate_dec s prog)).ffi.io_events ≼
   (FST (evaluate_dec (s with clock := s.clock + extra) prog)).ffi.io_events
Proof
  metis_tac [evaluate_add_to_clock_io_events_mono]
QED

Theorem evaluate_decs_io_events_mono:
  ∀ds ^s s' y. evaluate_decs s ds = (s',y) ⇒
   s.ffi.io_events ≼ s'.ffi.io_events
Proof
  rw []
  \\ qspecl_then [`s`,`ds`] mp_tac (evaluate_io_events_mono |> CONJUNCTS |> last)
  \\ fs []
QED

Theorem evaluate_decs_add_to_clock_io_events_mono:
   ∀ds ^s extra.
     (FST (evaluate_decs s ds)).ffi.io_events ≼
     (FST (evaluate_decs (s with clock := s.clock + extra) ds)).ffi.io_events
Proof
  metis_tac [evaluate_add_to_clock_io_events_mono]
QED

Theorem evaluate_MAP_Var_local:
  MAP (ALOOKUP env.v) xs = MAP SOME vs ⇒
  evaluate env s (MAP (Var_local t) xs) = (s, Rval vs)
Proof
  qid_spec_tac`vs` \\
  Induct_on`xs` \\ rw[evaluate_def]
  \\ simp[Once evaluate_cons]
  \\ simp[evaluate_def]
  \\ Cases_on`vs` \\ fs[]
  \\ CASE_TAC
  \\ CASE_TAC
  \\ fs[] \\ metis_tac[]
QED

Definition bind_locals_list_def:
  bind_locals_list ts ks = list$MAP2 (λt x. (flatLang$Var_local t x)) ts ks
End

Theorem evaluate_vars:
   !env s kvs env' ks vs ts.
    ALL_DISTINCT (MAP FST kvs) ∧
    DISJOINT (set (MAP FST kvs)) (set (MAP FST env')) ∧
    env.v = env' ++ kvs ∧ ks = MAP FST kvs ∧ vs = MAP SND kvs ∧
    LENGTH ts = LENGTH ks
    ⇒
    evaluate env s (bind_locals_list ts ks) = (s,Rval vs)
Proof
  induct_on `kvs` >> fs[bind_locals_list_def]>>
  srw_tac[][evaluate_def] >>
  Cases_on`ts`>>fs[]>>
  srw_tac[][Once evaluate_cons,evaluate_def] >>
  PairCases_on`h`>>srw_tac[][]>> full_simp_tac(srw_ss())[] >>
  srw_tac[][ALOOKUP_APPEND] >>
  reverse BasicProvers.CASE_TAC >>
  imp_res_tac ALOOKUP_MEM >- metis_tac[MEM_MAP,FST] >>
  first_x_assum(qspecl_then[`env`,`s`]mp_tac) >>
  full_simp_tac(srw_ss())[DISJOINT_SYM]
QED

(*
Theorem pmatch_evaluate_vars:
  (!^s p v evs env' ts.
    flatSem$pmatch s p v evs = Match env' ∧
    ALL_DISTINCT (pat_bindings p (MAP FST evs)) ∧
    LENGTH ts = LENGTH (pat_bindings p (MAP FST evs))
    ⇒
    flatSem$evaluate (env with v := env') s (bind_locals_list ts (pat_bindings p (MAP FST evs))) = (s,Rval (MAP SND env'))) ∧
   (!^s ps vs evs env' ts.
    flatSem$pmatch_list s ps vs evs = Match env' ∧
    ALL_DISTINCT (pats_bindings ps (MAP FST evs)) ∧
    LENGTH ts = LENGTH (pats_bindings ps (MAP FST evs))
    ⇒
    flatSem$evaluate (env with v := env') s (bind_locals_list ts (pats_bindings ps (MAP FST evs))) = (s,Rval (MAP SND env')))
Proof
  ho_match_mp_tac pmatch_ind >>
  srw_tac[][pat_bindings_def, pmatch_def]
  >- (
    match_mp_tac evaluate_vars >> srw_tac[][] >>
    qexists_tac`(x,v)::evs` >> srw_tac[][] )
  >- (
    match_mp_tac evaluate_vars >> srw_tac[][] >>
    first_assum(match_exists_tac o concl) >> simp[] )
  >- (
    match_mp_tac evaluate_vars >> srw_tac[][] >>
    first_assum(match_exists_tac o concl) >> simp[] )
  >- (
    first_x_assum (match_mp_tac o MP_CANON) >>
    every_case_tac >> full_simp_tac(srw_ss())[] )
  >- (
    first_x_assum (match_mp_tac o MP_CANON) >>
    every_case_tac >> full_simp_tac(srw_ss())[] )
  >- (
    match_mp_tac evaluate_vars >> srw_tac[][] >>
    first_assum(match_exists_tac o concl) >> simp[] ) >>
  every_case_tac >> full_simp_tac(srw_ss())[] >>
  `ALL_DISTINCT (pat_bindings p (MAP FST evs))`
          by metis_tac[pat_bindings_accum, ALL_DISTINCT_APPEND] >>
  rfs [] >> fs [] >>
  `pat_bindings p (MAP FST evs) = MAP FST a`
               by (imp_res_tac pmatch_extend >>
                   srw_tac[][] >>
                   metis_tac [pat_bindings_accum]) >>
  fsrw_tac[QUANT_INST_ss[record_default_qp]][] >>
  rev_full_simp_tac(srw_ss())[]
QED

Theorem pmatch_evaluate_vars_lem:
  ∀p v bindings env ^s ts.
    pmatch s p v [] = Match bindings ∧
    ALL_DISTINCT (pat_bindings p []) ∧
    LENGTH ts = LENGTH (pat_bindings p [])
    ⇒
    evaluate (env with v := bindings) s (bind_locals_list ts (pat_bindings p [])) = (s,Rval (MAP SND bindings))
Proof
  rw [] >>
  imp_res_tac pmatch_evaluate_vars >>
  fs []
QED
*)

Theorem pmatch_list_MAP_Pvar:
  !xs vs. LENGTH xs = LENGTH vs ⇒
  pmatch_list s (MAP Pvar xs) vs [] = Match (REVERSE (ZIP (xs,vs)))
Proof
  Induct
  \\ rw [pmatch_def]
  \\ Cases_on`vs` \\ fs[]
  \\ rw[pmatch_def]
  \\ rw[Once pmatch_nil]
QED

Theorem evaluate_decs_add_to_clock_initial_state[local]:
  r ≠ SOME (Rabort Rtimeout_error) ∧
   evaluate_decs (initial_state ffi k ec pe) decs = (s',r) ⇒
   evaluate_decs (initial_state ffi (ck + k) ec pe) decs =
   (s' with clock := s'.clock + ck,r)
Proof
  rw [initial_state_def]
  \\ imp_res_tac evaluate_decs_add_to_clock \\ fs []
QED

Theorem evaluate_decs_add_to_clock_initial_state_io_events_mono[local]:
  evaluate_decs (initial_state ffi k ec pe) prog = (s',r) ==>
   s'.ffi.io_events ≼
   (FST (evaluate_decs (initial_state ffi (k+ck) ec pe) prog)).ffi.io_events
Proof
  rw [initial_state_def]
  \\ qmatch_assum_abbrev_tac `evaluate_decs s1 _ = _`
  \\ qispl_then
         [`prog`,`s1`,`ck`] mp_tac
         (evaluate_decs_add_to_clock_io_events_mono)
  \\ fs [Abbr`s1`]
QED

Theorem initial_state_with_clock[local]:
  (initial_state ffi k ec pe with clock := (initial_state ffi k ec pe).clock + ck) =
   initial_state ffi (k + ck) ec pe
Proof
  rw [initial_state_def]
QED

Theorem SND_SND_lemma[local]:
    (SND x) = y <=> ?y1. x = (y1, y)
Proof
  PairCases_on `x` \\ fs []
QED

Definition eval_sim_def:
  eval_sim ffi pe ds1 ds2 ec ec2 rel allow_fail =
    !k res1 s2.
      evaluate_decs (initial_state ffi k ec pe) ds1 =
        (s2, res1) /\
      (allow_fail \/ res1 <> SOME (Rabort Rtype_error)) /\
      rel ds1 ds2
      ==>
      ?ck res2 t2.
        evaluate_decs (initial_state ffi (k + ck) ec2 pe) ds2 =
          (t2, res2) /\
        s2.ffi = t2.ffi /\
        (res1 = NONE ==> res2 = NONE) /\
        (!v. res1 = SOME (Rraise v) ==> ?v1. res2 = SOME (Rraise v1)) /\
        (!a. res1 = SOME (Rabort a) ==> res2 = SOME (Rabort a))
End

Theorem IMP_semantics_eq:
   eval_sim ffi pe ds1 ds2 ec ec2 rel F /\
   semantics ec (ffi:'ffi ffi_state) pe ds1 <> Fail ==>
   rel ds1 ds2 ==>
   semantics ec ffi pe ds1 =
   semantics ec2 ffi pe ds2
Proof
  rewrite_tac [GSYM AND_IMP_INTRO]
  \\ strip_tac
  \\ simp [Once semantics_def]
  \\ IF_CASES_TAC \\ fs [SND_SND_lemma] \\ disch_then kall_tac
  \\ strip_tac
  \\ simp [Once semantics_def]
  \\ IF_CASES_TAC \\ fs [SND_SND_lemma]
  \\ rfs []
  \\ DEEP_INTRO_TAC some_intro \\ fs [] \\ rw []
  >- (
    simp[semantics_def, SND_SND_lemma]
    \\ IF_CASES_TAC \\ fs[]
    >- (
      fs[eval_sim_def]
      \\ first_x_assum drule
      \\ impl_tac >- (strip_tac \\ fs[])
      \\ strip_tac
      \\ imp_res_tac evaluate_decs_add_to_clock_initial_state
      \\ fs[]
      \\ first_x_assum(qspec_then`ck+k`mp_tac)
      \\ simp[]
      \\ Cases_on`res2` \\ Cases_on`r` \\ fs[]
      \\ TRY(rpt(first_x_assum(qspec_then`k'`mp_tac)) \\ simp[] \\ NO_TAC)
      \\ every_case_tac \\ fs[] \\ rveq \\ fs[]
      \\ TRY(rpt(first_x_assum(qspec_then`k'`mp_tac)) \\ simp[] \\ NO_TAC))
    \\ DEEP_INTRO_TAC some_intro \\ fs []
    \\ conj_tac
    >- (
      rw[]
      \\ fs[eval_sim_def]
      \\ first_x_assum drule
      \\ impl_tac >- (strip_tac \\ fs[])
      \\ strip_tac
      \\ imp_res_tac evaluate_decs_add_to_clock_initial_state
      \\ fs[]
      \\ first_x_assum(fn th => mp_tac th \\ impl_tac >- (strip_tac \\ fs[]) \\ strip_tac)
      \\ first_x_assum(fn th => mp_tac th \\ impl_tac >- (strip_tac \\ fs[]) \\ strip_tac)
      \\ first_x_assum(fn th => mp_tac th \\ impl_tac >- (every_case_tac \\ fs[]) \\ strip_tac)
      \\ first_x_assum(qspec_then`k'`mp_tac) \\ fs[]
      \\ first_x_assum(qspec_then`ck+k`mp_tac) \\ fs[]
      \\ ntac 2 strip_tac
      \\ rveq \\ fs[state_component_equality]
      \\ every_case_tac \\ fs[])
    \\ fs[eval_sim_def]
    \\ first_x_assum drule
    \\ impl_tac >- (strip_tac \\ fs[])
    \\ strip_tac
    \\ asm_exists_tac \\ fs[]
    \\ every_case_tac \\ fs[])
  \\ simp [Once semantics_def]
  \\ IF_CASES_TAC \\ fs [SND_SND_lemma]
  >-
   (`?a b. evaluate_decs (initial_state ffi k ec pe) ds1 = (a,b)`
        by simp [PAIR_FST_SND_EQ]
    \\ first_x_assum (qspec_then `k` mp_tac)
    \\ simp []
    \\ fs [eval_sim_def]
    \\ last_x_assum drule
    \\ impl_keep_tac >- metis_tac []
    \\ strip_tac \\ fs []
    \\ imp_res_tac evaluate_decs_add_to_clock_initial_state \\ fs []
    \\ rveq \\ fs []
    \\ every_case_tac \\ fs [])
  \\ DEEP_INTRO_TAC some_intro
  \\ fs [] \\ rw []
  >-
   (`?a b. evaluate_decs (initial_state ffi k ec pe) ds1 = (a,b)`
        by simp [PAIR_FST_SND_EQ]
    \\ last_x_assum (qspec_then `k` mp_tac)
    \\ simp []
    \\ CCONTR_TAC
    \\ fs [eval_sim_def, Q.SPEC `~ C` DISJ_EQ_IMP]
    \\ last_x_assum drule
    \\ impl_keep_tac >- metis_tac []
    \\ strip_tac \\ fs []
    \\ last_x_assum drule
    \\ imp_res_tac evaluate_decs_add_to_clock_initial_state \\ fs []
    \\ imp_res_tac evaluate_decs_add_to_clock_initial_state_io_events_mono
    \\ fs [] \\ rveq
    \\ every_case_tac \\ fs [] \\ rw [] \\ fs [])
  \\ qmatch_abbrev_tac
       ‘build_lprefix_lub l1 = build_lprefix_lub l2’
  \\ ‘(lprefix_chain l1 /\ lprefix_chain l2) /\ equiv_lprefix_chain l1 l2’
     suffices_by metis_tac [build_lprefix_lub_thm,
                            lprefix_lub_new_chain,
                            unique_lprefix_lub]
  \\ conj_asm1_tac
  >-
   (unabbrev_all_tac
    \\ conj_tac
    \\ Ho_Rewrite.ONCE_REWRITE_TAC [GSYM o_DEF]
    \\ rewrite_tac [IMAGE_COMPOSE]
    \\ match_mp_tac prefix_chain_lprefix_chain
    \\ simp [prefix_chain_def, PULL_EXISTS]
    \\ qx_genl_tac [`k1`,`k2`]
    \\ qspecl_then [`k1`,`k2`] mp_tac LESS_EQ_CASES
    \\ strip_tac \\ fs [LESS_EQ_EXISTS] \\ rveq
    \\ metis_tac [evaluate_decs_add_to_clock_io_events_mono,
                  initial_state_with_clock])
  \\ simp [equiv_lprefix_chain_thm]
  \\ unabbrev_all_tac \\ simp [PULL_EXISTS]
  \\ simp [LNTH_fromList, PULL_EXISTS, GSYM FORALL_AND_THM]
  \\ rpt gen_tac
  \\ `?a b. evaluate_decs (initial_state ffi k ec pe) ds1 = (a,b)`
    by simp [PAIR_FST_SND_EQ]
  \\ fs [eval_sim_def]
  \\ first_x_assum drule
  \\ impl_keep_tac >- metis_tac []
  \\ strip_tac \\ fs []
  \\ conj_tac \\ rw []
  >- (qexists_tac `ck+k` \\ fs [])
  \\ qexists_tac `k` \\ fs []
  \\ qmatch_assum_abbrev_tac `_ < LENGTH (_ ffi1)`
  \\ `ffi1.io_events ≼ t2.ffi.io_events`
     suffices_by (rw [] \\ fs [IS_PREFIX_APPEND] \\ simp [EL_APPEND1])
  \\ qunabbrev_tac `ffi1`
  \\ metis_tac
        [evaluate_decs_add_to_clock_io_events_mono,
         initial_state_with_clock, FST, ADD_SYM]
QED

Theorem semantics_Fail[local]:
  semantics ec ffi pe ds = Fail ⇔
  ∃k. SND (evaluate_decs (initial_state ffi k ec pe) ds) = SOME (Rabort Rtype_error)
Proof
  rw [semantics_def] \\ DEEP_INTRO_TAC some_intro \\ rw [] \\ fs []
QED

Theorem IMP_semantics_eq_no_fail:
   eval_sim ffi pe ds1 ds2 ec ec2 rel T /\ rel ds1 ds2 ==>
   semantics ec (ffi:'ffi ffi_state) pe ds1 =
   semantics ec2 ffi pe ds2
Proof
  rw []
  \\ Cases_on `semantics ec ffi pe ds1 = Fail`
  >- (
    `semantics ec2 ffi pe ds2 = Fail` suffices_by simp []
    \\ fs [semantics_Fail, SND_SND_lemma]
    \\ fs [eval_sim_def]
    \\ first_x_assum drule \\ simp []
    \\ strip_tac \\ qexists_tac `k + ck` \\ simp [])
  \\ irule IMP_semantics_eq
  \\ fs [eval_sim_def]
  \\ metis_tac []
QED

Definition op_gbag_def:
  op_gbag (GlobalVarInit n) = BAG_INSERT n {||} /\
  op_gbag _ = {||}
End

Definition set_globals_def[simp]:
  (set_globals (Raise t e) = set_globals e) /\
  (set_globals (Handle t e pes) = set_globals e ⊎ elist_globals (row_exps pes)) /\
  (set_globals (Con t id es) = elist_globals es) /\
  (set_globals (Fun t v e) = set_globals e) /\
  (set_globals (App t op es) = elist_globals es ⊎ op_gbag op) /\
  (set_globals (If t e1 e2 e3) =
    set_globals e1 ⊎ set_globals e2 ⊎ set_globals e3) /\
  (set_globals (Mat t e pes) = set_globals e ⊎ elist_globals (row_exps pes)) /\
  (set_globals (Let t v e1 e2) = set_globals e1 ⊎ set_globals e2) /\
  (set_globals (Letrec t fs e) =
    set_globals e ⊎ elist_globals (MAP (SND o SND) fs)) /\
  (set_globals (Join t xs e1 e2) = set_globals e1 ⊎ set_globals e2) /\
  (set_globals (Exit t n es) = elist_globals es) /\
  (set_globals (Tick t e) = set_globals e) /\
  (set_globals _ = {||}) /\
  (elist_globals [] = {||}) /\
  (elist_globals (e::es) = set_globals e ⊎ elist_globals es)
Termination
  WF_REL_TAC ‘measure (\a. case a of INL e => exp_size e
                                   | INR es => list_size exp_size es)’
  \\ rw [GSYM o_DEF]
  >-
   (irule LESS_EQ_LESS_TRANS
    \\ qexists_tac ‘list_size
           (pair_size mlstring_size
              (pair_size mlstring_size exp_size)) fs’
    \\ gvs [] \\ Induct_on ‘fs’ \\ gvs [FORALL_PROD])
  \\ qspec_then ‘pes’ mp_tac row_exps_size \\ simp []
End

Definition esgc_free_def:
  (esgc_free (Raise t e) <=> esgc_free e) /\
  (esgc_free (Handle t e pes) <=>
    esgc_free e /\ EVERY esgc_free (row_exps pes)) /\
  (esgc_free (Con t id es) <=> EVERY esgc_free es) /\
  (esgc_free (Fun t v e) <=> set_globals e = {||}) /\
  (esgc_free (App t op es) <=> EVERY esgc_free es) /\
  (esgc_free (If t e1 e2 e3) <=>
    esgc_free e1 /\ esgc_free e2 /\ esgc_free e3) /\
  (esgc_free (Mat t e pes) <=> esgc_free e /\ EVERY esgc_free (row_exps pes)) /\
  (esgc_free (Let t v e1 e2) <=> esgc_free e1 /\ esgc_free e2) /\
  (esgc_free (Letrec t fs e) <=>
    esgc_free e /\ elist_globals (MAP (SND o SND) fs) = {||}) /\
  (esgc_free (Join t xs e1 e2) <=> esgc_free e1 /\ esgc_free e2) /\
  (esgc_free (Exit t n es) <=> EVERY esgc_free es) /\
  (esgc_free (Tick t e) <=> esgc_free e) /\
  (esgc_free _ <=> T)
Termination
  WF_REL_TAC `measure exp_size` \\ rw []
  \\ imp_res_tac MEM_row_exps_size
  \\ imp_res_tac MEM_list_size
  \\ pop_assum $ qspec_then ‘exp_size’ mp_tac
  \\ gvs []
End

Theorem esgc_free_def[simp,compute,allow_rebind] =
  SIMP_RULE (bool_ss ++ ETA_ss) [] esgc_free_def

Theorem elist_globals_eq_empty:
   elist_globals l = {||} ⇔ ∀e. MEM e l ⇒ set_globals e = {||}
Proof
  Induct_on`l` \\ rw[set_globals_def] \\ rw[EQ_IMP_THM] \\ rw[]
QED

Theorem elist_globals_append:
   elist_globals (xs ++ ys) = elist_globals xs ⊎ elist_globals ys
Proof
 Induct_on `xs` \\ rw [BAG_UNION, FUN_EQ_THM, EMPTY_BAG]
QED

Theorem elist_globals_FOLDR:
   elist_globals es = FOLDR BAG_UNION {||} (MAP set_globals es)
Proof
  Induct_on `es` >> simp[]
QED

Theorem elist_globals_REVERSE:
  elist_globals (REVERSE es) = elist_globals es
Proof
  Induct_on `es` \\ simp [elist_globals_append, COMM_BAG_UNION]
QED

Theorem initial_state_clock:
  (initial_state ffi k ec pe).clock = k /\
  ((initial_state ffi k ec pe with clock := k1) = initial_state ffi k1 ec pe)
Proof
  EVAL_TAC
QED

Theorem build_rec_env_eq_MAP:
  build_rec_env funs cl_env env =
  MAP (\(f,x,e). (f,Recclosure cl_env funs f)) funs ++ env
Proof
  fs [build_rec_env_def]
  \\ qspec_tac (`Recclosure cl_env funs`,`rr`)
  \\ qid_spec_tac `env`
  \\ qid_spec_tac `funs`
  \\ Induct \\ fs [FORALL_PROD]
QED

Theorem evaluate_decs_add_to_clock_io_events_mono_alt:
    evaluate_decs ^s ds = (s1,res) /\
    evaluate_decs (s with clock := s.clock + extra) ds = (s2,res2) ==>
    s1.ffi.io_events ≼ s2.ffi.io_events
Proof
  rw []
  \\ assume_tac (SPEC_ALL evaluate_decs_add_to_clock_io_events_mono)
  \\ rfs []
QED

(* generic proof support for most val_rel/state_rel examples *)

Definition isClosure_def:
  isClosure exp = (
    (?vs n x. exp = Closure vs n x) \/
    (?vs fs x. exp = Recclosure vs fs x))
End

val v_conss = TypeBase.nchotomy_of ``: v``
  |> concl |> dest_forall |> snd |> strip_disj
  |> map (rhs o snd o strip_exists)

Theorem isClosure_simps[simp] = map (fn x => SPEC x isClosure_def) v_conss
  |> map (SIMP_RULE (bool_ss ++ simpLib.type_ssfrag ``: v``) [])
  |> LIST_CONJ

Definition simple_basic_val_rel_def[simp]:
  (simple_basic_val_rel (Litv l) v = (v = Litv l)) /\
  (simple_basic_val_rel (Loc b i) v = (v = Loc b i)) /\
  (simple_basic_val_rel (Conv stmp vs1) v = (?vs2. v = Conv stmp vs2)) /\
  (simple_basic_val_rel (Vectorv vs1) v = (?vs2. v = Vectorv vs2)) /\
  (simple_basic_val_rel (Closure vs nm exp) v = F) /\
  (simple_basic_val_rel (Recclosure vs exps nm) v = F)
End

Definition v_container_xs_def[simp]:
  v_container_xs (Litv _) = [] /\
  v_container_xs (Loc _ _) = [] /\
  v_container_xs (Conv _ vs) = vs /\
  v_container_xs (Vectorv vs) = vs /\
  v_container_xs (Closure vs nm exp) = [] /\
  v_container_xs (Recclosure vs exps nm) = []
End

Definition simple_val_rel_def:
  simple_val_rel vr = ((!v1 v2. (vr v1 v2 ==> isClosure v1 = isClosure v2))
    /\ (!v1 v2. ~ isClosure v1 ==> vr v1 v2 = (simple_basic_val_rel v1 v2
        /\ LIST_REL vr (v_container_xs v1) (v_container_xs v2))))
End

Theorem simple_val_rel_rew = ASSUME ``simple_val_rel vr``
    |> REWRITE_RULE [simple_val_rel_def] |> CONJUNCTS |> tl |> hd

Theorem simple_val_rel_simps[simp] =
  map (fn x => SPEC x simple_val_rel_rew) v_conss
    |> map (SIMP_RULE bool_ss [isClosure_simps])
    |> filter (not o same_const T o concl)
    |> map DISCH_ALL |> LIST_CONJ

Theorem simple_val_rel_isClosure:
  simple_val_rel vr /\ vr x y ==> (isClosure x = isClosure y)
Proof
  metis_tac [simple_val_rel_def]
QED

Definition simple_state_rel_def:
  simple_state_rel vr sr <=>
    (!s t. sr s t ==> LIST_REL (sv_rel vr) s.refs t.refs) /\
    (!s t srefs trefs. sr s t /\ LIST_REL (sv_rel vr) srefs trefs
        ==> sr (s with refs := srefs) (t with refs := trefs)) /\
    (!s t. sr s t ==> LIST_REL (OPTREL vr) s.globals t.globals) /\
    (!s t sglob tglob. sr s t /\ LIST_REL (OPTREL vr) sglob tglob
        ==> sr (s with globals := sglob) (t with globals := tglob)) /\
    (!s t. sr s t ==> s.ffi = t.ffi) /\
    (!s t sffi tffi. sr s t /\ sffi = tffi
        ==> sr (s with ffi := sffi) (t with ffi := tffi)) /\
    (!s t. sr s t ==> s.ptr_eq_oracle = t.ptr_eq_oracle) /\
    (!s t pe. sr s t
        ==> sr (s with ptr_eq_oracle := pe) (t with ptr_eq_oracle := pe))
End

Theorem LIST_REL_NULL:
  LIST_REL R xs ys ⇒ (NULL xs ⇔ NULL ys)
Proof
  strip_tac >> imp_res_tac LIST_REL_LENGTH >> asm_simp_tac bool_ss [NULL_LENGTH]
QED

Theorem simple_do_cmp_thm_ind:
  (!x1 y1 x2 y2 b. simple_val_rel vr /\
  do_cmp x1 y1 = Cmp_val b /\
  vr x1 x2 /\ vr y1 y2
  ==>
  do_cmp x2 y2 = Cmp_val b) /\
  (!x1 y1 x2 y2 b. simple_val_rel vr /\
  do_cmp_list x1 y1 = Cmp_val b /\
  LIST_REL vr x1 x2 /\ LIST_REL vr y1 y2
  ==>
  do_cmp_list x2 y2 = Cmp_val b)
Proof
  ho_match_mp_tac do_cmp_ind
  \\ simp [PULL_EXISTS, do_cmp_def, bool_case_eq, CaseEq "cmp_result"]
  \\ rw []
  \\ fs [Q.ISPEC `Cmp_val v` EQ_SYM_EQ]
  \\ rfs [do_cmp_def]
  \\ imp_res_tac LIST_REL_LENGTH
  \\ fs []
  \\ imp_res_tac simple_val_rel_isClosure
  \\ fs []
  \\ fs [isClosure_def, do_cmp_def]
  \\ imp_res_tac LIST_REL_NULL
  \\ full_simp_tac bool_ss []
QED

Theorem simple_do_cmp_thm = simple_do_cmp_thm_ind |> CONJUNCTS |> hd

Theorem simple_state_rel_store_assign:
  simple_state_rel vr sr /\
  store_assign lnum x s.refs = SOME srefs' /\
  sr s t /\ sv_rel vr x y ==>
  ?trefs'. store_assign lnum y t.refs = SOME trefs' /\
  sr (s with refs := srefs') (t with refs := trefs')
Proof
  rw []
  \\ fs [simple_state_rel_def]
  \\ fs [semanticPrimitivesTheory.store_assign_def]
  \\ rveq \\ fs []
  \\ last_x_assum (drule_then assume_tac)
  \\ imp_res_tac LIST_REL_LENGTH
  \\ simp []
  \\ simp [EVERY2_LUPDATE_same]
  \\ rpt (first_x_assum (drule_then kall_tac))
  \\ fs [LIST_REL_EL_EQN]
  \\ res_tac
  \\ fs[semanticPrimitivesPropsTheory.sv_rel_cases] \\ fs[]
  \\ fs [semanticPrimitivesTheory.store_v_same_type_def]
QED

Theorem simple_state_rel_store_alloc:
  simple_state_rel vr sr /\
  store_alloc x s.refs = (srefs', lnum) /\
  sr s t /\ sv_rel vr x y ==>
  ?trefs'. store_alloc y t.refs = (trefs', lnum) /\
  sr (s with refs := srefs') (t with refs := trefs')
Proof
  rw []
  \\ fs [simple_state_rel_def]
  \\ fs [semanticPrimitivesTheory.store_alloc_def]
  \\ rveq \\ fs []
  \\ res_tac
  \\ imp_res_tac LIST_REL_LENGTH
  \\ simp []
QED

Theorem simple_state_rel_store_lookup:
  simple_state_rel vr sr /\
  store_lookup lnum s.refs = SOME x /\
  sr s t ==>
  ?y. store_lookup lnum t.refs = SOME y /\ sv_rel vr x y
Proof
  rw []
  \\ fs [simple_state_rel_def]
  \\ fs [semanticPrimitivesTheory.store_lookup_def]
  \\ rveq \\ fs []
  \\ last_x_assum (drule_then assume_tac)
  \\ fs [LIST_REL_EL_EQN]
QED

Theorem simple_v_to_char_list_v_rel:
   simple_val_rel vr ==>
   ∀x y ls. vr x y ∧ v_to_char_list x = SOME ls ⇒ v_to_char_list y = SOME ls
Proof
  disch_tac
  \\ recInduct v_to_char_list_ind
  \\ rw[v_to_char_list_def]
  \\ fs [option_case_eq]
  \\ res_tac
  \\ rw [v_to_char_list_def]
QED

Theorem simple_v_to_list_v_rel:
   simple_val_rel vr ==>
   ∀x y ls. vr x y ∧ v_to_list x = SOME ls ⇒
   ∃ls'. v_to_list y = SOME ls' /\ LIST_REL vr ls ls'
Proof
  disch_tac
  \\ recInduct v_to_list_ind
  \\ rw[v_to_list_def]
  \\ fs [option_case_eq]
  \\ res_tac
  \\ rw [v_to_list_def]
QED

Theorem simple_v_rel_list_to_v:
   simple_val_rel vr ==>
   ∀x y. LIST_REL vr x y ==> vr (list_to_v x) (list_to_v y)
Proof
  disch_tac
  \\ Induct \\ rw [list_to_v_def]
  \\ fs[PULL_EXISTS, list_to_v_def]
QED

Theorem simple_vs_to_string_v_rel:
   simple_val_rel vr ==>
   ∀vs ws str. LIST_REL vr vs ws ∧ vs_to_string vs = SOME str ==>
   vs_to_string ws = SOME str
Proof
  disch_tac
  \\ recInduct vs_to_string_ind
  \\ rw [vs_to_string_def]
  \\ fs [case_eq_thms]
  \\ res_tac
  \\ simp [vs_to_string_def]
QED

Theorem simple_val_rel_v_to_words:
   simple_val_rel vr ==>
   ∀x y ws. vr x y ∧ v_to_words x = SOME ws ⇒
   v_to_words y = SOME ws
Proof
  rw [v_to_words_def]
  \\ Cases_on `v_to_list x` \\ fs []
  \\ qpat_x_assum `$some _ = _` (mp_tac o REWRITE_RULE [some_def])
  \\ rw []
  \\ qsuff_tac `v_to_list y = v_to_list x`
  \\ simp [INJ_MAP_EQ_IFF, INJ_DEF]
  \\ drule_then drule simple_v_to_list_v_rel
  \\ rw []
  \\ fs [LIST_REL_EL_EQN, LIST_EQ_REWRITE]
  \\ rfs [EL_MAP]
QED

Theorem simple_val_rel_v_to_mlstring:
   simple_val_rel vr ==>
   ∀x y s. vr x y ∧ v_to_mlstring x = SOME s ⇒
   v_to_mlstring y = SOME s
Proof
  disch_tac
  \\ rpt gen_tac
  \\ simp [v_to_mlstring_def, AllCaseEqs()]
  \\ strip_tac \\ gvs []
QED

Theorem check_type_LIST_REL_same[local]:
  LIST_REL vr vs1 vs2 ∧
  EVERY (check_type ty) (MAP flat_to_v vs1) ∧
  simple_val_rel vr ⇒
  vs2 = vs1
Proof
  rw[LIST_REL_EL_EQN, EVERY_MAP, EVERY_EL]
  \\ rw[LIST_EQ_REWRITE]
  \\ gs[] \\ first_x_assum drule
  \\ first_x_assum drule
  \\ Cases_on ‘ty’ using semanticPrimitivesPropsTheory.prim_type_cases
  \\ rw[semanticPrimitivesTheory.check_type_def]
  \\ Cases_on`EL x vs1`
  \\ gvs[flat_to_v_def,CaseEq"bool",semanticPrimitivesTheory.Boolv_def]
  \\ gvs[flatSemTheory.Boolv_def]
QED

val sv_rel_cases = semanticPrimitivesPropsTheory.sv_rel_cases;

Theorem simple_index_witness_length[local]:
  simple_val_rel vr /\ simple_state_rel vr sr /\
  sr s1 s2 /\ vr v1 v2 /\
  index_witness_length s1.refs v1 = SOME n
  ==>
  index_witness_length s2.refs v2 = SOME n
Proof
  rpt strip_tac
  \\ Cases_on `v1`
  \\ gvs [index_witness_length_def, simple_val_rel_simps,
          simple_basic_val_rel_def, v_container_xs_def]
  \\ imp_res_tac LIST_REL_LENGTH
  \\ gvs [index_witness_length_def]
  >~ [`index_witness_length _ (Litv _)`] >- (
    qmatch_goalsub_rename_tac `Litv literal`
    \\ Cases_on `literal`
    \\ gvs [index_witness_length_def])
  \\ rename1 `store_lookup ptr s1.refs`
  \\ Cases_on `store_lookup ptr s1.refs`
  \\ gvs [AllCaseEqs()]
  \\ drule_all simple_state_rel_store_lookup
  \\ strip_tac
  \\ gvs [sv_rel_cases, LIST_REL_LENGTH]
  \\ imp_res_tac LIST_REL_LENGTH
  \\ simp []
QED

Theorem simple_unsafe_index_bound[local]:
  simple_val_rel vr /\ simple_state_rel vr sr /\ sr s1 s2 /\
  LIST_REL vr witnesses1 witnesses2 /\
  unsafe_index_bound (index_witness_length s1.refs) witnesses1 = SOME bound
  ==>
  unsafe_index_bound (index_witness_length s2.refs) witnesses2 = SOME bound
Proof
  rpt strip_tac
  \\ Cases_on `witnesses1`
  \\ gvs [backendPropsTheory.unsafe_index_bound_def, LIST_REL_EL_EQN]
  \\ rename1 `LENGTH source_tail = LENGTH target_tail`
  \\ Cases_on `source_tail`
  \\ gvs [backendPropsTheory.unsafe_index_bound_def, LENGTH_NIL]
  \\ drule_all simple_index_witness_length
  \\ simp []
QED

Theorem simple_do_app_thm:
  simple_val_rel vr /\
  simple_state_rel vr sr ==>
  !s1 vs1 t1 r1 s2 vs2.
  do_app s1 op vs1 = SOME (t1, r1) ==>
  sr s1 s2 /\ LIST_REL vr vs1 vs2
  ==>
  ?t2 r2. result_rel vr vr r1 r2 /\
  sr t1 t2 /\ do_app s2 op vs2 = SOME (t2, r2)
Proof
  disch_tac \\ fs [] \\ Cases_on `op`
  >>> SELECT_LT_THEN (Q.RENAME_TAC [`Src source_op`]) (Cases_on `source_op`)
  >~ [`Src CopyVecVec`] >- (
    rpt strip_tac
    \\ gvs [do_app_def, AllCaseEqs(), SF DNF_ss,
            simple_val_rel_simps, simple_basic_val_rel_def, v_container_xs_def]
    \\ rename1 `LIST_REL vr copy_source copy_target`
    \\ qmatch_asmsub_rename_tac
         `copy_array (copy_source,copy_offset) copy_length NONE`
    \\ `OPTREL (LIST_REL vr)
          (copy_array (copy_source,copy_offset) copy_length NONE)
          (copy_array (copy_target,copy_offset) copy_length NONE)` by (
      irule semanticPrimitivesPropsTheory.LIST_REL_copy_array
      \\ simp [OPTREL_def])
    \\ gvs [OPTREL_def, subscript_exn_v_def])
  >~ [`Src CopyVecArr`] >- (
    rpt strip_tac
    \\ gvs [do_app_def, AllCaseEqs(), SF DNF_ss,
            simple_val_rel_simps, simple_basic_val_rel_def, v_container_xs_def]
    \\ drule_all simple_state_rel_store_lookup
    \\ strip_tac
    \\ gvs [sv_rel_cases]
    \\ qmatch_asmsub_rename_tac
         `copy_array (copy_source,copy_offset) copy_length
           (SOME (copy_destination,copy_destination_offset))`
    \\ rename1 `LIST_REL vr copy_source copy_target_source`
    \\ rename1 `LIST_REL vr copy_destination copy_target_destination`
    \\ `OPTREL (LIST_REL vr)
          (copy_array (copy_source,copy_offset) copy_length
            (SOME (copy_destination,copy_destination_offset)))
          (copy_array (copy_target_source,copy_offset) copy_length
            (SOME (copy_target_destination,copy_destination_offset)))` by (
      irule semanticPrimitivesPropsTheory.LIST_REL_copy_array
      \\ simp [OPTREL_def])
    \\ gvs [OPTREL_def, subscript_exn_v_def]
    \\ drule_then (drule_then drule) simple_state_rel_store_assign
    \\ simp [sv_rel_cases, PULL_EXISTS]
    \\ disch_then drule
    \\ rw []
    \\ simp [Unitv_def])
  >~ [`Src CopyArrVec`] >- (
    rpt strip_tac
    \\ gvs [do_app_def, AllCaseEqs(), SF DNF_ss,
            simple_val_rel_simps, simple_basic_val_rel_def, v_container_xs_def]
    \\ drule_all simple_state_rel_store_lookup
    \\ strip_tac
    \\ gvs [sv_rel_cases]
    \\ rename1 `LIST_REL vr copy_source copy_target`
    \\ qmatch_asmsub_rename_tac
         `copy_array (copy_source,copy_offset) copy_length NONE`
    \\ `OPTREL (LIST_REL vr)
          (copy_array (copy_source,copy_offset) copy_length NONE)
          (copy_array (copy_target,copy_offset) copy_length NONE)` by (
      irule semanticPrimitivesPropsTheory.LIST_REL_copy_array
      \\ simp [OPTREL_def])
    \\ gvs [OPTREL_def, subscript_exn_v_def])
  >~ [`Src CopyArrArr`] >- (
    rpt strip_tac
    \\ gvs [do_app_def, AllCaseEqs(), SF DNF_ss,
            simple_val_rel_simps, simple_basic_val_rel_def, v_container_xs_def]
    \\ qmatch_asmsub_rename_tac
      `copy_array (copy_source,copy_offset) copy_length
        (SOME (copy_destination,copy_destination_offset))`
    \\ qpat_assum `store_lookup _ s1.refs = SOME (Varray copy_source)`
         (mp_then Any (drule_then (drule_then strip_assume_tac))
           simple_state_rel_store_lookup)
    \\ qpat_assum `store_lookup _ s1.refs = SOME (Varray copy_destination)`
         (mp_then Any (drule_then (drule_then strip_assume_tac))
           simple_state_rel_store_lookup)
    \\ gvs [sv_rel_cases]
    \\ rename1 `LIST_REL vr copy_source copy_target_source`
    \\ rename1 `LIST_REL vr copy_destination copy_target_destination`
    \\ `OPTREL (LIST_REL vr)
          (copy_array (copy_source,copy_offset) copy_length
            (SOME (copy_destination,copy_destination_offset)))
          (copy_array (copy_target_source,copy_offset) copy_length
            (SOME (copy_target_destination,copy_destination_offset)))` by (
      irule semanticPrimitivesPropsTheory.LIST_REL_copy_array
      \\ simp [OPTREL_def])
    \\ gvs [OPTREL_def, subscript_exn_v_def]
    \\ drule_then (drule_then drule) simple_state_rel_store_assign
    \\ simp [sv_rel_cases, PULL_EXISTS]
    \\ disch_then drule
    \\ rw []
    \\ simp [Unitv_def])
  (* handle specific ops: Arith, FromTo, Test, ThunkOp *)
  >~ [`Src (Arith _ _)`] >-
   (gvs [do_app_def,AllCaseEqs(),SF DNF_ss] \\ rw []
    \\ imp_res_tac check_type_LIST_REL_same \\ gvs []
    >- (EVAL_TAC \\ fs [simple_val_rel_def])
    \\ imp_res_tac semanticPrimitivesPropsTheory.do_arith_check_type
    \\ rename [`check_type ty`]
    \\ Cases_on `ty` using semanticPrimitivesPropsTheory.prim_type_cases
    \\ gvs[semanticPrimitivesTheory.do_arith_def,CaseEq"list",TypeBase.case_eq_of ``:ast$arith``,
           TypeBase.case_eq_of ``:ast$div_round``,TypeBase.case_eq_of ``:ast$shift``]
    \\ gvs[simple_val_rel_simps,v_to_flat_def]
    >~ [`check_type BoolT (flat_to_v operand)`]
    >- (
      Cases_on `flat_to_v operand = Boolv T` \\ gvs []
      \\ EVAL_TAC \\ gvs [simple_val_rel_def]))
  >~ [`Src (UnsafeIndexArith _)`] >- (
    rpt strip_tac
    \\ gvs [do_app_def, AllCaseEqs(), SF DNF_ss]
    \\ drule_all simple_unsafe_index_bound
    \\ gvs [div_exn_v_def, simple_val_rel_simps,
            simple_basic_val_rel_def, v_container_xs_def])
  >~ [`Src (UnsafeIndexTest _)`] >- (
    rpt strip_tac
    \\ gvs [do_app_def, AllCaseEqs(), SF DNF_ss]
    \\ drule_all simple_unsafe_index_bound
    \\ gvs [Boolv_def, simple_val_rel_simps,
            simple_basic_val_rel_def, v_container_xs_def])
  >~ [`Src (FromTo _ _)`] >- (
    gvs[do_app_def,AllCaseEqs(),SF DNF_ss] \\ rw[]
    \\ imp_res_tac check_type_LIST_REL_same \\ gvs []
    \\ qmatch_asmsub_rename_tac `do_conversion (flat_to_v source_value) ty1 ty2`
    \\ first_x_assum(qspecl_then[`[source_value]`,`ty1`]mp_tac)
    \\ rw[PULL_EXISTS]
    \\ Cases_on `ty1` using semanticPrimitivesPropsTheory.prim_type_cases
    \\ Cases_on `ty2` using semanticPrimitivesPropsTheory.prim_type_cases
    \\ gvs[semanticPrimitivesTheory.do_conversion_def,v_to_flat_def,CaseEq"bool"]
    \\ rw[simple_val_rel_simps,chr_exn_v_def,v_to_flat_def,Boolv_def])
  >~ [`Src (Test _ _)`] >- (
    gvs [PULL_EXISTS,do_app_def,AllCaseEqs()] \\ rw []
    \\ rename1 `do_test test ty _ _ = Eq_val test_result`
    \\ qexists_tac `test_result` \\ conj_tac >- gvs [Boolv_def]
    \\ Cases_on `ty` using semanticPrimitivesPropsTheory.prim_type_cases
    \\ Cases_on `test`
    \\ gvs [AllCaseEqs(),flatSemTheory.do_test_def,PULL_EXISTS]
    \\ gvs [oneline dest_Litv_def, AllCaseEqs()]
    \\ gvs [check_type_def,Boolv_def]
    \\ qmatch_asmsub_rename_tac `Cmp_val comparison_result = do_cmp _ _`
    \\ qexists_tac `comparison_result` \\ simp [])
  >~ [`Src (ThunkOp _)`] >- (
    rpt strip_tac \\ gvs [do_app_def,AllCaseEqs(),SF DNF_ss]
    \\ rpt (pairarg_tac \\ gvs [])
    >- (
      drule_then (drule_then drule) simple_state_rel_store_alloc
      \\ simp [Once sv_rel_cases,PULL_EXISTS]
      \\ disch_then drule \\ strip_tac \\ gvs []
      \\ gvs [bad_thunk_update_def, oneline dest_thunk_def, AllCaseEqs()]
      >>~- ([`simple_val_rel vr`, `vr _ y`],
        Cases_on `y` \\ gvs [simple_val_rel_def]
        \\ res_tac \\ gvs [])
      \\ drule_all simple_state_rel_store_lookup \\ rw [] \\ gvs []
      \\ gvs [sv_rel_cases])
    >- (
      drule_then (drule_then drule) simple_state_rel_store_assign
      \\ simp [Once sv_rel_cases,PULL_EXISTS]
      \\ disch_then drule \\ strip_tac \\ gvs []
      \\ gvs [bad_thunk_update_def, oneline dest_thunk_def, AllCaseEqs()]
      >>~- ([`simple_val_rel vr`, `vr _ y`],
        Cases_on `y` \\ gvs [simple_val_rel_def]
        \\ res_tac \\ gvs [])
      \\ drule_all simple_state_rel_store_lookup \\ rw [] \\ gvs []
      \\ gvs [sv_rel_cases]))
  >~ [`Src (FFI _)`] >- (
    rpt strip_tac
    \\ gvs [do_app_def, AllCaseEqs(), SF DNF_ss]
    \\ rpt (pairarg_tac \\ gvs [])
    \\ drule_then (drule_then drule) simple_state_rel_store_lookup
    \\ rw []
    >~ [`FFI_final _`] >- (
      fs [sv_rel_cases, simple_state_rel_def] \\ res_tac \\ fs [])
    \\ drule_then (drule_then drule) simple_state_rel_store_assign
    \\ fs [sv_rel_cases]
    \\ rw []
    \\ fs [simple_state_rel_def]
    \\ res_tac \\ fs [Unitv_def])
  >~ [`Src Aw8updateBit`] >- (
    rpt strip_tac
    \\ gvs [do_app_def, AllCaseEqs(), SF DNF_ss]
    \\ gvs [Boolv_def, simple_val_rel_def, isClosure_def]
    \\ drule_then (drule_then drule) simple_state_rel_store_lookup
    \\ fs [sv_rel_cases] \\ rw [] \\ gvs []
    \\ gvs [backend_commonTheory.true_tag_def,
            backend_commonTheory.false_tag_def, subscript_exn_v_def]
    \\ drule_then (drule_then drule) simple_state_rel_store_assign
    \\ simp [sv_rel_cases]
    \\ rw [] \\ simp [Unitv_def]
  )
  >~ [`Src Aw8updateBit_unsafe`] >- (
    rpt strip_tac
    \\ gvs [do_app_def, AllCaseEqs(), SF DNF_ss]
    \\ gvs [Boolv_def, simple_val_rel_def, isClosure_def]
    \\ drule_then (drule_then drule) simple_state_rel_store_lookup
    \\ fs [sv_rel_cases] \\ rw [] \\ gvs []
    \\ drule_then (drule_then drule) simple_state_rel_store_assign
    \\ simp [sv_rel_cases]
    \\ rw [] \\ simp [Unitv_def]
  )
  >~ [`El _`] >- (
    rpt strip_tac
    \\ gvs [do_app_def, AllCaseEqs(), SF DNF_ss]
    \\ gvs [simple_val_rel_def]
    \\ rfs [isClosure_def] \\ rveq \\ gvs [PULL_EXISTS]
    \\ imp_res_tac LIST_REL_LENGTH \\ fs [LIST_REL_EL_EQN]
    \\ gvs [CaseEq"option",CaseEq"list",CaseEq"v"]
    \\ drule_then (drule_then drule) simple_state_rel_store_lookup
    \\ rw []
    \\ rfs [sv_rel_cases]
  )
  >~ [`Src Aupdate`] >- (
    rpt strip_tac
    \\ gvs [do_app_def, AllCaseEqs(), SF DNF_ss]
    \\ rpt (pairarg_tac \\ gvs [])
    \\ drule_then (drule_then drule) simple_state_rel_store_lookup
    \\ fs [sv_rel_cases] \\ rw [] \\ rveq \\ fs []
    \\ imp_res_tac LIST_REL_LENGTH
    \\ simp [do_app_def, subscript_exn_v_def]
    \\ qmatch_goalsub_abbrev_tac `Num (ABS i)`
    \\ Q.ISPEC_THEN `vr` (drule_then drule) EVERY2_LUPDATE_same
    \\ disch_then (qspec_then `Num (ABS i)` assume_tac)
    \\ drule_then (drule_then drule) simple_state_rel_store_assign
    \\ simp [sv_rel_cases, PULL_EXISTS]
    \\ disch_then drule
    \\ rw []
    \\ simp [Unitv_def]
  )
  >~ [`Src Aupdate_unsafe`] >- (
    rpt strip_tac
    \\ gvs [do_app_def, AllCaseEqs(), SF DNF_ss]
    \\ rpt (pairarg_tac \\ gvs [])
    \\ drule_then (drule_then drule) simple_state_rel_store_lookup
    \\ fs [sv_rel_cases] \\ rw [] \\ rveq \\ fs []
    \\ imp_res_tac LIST_REL_LENGTH
    \\ simp [do_app_def, subscript_exn_v_def]
    \\ qmatch_goalsub_abbrev_tac `Num (ABS i)`
    \\ Q.ISPEC_THEN `vr` (drule_then drule) EVERY2_LUPDATE_same
    \\ disch_then (qspec_then `Num (ABS i)` assume_tac)
    \\ drule_then (drule_then drule) simple_state_rel_store_assign
    \\ simp [sv_rel_cases, PULL_EXISTS]
    \\ disch_then drule
    \\ rw []
    \\ simp [Unitv_def]
  )
  >~ [`Src Aalloc`] >- (
    rpt strip_tac
    \\ gvs [do_app_def, AllCaseEqs(), SF DNF_ss, ELIM_UNCURRY]
    \\ rw [subscript_exn_v_def, semanticPrimitivesTheory.store_alloc_def]
    \\ fs [simple_state_rel_def]
    \\ res_tac
    \\ fs [LIST_REL_APPEND_suff, LIST_REL_REPLICATE_same, sv_rel_cases,
           PULL_EXISTS]
    \\ imp_res_tac LIST_REL_LENGTH \\ gvs []
  )
  >~ [`Src ListAppend`] >- (
    rpt strip_tac
    \\ gvs [do_app_def, AllCaseEqs(), SF DNF_ss]
    \\ imp_res_tac simple_v_to_list_v_rel
    \\ gvs []
    \\ simp [do_app_def]
    \\ drule_then irule simple_v_rel_list_to_v
    \\ simp [LIST_REL_APPEND_suff]
  )
  >~ [`Src Opref`] >- (
    rpt strip_tac
    \\ gvs [do_app_def, AllCaseEqs(), SF DNF_ss, ELIM_UNCURRY,
            semanticPrimitivesTheory.store_alloc_def]
    \\ fs [simple_state_rel_def]
    \\ res_tac
    \\ fs [LIST_REL_APPEND_suff, sv_rel_cases, PULL_EXISTS]
    \\ imp_res_tac LIST_REL_LENGTH \\ gvs []
  )
  >~ [`Src Aw8alloc`] >- (
    rpt strip_tac
    \\ gvs [do_app_def, AllCaseEqs(), SF DNF_ss, ELIM_UNCURRY,
            semanticPrimitivesTheory.store_alloc_def]
    \\ rw [subscript_exn_v_def, Boolv_def]
    \\ fs [simple_state_rel_def]
    \\ res_tac
    \\ fs [LIST_REL_APPEND_suff, LIST_REL_REPLICATE_same, sv_rel_cases,
           PULL_EXISTS]
    \\ imp_res_tac LIST_REL_LENGTH \\ gvs []
  )
  >~ [`Src AallocFixed`] >- (
    rpt strip_tac
    \\ gvs [do_app_def, AllCaseEqs(), SF DNF_ss, ELIM_UNCURRY,
            semanticPrimitivesTheory.store_alloc_def]
    \\ fs [simple_state_rel_def]
    \\ res_tac
    \\ fs [LIST_REL_APPEND_suff, sv_rel_cases, PULL_EXISTS]
    \\ imp_res_tac LIST_REL_LENGTH \\ gvs []
  )
  >~ [`Src PtrEq`] >- (
    rpt strip_tac
    \\ gvs [do_app_def, AllCaseEqs(), SF DNF_ss]
    \\ imp_res_tac simple_do_cmp_thm
    \\ `s1.ptr_eq_oracle = s2.ptr_eq_oracle` by fs [simple_state_rel_def]
    \\ gvs [Boolv_def, simple_val_rel_simps]
    \\ fs [simple_state_rel_def]
  )
  \\ rpt strip_tac
  \\ gvs [do_app_def, AllCaseEqs(), SF DNF_ss]
  \\ rpt (pairarg_tac \\ gvs [])
  \\ imp_res_tac LIST_REL_LENGTH
  >>> SELECT_LT_THEN (Q.RENAME_TAC [`do_cmp _ _ = Cmp_val _`])
        (drule_then (drule_then imp_res_tac) simple_do_cmp_thm)
  >>> SELECT_LT_THEN (Q.RENAME_TAC [`store_lookup _ _ = SOME _`])
        (drule_then (drule_then imp_res_tac) simple_state_rel_store_lookup)
  >>> SELECT_LT_THEN (Q.RENAME_TAC [`store_assign _ _ _ = SOME _`])
        (drule_then (drule_then imp_res_tac) simple_state_rel_store_assign)
  >>> SELECT_LT_THEN (Q.RENAME_TAC [`v_to_list _ = SOME _`])
        (drule_then (drule_then drule) simple_v_to_list_v_rel)
  >>> SELECT_LT_THEN (Q.RENAME_TAC [`v_to_char_list _ = SOME _`])
        (drule_then (drule_then drule) simple_v_to_char_list_v_rel)
  \\ gvs [simple_val_rel_simps, simple_basic_val_rel_def, v_container_xs_def]
  \\ rw [div_exn_v_def, Boolv_def, subscript_exn_v_def, Unitv_def, chr_exn_v_def]
  >~ [`vs_to_string _ = SOME _`]
  >- (imp_res_tac simple_vs_to_string_v_rel \\ gvs [])
  >~ [`vr (list_to_v _) (list_to_v _)`]
  >- (
    drule_then irule simple_v_rel_list_to_v
    \\ irule listTheory.EVERY2_refl
    \\ simp [MEM_MAP, PULL_EXISTS])
  \\ fs [sv_rel_cases, PULL_EXISTS, LIST_REL_EL_EQN]
  >~ [`store_assign _ (Refv _) _`]
  >- (first_x_assum drule \\ rw [] \\ fs [])
  >>~- ([`store_lookup _ _ = SOME _`],
    imp_res_tac simple_state_rel_store_lookup \\ fs [sv_rel_cases])
  >>~- ([`sr (_ with globals := _) _`],
    fs [simple_state_rel_def]
    \\ first_x_assum irule
    \\ res_tac
    \\ imp_res_tac LIST_REL_LENGTH
    \\ simp [EVERY2_LUPDATE_same, optionTheory.OPTREL_def, LIST_REL_APPEND_EQ,
             LIST_REL_REPLICATE_same])
  \\ fs [simple_state_rel_def, LIST_REL_EL_EQN]
  \\ res_tac
  \\ gvs [optionTheory.OPTREL_def]
QED

Definition store_v_vs_def[simp]:
  store_v_vs (Varray vs) = vs /\
  store_v_vs (Refv v) = [v] /\
  store_v_vs (Thunk m v) = [v] /\
  store_v_vs (W8array xs) = []
End

Definition result_vs_def[simp]:
  result_vs (Rval xs) = xs /\
  result_vs (Rerr (Rraise x)) = [x] /\
  result_vs (Rerr (Rabort y)) = []
End

(* no join points and no exits; source_to_flat produces only such code *)
Definition no_exit_def[simp]:
  (no_exit (flatLang$Raise t e) ⇔ no_exit e) ∧
  (no_exit (Handle t e pes) ⇔ no_exit e ∧ EVERY no_exit (row_exps pes)) ∧
  (no_exit (Lit t l) ⇔ T) ∧
  (no_exit (Con t n es) ⇔ EVERY no_exit es) ∧
  (no_exit (Var_local t v) ⇔ T) ∧
  (no_exit (Fun t v e) ⇔ no_exit e) ∧
  (no_exit (App t op es) ⇔ EVERY no_exit es) ∧
  (no_exit (If t x1 x2 x3) ⇔ no_exit x1 ∧ no_exit x2 ∧ no_exit x3) ∧
  (no_exit (Mat t e pes) ⇔ no_exit e ∧ EVERY no_exit (row_exps pes)) ∧
  (no_exit (Let t vo e1 e2) ⇔ no_exit e1 ∧ no_exit e2) ∧
  (no_exit (Letrec t funs e) ⇔
    EVERY no_exit (MAP (SND o SND) funs) ∧ no_exit e) ∧
  (no_exit (Join t xs e1 e2) ⇔ F) ∧
  (no_exit (Exit t n es) ⇔ F) ∧
  (no_exit (Tick t e) ⇔ no_exit e)
Termination
  WF_REL_TAC ‘measure flatLang$exp_size’ \\ rw []
  \\ imp_res_tac MEM_row_exps_size
  \\ imp_res_tac MEM_list_size
  \\ pop_assum $ qspec_then ‘exp_size’ mp_tac
  \\ gvs [list_size_pair_size_MAP_FST_SND]
End

Definition no_Mat_def[simp]:
  (no_Mat (flatLang$Raise t e) <=> no_Mat e) /\
  (no_Mat (Lit t l) <=> T) /\
  (no_Mat (Var_local t v) <=> T) /\
  (no_Mat (Con t n es) <=> EVERY no_Mat es) /\
  (no_Mat (App t op es) <=> EVERY no_Mat es) /\
  (no_Mat (Fun t v e) <=> no_Mat e) /\
  (no_Mat (If t x1 x2 x3) <=> no_Mat x1 /\ no_Mat x2 /\ no_Mat x3) /\
  (no_Mat (Let t vo e1 e2) <=> no_Mat e1 /\ no_Mat e2) /\
  (no_Mat (Mat t e pes) <=> F) /\
  (no_Mat (Handle t e pes) <=> no_Mat e /\ EVERY no_Mat (row_exps pes) /\
    (case pes of [(Pvar _, NONE, _)] => T | _ => F)) /\
  (no_Mat (Letrec t funs e) <=> EVERY no_Mat (MAP (SND o SND) funs) /\ no_Mat e) /\
  (no_Mat (Join t xs e1 e2) <=> no_Mat e1 /\ no_Mat e2) /\
  (no_Mat (Exit t n es) <=> EVERY no_Mat es) /\
  (no_Mat (Tick t e) <=> no_Mat e)
Termination
  WF_REL_TAC `measure (flatLang$exp_size)` \\ rw []
  \\ imp_res_tac MEM_row_exps_size
  \\ imp_res_tac MEM_list_size
  \\ pop_assum $ qspec_then ‘exp_size’ mp_tac
  \\ gvs [list_size_pair_size_MAP_FST_SND]
End

Definition no_Mat_decs_def[simp]:
  no_Mat_decs [] = T /\
  no_Mat_decs (e::xs) = (no_Mat e /\ no_Mat_decs xs)
End

Definition mk_flat_install_conf_def:
  mk_flat_install_conf cc co =
    <| compile := cc ; compile_oracle := co |> : 'c flatSem$install_config
End
