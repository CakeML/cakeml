(*
  Correctness proof for flat_to_clos
*)
Theory flat_to_closProof
Ancestors
  misc[qualified] flatProps closProps flat_to_clos
  backendProps backend_common[qualified] semanticPrimitives ast
  semanticPrimitivesProps flatLang flatSem closSem
  clos_interpProof raised
Libs
  preamble helperLib[qualified] induct_tweakLib[qualified]

Theorem evaluate_compile_shift:
  evaluate ([compile_shift tra sz sh xs],env,s) =
  evaluate ([Op tra (WordOp (WordShiftVar sz sh)) xs],env,s)
Proof
  Cases_on `sz` >> simp [compile_shift_def] >>
  rpt (TOP_CASE_TAC >> simp [])
  >~ [`WordShiftVar W8`] >- (
    qmatch_goalsub_rename_tac `Op tra (WordOp (WordShift W8 sh (Num n))) [x]` >>
    simp [evaluate_def, do_app_def, do_int_app_def] >>
    Cases_on `evaluate ([x],env,s)` >>
    rename1 `evaluate ([x],env,s) = (res,s1)` >>
    Cases_on `res` >> simp [] >>
    drule evaluate_SING >>
    disch_then (qx_choose_then `v` SUBST_ALL_TAC) >>
    Cases_on `v` >> simp [do_word_app_def] >>
    DEEP_INTRO_TAC some_intro >> simp [] >>
    rpt strip_tac >> DEEP_INTRO_TAC some_intro >> simp [FORALL_PROD] >>
    qexists_tac `n2w (Num n)` >> Cases_on `n` >> gvs []) >>
  qmatch_goalsub_rename_tac `Op tra (WordOp (WordShift W64 sh (w2n n))) [x]` >>
  simp [evaluate_def, do_app_def, make_const_def] >>
  Cases_on `evaluate ([x],env,s)` >>
  rename1 `evaluate ([x],env,s) = (res,s1)` >>
  Cases_on `res` >> simp [] >>
  drule evaluate_SING >>
  disch_then (qx_choose_then `v` SUBST_ALL_TAC) >>
  Cases_on `v` >> simp [do_word_app_def]
QED

Theorem compile_shift_props:
  closProps$set_globals (compile_shift tra sz sh xs) = elist_globals xs /\
  esgc_free (compile_shift tra sz sh xs) = EVERY esgc_free xs /\
  contains_App_SOME max_app [compile_shift tra sz sh xs] =
    contains_App_SOME max_app xs /\
  every_Fn_vs_NONE [compile_shift tra sz sh xs] = every_Fn_vs_NONE xs /\
  no_mti (compile_shift tra sz sh xs) = EVERY no_mti xs
Proof
  Cases_on `sz` >> simp [compile_shift_def] >>
  rpt (TOP_CASE_TAC >>
       simp [closPropsTheory.set_globals_def, op_gbag_def, esgc_free_def,
             contains_App_SOME_def, every_Fn_vs_NONE_def, no_mti_def, SF ETA_ss])
QED

(* flat_to_clos evaluates the arguments of Exit right to left and leaves them
   in that order *)
Definition exit_rel_def[simp]:
  exit_rel R (Exn v) (Exn w) = R v w ∧
  exit_rel R (ExitTo m vs) (ExitTo n ws) = (m = n ∧ LIST_REL R (REVERSE vs) ws) ∧
  exit_rel R _ _ = F
End

Theorem exit_rel_simps[simp]:
  (exit_rel R (Exn v) x ⇔ ∃w. x = Exn w ∧ R v w) ∧
  (exit_rel R (ExitTo m vs) x ⇔ ∃ws. x = ExitTo m ws ∧ LIST_REL R (REVERSE vs) ws)
Proof
  Cases_on ‘x’ \\ simp [] \\ metis_tac []
QED

Theorem LIST_REL_EL: (* TODO: move *)
  !xs ys r.
    LIST_REL r xs ys <=>
    (LENGTH xs = LENGTH ys) /\
    !n. n < LENGTH ys ==> r (EL n xs) (EL n ys)
Proof
  Induct \\ Cases_on `ys` \\ fs [] \\ rw [] \\ eq_tac \\ rw []
  THEN1 (Cases_on `n` \\ fs [])
  THEN1 (first_x_assum (qspec_then `0` mp_tac) \\ fs [])
  \\ first_x_assum (qspec_then `SUC n` mp_tac) \\ fs []
QED

Theorem encode_ctor_tag_simps[local,simp]:
  encode_ctor_tag tag NONE = backend_common$runtime_exn_tag tag /\
  encode_ctor_tag nil_tag (SOME ty) = nil_tag /\
  encode_ctor_tag cons_tag (SOME ty) = cons_tag /\
  encode_ctor_tag true_tag (SOME ty) = true_tag /\
  encode_ctor_tag false_tag (SOME ty) = false_tag /\
  encode_ctor_tag (if b then 1 else 0) (SOME ty) = if b then 1 else 0
Proof
  Cases_on `b` >>
  simp [encode_ctor_tag_def, backend_commonTheory.nil_tag_def,
        backend_commonTheory.cons_tag_def, backend_commonTheory.true_tag_def,
        backend_commonTheory.false_tag_def, backend_commonTheory.runtime_ctor_tag_def]
QED

Inductive v_rel:
  (!n b. v_rel (Loc b n) (RefPtr b n)) /\
  (!i. v_rel (Litv (IntLit i)) (Number i)) /\
  (!c. v_rel (Litv (Char c)) (Number (& (ORD c)))) /\
  (!s. v_rel (Litv (StrLit s)) (ByteVector (MAP (n2w o ORD) (explode s)))) /\
  (!b. v_rel (Litv (Word8 b)) (Number (& (w2n b)))) /\
  (!w. v_rel (Litv (Word64 w)) (Word64 w)) /\
  (!f. v_rel (Litv (Float64 f)) (Word64 f)) /\
  (!vs ws. LIST_REL v_rel vs ws ==> v_rel (Conv NONE vs) (Block 0 ws)) /\
  (!vs ws t r. LIST_REL v_rel vs ws ==> v_rel (Conv (SOME (t,r)) vs) (Block (encode_ctor_tag t r) ws)) /\
  (!vs ws. LIST_REL v_rel vs ws ==> v_rel (Vectorv vs) (Block 0 ws)) /\
  (!env m db.
    (!n x. ALOOKUP env.v n = SOME x ==>
           findi (SOME n) m < LENGTH db /\
           v_rel x (EL (findi (SOME n) m) db)) ==>
     env_rel env (m:mlstring option list) (db:closSem$v list)) /\
  (!env m db n e.
     env_rel env m db /\ no_Mat e ==>
     v_rel (Closure env n e)
           (Closure NONE [] db 1 (HD (compile (SOME n::m) [e])))) /\
  (!funs n env m db.
    n < LENGTH funs /\ env_rel env m db /\ ALL_DISTINCT (MAP FST funs) /\
    EVERY no_Mat (MAP (SND o SND) funs) ==>
     v_rel (Recclosure env funs (FST (EL n funs)))
      (Recclosure NONE [] db (MAP
            (λ(f,v,x). (1, HD (compile
                       (SOME v::(MAP (λn. SOME (FST n)) funs ++ m))
                       [x]))) funs) n))
End

Theorem v_rel_def =
  [``v_rel (Loc b n) x1``,
   ``v_rel (Litv (IntLit l1)) x1``,
   ``v_rel (Litv (StrLit s)) x1``,
   ``v_rel (Litv (Char c)) x1``,
   ``v_rel (Litv (Word8 b)) x1``,
   ``v_rel (Litv (Word64 w)) x1``,
   ``v_rel (Litv (Float64 w)) x1``,
   ``v_rel (Vectorv y) x1``,
   ``v_rel (Conv x y) x1``,
   ``v_rel (Closure x y z) x1``,
   ``v_rel (Recclosure x y t) x1``]
  |> map (SIMP_CONV (srw_ss()) [Once v_rel_cases])
  |> LIST_CONJ

Theorem env_rel_def = ``env_rel env m db`` |> ONCE_REWRITE_CONV [v_rel_cases];

Definition store_rel_def:
  store_rel refs t_refs =
    !i. if LENGTH refs <= i then FLOOKUP t_refs i = NONE else
          case EL i refs of
          | Refv v => (?x. FLOOKUP t_refs i = SOME (ValueArray [x]) /\ v_rel v x)
          | Thunk m v => (?x. FLOOKUP t_refs i = SOME (Thunk m x) /\ v_rel v x)
          | Varray vs => (?xs. FLOOKUP t_refs i = SOME (ValueArray xs) /\
                               LIST_REL v_rel vs xs)
          | W8array bs => FLOOKUP t_refs i = SOME (ByteArray bs)
End

Definition inc_compile_decs'_def:
  inc_compile_decs' decs = (compile_decs decs ++
    compile_decs [Con None NONE []], [])
End

Definition install_config_rel'_def:
  install_config_rel' ic co cc = (
    (!i. no_Mat_decs (SND (ic.compile_oracle i))) /\
    co = pure_co inc_compile_decs' o ic.compile_oracle /\
    ic.compile = pure_cc inc_compile_decs' cc
  )
End

Definition state_rel_def:
  state_rel (s:('c, 'ffi) flatSem$state) (t:('c,'ffi) closSem$state) <=>
    1 <= t.max_app ∧
    s.ffi = t.ffi ∧
    s.clock = t.clock ∧
    store_rel s.refs t.refs ∧
    LENGTH t.globals ≠ 0 ∧
 (* HD t.globals = SOME (Closure NONE [] [] 1 clos_interpreter) ∧ *)
    LIST_REL (OPTREL v_rel) s.globals (TL t.globals) ∧
    install_config_rel' s.eval_config t.compile_oracle t.compile ∧
    s.ptr_eq_oracle = t.ptr_eq_oracle
End

Theorem v_rel_to_list:
  !x y xs. v_rel x y /\ flatSem$v_to_list x = SOME xs ==>
           ?ys. closSem$v_to_list y = SOME ys /\ LIST_REL v_rel xs ys
Proof
  ho_match_mp_tac flatSemTheory.v_to_list_ind \\ fs [v_rel_def]
  \\ rpt strip_tac \\ fs [flatSemTheory.v_to_list_def,v_to_list_def]
  \\ rveq \\ fs [] \\ fs [option_case_eq] \\ rveq \\ fs [PULL_EXISTS]
QED

Theorem IMP_v_rel_to_list:
  !xs ys.
    LIST_REL v_rel xs ys ==>
    v_rel (list_to_v xs) (list_to_v ys)
Proof
  Induct \\ Cases_on `ys`
  \\ fs [flatSemTheory.list_to_v_def,list_to_v_def,v_rel_def]
QED

Theorem lookup_refv:
  state_rel s1 t1 /\ store_lookup i s1.refs = SOME (Refv v) ==>
  ?w. FLOOKUP t1.refs i = SOME (ValueArray [w]) /\ v_rel v w
Proof
  gvs [state_rel_def,store_rel_def] \\ rw []
  \\ gvs [store_lookup_def]
  \\ first_x_assum (qspec_then `i` mp_tac) \\ gvs []
QED

Theorem lookup_byte_array:
  state_rel s1 t1 /\ store_lookup i s1.refs = SOME (W8array bytes) ==>
  FLOOKUP t1.refs i = SOME (ByteArray bytes)
Proof
  fs [state_rel_def,store_rel_def] \\ rw []
  \\ fs [store_lookup_def]
  \\ first_x_assum (qspec_then `i` mp_tac) \\ fs []
QED

Theorem lookup_array:
  state_rel s1 t1 /\ store_lookup i s1.refs = SOME (Varray vs) ==>
  ?ws. FLOOKUP t1.refs i = SOME (ValueArray ws) /\ LIST_REL v_rel vs ws
Proof
  fs [state_rel_def,store_rel_def] \\ rw []
  \\ fs [store_lookup_def]
  \\ first_x_assum (qspec_then `i` mp_tac) \\ fs []
QED

Theorem smallnum_witness_bound[local]:
  state_rel s t /\ v_rel v w /\
  flatSem$index_witness_length s.refs v = SOME len ==>
  ?limit. closSem$smallnum_witness_length t.refs w = SOME limit /\ len <= limit
Proof
  rpt strip_tac
  \\ Cases_on `v`
  \\ gvs [flatSemTheory.index_witness_length_def]
  >~ [`v_rel (flatSem$Litv _) _`] >- (
    qmatch_asmsub_rename_tac `v_rel (flatSem$Litv literal) _`
    \\ Cases_on `literal`
    \\ gvs [flatSemTheory.index_witness_length_def,v_rel_def,
            closSemTheory.smallnum_witness_length_def])
  >~ [`store_lookup`] >- (
    gvs [v_rel_def, AllCaseEqs()]
    \\ imp_res_tac lookup_byte_array
    \\ imp_res_tac lookup_array
    \\ imp_res_tac LIST_REL_LENGTH
    \\ simp [closSemTheory.smallnum_witness_length_def])
  \\ gvs [v_rel_def, closSemTheory.smallnum_witness_length_def]
  \\ imp_res_tac LIST_REL_LENGTH
  \\ simp []
QED

Theorem smallnum_args_bound[local]:
  state_rel s t /\ LIST_REL v_rel (REVERSE witnesses) ws /\
  backendProps$unsafe_index_bound (flatSem$index_witness_length s.refs)
    witnesses = SOME bound ==>
  ?target_bound.
    backendProps$unsafe_index_bound (closSem$smallnum_witness_length t.refs)
      ws = SOME target_bound /\ LENGTH witnesses < 2 /\
    !i. index_in_bounds bound i ==> index_in_bounds target_bound i
Proof
  rpt strip_tac
  \\ namedCases_on `witnesses` ["", "witness rest"]
  \\ gvs [backendPropsTheory.unsafe_index_bound_def]
  \\ namedCases_on `rest` ["", "extra tail"]
  \\ gvs [backendPropsTheory.unsafe_index_bound_def, AllCaseEqs()]
  \\ drule_all smallnum_witness_bound
  \\ disch_then (qx_choose_then `limit` strip_assume_tac)
  \\ qexists_tac `SOME limit`
  \\ simp []
  \\ metis_tac [index_in_bounds_mono]
QED

Theorem compile_unsafe_index_arity[local]:
  2 <= LENGTH xs /\ LENGTH xs <= 3 ==>
  compile_unsafe_index tt f xs = f xs
Proof
  strip_tac
  \\ simp [compile_unsafe_index_def]
  \\ IF_CASES_TAC \\ simp []
  \\ decide_tac
QED

Theorem dest_const_SOME[local]:
  dest_const e = SOME i ==>
  (?tt. e = Op tt (IntOp (Const i)) []) \/
  ?tt t1 t2 j.
    e = Op tt (IntOp (Smallnum SmallSub))
          [Op t1 (IntOp (Const j)) []; Op t2 (IntOp (Const 0)) []] /\
    i = -j /\ 0 <= j /\ j < 2 ** 30
Proof
  simp [oneline dest_const_def, AllCaseEqs()]
  \\ rw []
QED

Theorem evaluate_dest_const[local]:
  dest_const e = SOME i ==>
  !db t. evaluate ([e],db,t) = (Rval [Number i],t)
Proof
  strip_tac
  \\ drule dest_const_SOME \\ rw []
  >- simp [evaluate_def, do_app_def, do_int_app_def]
  \\ `-1073741824 <= j /\ -j < 1073741824` by intLib.ARITH_TAC
  \\ simp [evaluate_def, do_app_def, do_int_app_def, bounded_smallnum_app_def,
           smallnum_app_def, index_in_bounds_def]
QED

Theorem dest_const_arg_SOME[local]:
  dest_const_arg xs = SOME (i,x) <=>
  ?e. xs = [e; x] /\ dest_const e = SOME i
Proof
  simp [oneline dest_const_arg_def, AllCaseEqs()]
  \\ eq_tac \\ rw [] \\ simp []
QED

Theorem evaluate_compile_smallnum_const_arith_err[local]:
  evaluate (xs,db,t) = (Rerr err,t1) /\
  evaluate ([compile_smallnum_arith tt a xs],db,t) = (Rerr err,t1) ==>
  evaluate ([compile_smallnum_const_arith tt a xs],db,t) = (Rerr err,t1)
Proof
  rpt strip_tac
  \\ simp [compile_smallnum_const_arith_def]
  \\ Cases_on `dest_const_arg xs` \\ simp []
  \\ qmatch_asmsub_rename_tac `dest_const_arg xs = SOME const_arg`
  \\ PairCases_on `const_arg`
  \\ gvs [dest_const_arg_SOME]
  \\ drule evaluate_dest_const \\ strip_tac
  \\ qmatch_asmsub_rename_tac `evaluate ([_; arg],db,t)`
  \\ `evaluate ([arg],db,t) = (Rerr err,t1)` by (
    qpat_x_assum `evaluate ([_; _],_,_) = _` mp_tac
    \\ simp [evaluate_def, AllCaseEqs()])
  \\ Cases_on `a` \\ simp []
  \\ rpt (CASE_TAC \\ simp [])
  \\ gvs [evaluate_def, do_app_def, do_int_app_def]
QED

Theorem lookup_thunk:
  state_rel s1 t1 /\ store_lookup i s1.refs = SOME (Thunk m v) ==>
  ?w. FLOOKUP t1.refs i = SOME (Thunk m w) /\ v_rel v w
Proof
  gvs [state_rel_def,store_rel_def] \\ rw []
  \\ gvs [store_lookup_def]
  \\ first_x_assum (qspec_then `i` mp_tac) \\ gvs []
QED

Theorem env_rel_CONS_upd[local]:
  env_rel (env with v updated_by f) m db /\ v_rel v1 v2 ==>
  env_rel (env with v updated_by (\xs. (n,v1) :: f xs)) (SOME n :: m) (v2 :: db)
Proof
  fs [env_rel_def,findi_def,GSYM ADD1]
  \\ rw [] \\ fs [] \\ rw [] \\ fs []
QED

Theorem env_rel_CONS[local]:
  env_rel (env with <| v := xs |>) m db /\ v_rel v1 v2 ==>
  env_rel (env with <| v := (n,v1) :: xs |>) (SOME n :: m) (v2 :: db)
Proof
  simp [K_DEF, env_rel_CONS_upd]
QED

Theorem env_rel_APPEND[local]:
  !name_prefix prefix db_prefix env m db.
    env_rel env m db /\
    LIST_REL v_rel (MAP SND prefix) db_prefix /\
    name_prefix = MAP (SOME o FST) prefix ==>
    env_rel (env1 with <| v := prefix ++ env.v |>) (name_prefix ++ m)
      (db_prefix ++ db)
Proof
  Induct \\ fs []
  THEN1 (rw[env_rel_def])
  \\ Cases_on `prefix` \\ fs [PULL_EXISTS] \\ rw []
  \\ PairCases_on `h` \\ fs []
  \\ match_mp_tac env_rel_CONS
  \\ fs []
QED

Definition initial_state'_def:
  initial_state' b ffi ma code co cc pe k =
    <| max_app := ma; clock := k; ffi := ffi; code := code; compile := cc;
       compile_oracle := co;
       globals := [SOME (if b then
                           Closure NONE [] [] 1 clos_interpreter
                         else Unit)];
       refs := FEMPTY; ptr_eq_oracle := pe|>
End

Theorem initate_state'_clock[simp,local]:
  (initial_state' b ffi max_app FEMPTY co cc pe k' with clock := k) =
  initial_state' b ffi max_app FEMPTY co cc pe k ∧
  (initial_state' b ffi max_app FEMPTY co cc pe k).clock = k
Proof
  fs [initial_state'_def]
QED

Theorem state_rel_initial_state:
  0 < max_app /\ install_config_rel' ec co cc ==>
  state_rel (initial_state ffi k ec pe)
            (initial_state' b ffi max_app FEMPTY co cc pe k)
Proof
  fs [state_rel_def,flatSemTheory.initial_state_def,initial_state'_def,store_rel_def]
QED

Theorem state_rel_IMP_clock[local]:
  state_rel s t ==> s.clock = t.clock
Proof
  fs [state_rel_def]
QED

Theorem state_rel_dec_clock[local]:
  state_rel s t ==> s.clock = t.clock /\
    state_rel (dec_clock s) (dec_clock 1 t)
Proof
  fs [state_rel_def, flatSemTheory.dec_clock_def, dec_clock_def]
QED

val s = ``s:('c, 'ffi) flatSem$state``;
val t = ``t:('c, 'ffi) closSem$state``;

val exps_goal =
  ``\env ^s es.
      !m db res1 s1 ^t.
        evaluate env s es = (s1,res1) /\ state_rel s t /\ env_rel env m db /\
        EVERY no_Mat es /\ res1 <> Rerr (Rabort Rtype_error) ==>
        ?res2 t1.
          evaluate (compile m es, db, t) = (res2,t1) /\ state_rel s1 t1 /\
          result_rel (LIST_REL v_rel) (exit_rel v_rel) res1 res2``

val dec_goal =
  ``\^s d. !res1 s1 ^t.
    evaluate_dec s d = (s1,res1) ∧ state_rel s t ∧
    no_Mat_decs [d] /\ res1 ≠ SOME (Rabort Rtype_error) ⇒
    ∃res2 t1.
      evaluate (compile_decs [d],[],t) = (res2,t1) ∧ state_rel s1 t1 /\
      ?v.
        let res1' = (case res1 of NONE => Rval v | SOME e => Rerr e) in
          result_rel (LIST_REL (\x y. T)) (exit_rel v_rel) res1' res2``

Theorem evaluate_decs_sing:
  evaluate_decs s [d] = evaluate_dec s d
Proof
  simp [flatSemTheory.evaluate_def]
  \\ every_case_tac
QED

Theorem compile_correct:
  (∀env ^s es m db res1 s1 t.
     evaluate env s es = (s1,res1) ∧ state_rel s t ∧ env_rel env m db ∧
     EVERY no_Mat es ∧ res1 ≠ Rerr (Rabort Rtype_error) ⇒
     ∃res2 t1.
       evaluate (compile m es,db,t) = (res2,t1) ∧ state_rel s1 t1 ∧
       result_rel (LIST_REL v_rel) (exit_rel v_rel) res1 res2) ∧
  (∀env ^s v pes err nm e m db w res1 s1 t.
     evaluate_match env s v pes err = (s1,res1) ∧ pes = [(Pvar nm,NONE,e)] ∧
     state_rel s t ∧ env_rel env m db ∧ v_rel v w ∧ no_Mat e ∧
     res1 ≠ Rerr (Rabort Rtype_error) ⇒
     ∃res2 t1.
       evaluate (compile (SOME nm::m) [e],w::db,t) = (res2,t1) ∧
       state_rel s1 t1 ∧ result_rel (LIST_REL v_rel) (exit_rel v_rel) res1 res2) ∧
  ∀^s ds res1 s1 t.
    evaluate_decs s ds = (s1,res1) ∧ state_rel s t ∧ no_Mat_decs ds ∧
    res1 ≠ SOME (Rabort Rtype_error) ⇒
    ∃res2 t1.
      evaluate (compile_decs ds,[],t) = (res2,t1) ∧ state_rel s1 t1 ∧
      ∃v. (let
             res1' = case res1 of NONE => Rval v | SOME e => Rerr e
           in
             result_rel (LIST_REL (λx y. T)) (exit_rel v_rel) res1' res2)
Proof
  ho_match_mp_tac (flatSemTheory.evaluate_ind |> induct_tweakLib.list_single_induct)
  \\ rewrite_tac [evaluate_decs_sing]
  \\ rpt conj_tac
  >~ [`evaluate_match _ _ _ [] _`] >- simp []
  >~ [`evaluate_match _ _ _ (_::_) _`] >- suspend "match"
  >~ [`[] : flatLang$exp list`] >- suspend "nil"
  >~ [`_::_::_`] >- suspend "cons"
  >~ [`flatLang$Lit`] >- suspend "Lit"
  >~ [`flatLang$Raise`] >- suspend "Raise"
  >~ [`flatLang$Handle`] >- suspend "Handle"
  >~ [`flatLang$Con _ NONE`] >- suspend "Con_NONE"
  >~ [`flatLang$Con _ (SOME _)`] >- suspend "Con_SOME"
  >~ [`flatLang$Var_local`] >- suspend "Var_local"
  >~ [`flatLang$Fun`] >- suspend "Fun"
  >~ [`flatLang$App`] >- suspend "App"
  >~ [`flatLang$If`] >- suspend "If"
  >~ [`flatLang$Mat`] >- suspend "Mat"
  >~ [`flatLang$Let`] >- suspend "Let"
  >~ [`flatLang$Letrec`] >- suspend "Letrec"
  >~ [`flatLang$Tick`] >- suspend "Tick"
  >~ [`flatLang$Join`] >- suspend "Join"
  >~ [`flatLang$Exit`] >- suspend "Exit"
  >~ [`evaluate_dec _ _`] >- suspend "dec"
  >~ [`evaluate_decs _ []`] >- suspend "decs_nil"
  >~ [`evaluate_decs _ (_ :: _)`] >- suspend "decs_cons"
QED

Resume compile_correct[nil]:
  fs [evaluate_def,flatSemTheory.evaluate_def,compile_def]
QED

Resume compile_correct[cons]:
  rpt strip_tac
  \\ fs [evaluate_def,compile_def,flatSemTheory.evaluate_def]
  \\ fs [pair_case_eq] \\ fs []
  \\ first_x_assum drule
  \\ disch_then drule
  \\ impl_tac THEN1 (CCONTR_TAC \\ fs [])
  \\ strip_tac \\ fs [evaluate_APPEND]
  \\ fs [result_case_eq] \\ rveq \\ fs []
  \\ fs [pair_case_eq] \\ fs []
  \\ rveq \\ fs []
  \\ first_x_assum drule
  \\ disch_then drule
  \\ impl_tac THEN1 (CCONTR_TAC \\ fs [])
  \\ strip_tac \\ fs []
  \\ qpat_x_assum `_ = (s1,res1)` mp_tac
  \\ TOP_CASE_TAC \\ fs []
  \\ strip_tac \\ rveq \\ fs []
  \\ imp_res_tac evaluate_sing \\ fs []
QED

Resume compile_correct[Lit]:
  fs [flatSemTheory.evaluate_def,compile_def]
  \\ Cases_on `l` \\ fs [PULL_EXISTS]
  \\ once_rewrite_tac [CONJUNCT2 v_rel_cases] \\ fs []
  \\ fs [compile_lit_def,evaluate_def,do_app_def,do_int_app_def,make_const_def]
QED

Resume compile_correct[Tick]:
  rpt strip_tac
  \\ fs [evaluate_def,compile_def,flatSemTheory.evaluate_def]
  \\ fs [pair_case_eq] \\ fs []
  \\ first_x_assum drule
  \\ disch_then drule
  \\ impl_tac THEN1 (CCONTR_TAC \\ fs [])
  \\ strip_tac \\ fs []
  \\ fs [result_case_eq] \\ rveq \\ fs []
  \\ imp_res_tac flatPropsTheory.evaluate_sing \\ gvs []
  \\ drule_then strip_assume_tac state_rel_dec_clock
  \\ Cases_on ‘t1.clock = 0’ \\ gvs []
QED

Resume compile_correct[Raise]:
  fs [evaluate_def,flatSemTheory.evaluate_def,compile_def] \\ rw []
  \\ reverse (fs [pair_case_eq,result_case_eq]) \\ rveq \\ fs []
  \\ first_x_assum drule
  \\ disch_then drule \\ strip_tac \\ rveq \\ fs []
  \\ imp_res_tac flatPropsTheory.evaluate_sing \\ fs []
QED

Resume compile_correct[match]:
  rpt strip_tac \\ gvs []
  \\ gvs [flatSemTheory.evaluate_def, pmatch_def, pat_bindings_def]
  \\ first_x_assum drule
  \\ disch_then irule \\ simp []
  \\ irule env_rel_CONS \\ fs [env_rel_def]
QED

Theorem dest_pat_from_case:
  (case pes of [(Pvar _, NONE, _)] => T | _ => F) ==>
  ?nm rhs. pes = [(Pvar nm, NONE, rhs)]
Proof
  EVERY_CASE_TAC \\ simp []
QED

Resume compile_correct[Handle]:
  rpt strip_tac
  \\ fs [evaluate_def,compile_def,flatSemTheory.evaluate_def]
  \\ imp_res_tac dest_pat_from_case
  \\ fs [pair_case_eq] \\ gvs [dest_pat_def, evaluate_def]
  \\ first_x_assum drule
  \\ disch_then drule
  \\ impl_tac THEN1 (CCONTR_TAC \\ fs [])
  \\ strip_tac \\ fs []
  \\ gvs [AllCaseEqs()]
  \\ first_x_assum irule \\ simp []
QED

Resume compile_correct[Let]:
  rpt strip_tac
  \\ fs [evaluate_def,compile_def,flatSemTheory.evaluate_def]
  \\ fs [pair_case_eq] \\ fs []
  \\ first_x_assum drule
  \\ disch_then drule
  \\ impl_tac THEN1 (CCONTR_TAC \\ fs [])
  \\ strip_tac \\ fs []
  \\ fs [result_case_eq] \\ rveq \\ fs []
  \\ rveq \\ fs []
  \\ first_x_assum drule
  \\ imp_res_tac evaluate_sing \\ fs [] \\ rveq \\ fs []
  \\ rename [`v_rel v1 v2`]
  \\ `env_rel (env with v updated_by opt_bind n v1) (n::m) (v2::db)` by
   (fs [env_rel_def]
    \\ Cases_on `n` \\ fs [miscTheory.opt_bind_def,findi_def,GSYM ADD1]
    \\ rw [] \\ fs [])
  \\ disch_then drule
  \\ strip_tac \\ fs []
QED

Resume compile_correct[Join]:
  rpt strip_tac
  \\ fs [evaluate_def,compile_def,flatSemTheory.evaluate_def]
  \\ fs [pair_case_eq] \\ fs []
  \\ first_x_assum drule
  \\ disch_then drule
  \\ impl_tac THEN1 (CCONTR_TAC \\ fs [])
  \\ strip_tac \\ fs []
  \\ rename1 ‘evaluate env s [body] = (s2,r2)’
  \\ Cases_on ‘∃n vs. r2 = Rerr (Rraise (ExitTo n vs))’
  >- (
    gvs [] \\ gvs [AllCaseEqs()]
    \\ imp_res_tac LIST_REL_LENGTH \\ gvs []
    \\ first_x_assum irule \\ simp []
    \\ qspecl_then [‘REVERSE (MAP SOME xs)’,‘REVERSE (ZIP (xs,vs))’,‘ws’]
         mp_tac env_rel_APPEND
    \\ disch_then drule
    \\ simp [MAP_REVERSE, MAP_ZIP]
    \\ simp [env_rel_def, ALOOKUP_APPEND, alookup_distinct_reverse, MAP_ZIP])
  \\ gvs [AllCaseEqs()]
QED

Resume compile_correct[Exit]:
  rpt strip_tac
  \\ fs [evaluate_def,compile_def,flatSemTheory.evaluate_def]
  \\ fs [pair_case_eq] \\ fs []
  \\ first_x_assum drule
  \\ disch_then drule
  \\ impl_tac THEN1 (CCONTR_TAC \\ fs [])
  \\ strip_tac \\ fs []
  \\ fs [result_case_eq] \\ rveq \\ fs []
QED

Theorem LIST_REL_MAP_GENLIST[local]:
  !funs f1 f2 R.
    (!n. n < LENGTH funs ==> R (f1 (EL n funs)) (f2 n)) ==>
    LIST_REL R (MAP f1 funs) (GENLIST f2 (LENGTH funs))
Proof
  recInduct SNOC_INDUCT \\ fs []
  \\ fs [GENLIST,MAP_SNOC,LIST_REL_SNOC] \\ rpt strip_tac
  THEN1
   (first_x_assum match_mp_tac
    \\ metis_tac [EL_SNOC,DECIDE ``n<m ==> n < SUC m``])
  \\ first_x_assum (qspec_then `LENGTH l` mp_tac)
  \\ fs [SNOC_APPEND,EL_LENGTH_APPEND]
QED

Resume compile_correct[Letrec]:
  rpt strip_tac
  \\ fs [evaluate_def,compile_def,flatSemTheory.evaluate_def]
  \\ fs [EVERY_MAP]
  \\ CONV_TAC (DEPTH_CONV PairRules.PBETA_CONV) \\ fs []
  \\ rpt strip_tac \\ `1 <= t.max_app` by fs [state_rel_def] \\ fs []
  \\ fs [bool_case_eq, Q.ISPEC `(a, b)` EQ_SYM_EQ]
  \\ qmatch_goalsub_abbrev_tac `GENLIST recc`
  \\ first_x_assum drule
  \\ disch_then match_mp_tac
  \\ fs [build_rec_env_eq_MAP]
  \\ match_mp_tac env_rel_APPEND \\ fs []
  \\ simp [MAP_MAP_o, MAP_EQ_f, FORALL_PROD]
  \\ fs [MAP_MAP_o,o_DEF]
  \\ CONV_TAC (DEPTH_CONV PairRules.PBETA_CONV) \\ fs []
  \\ match_mp_tac LIST_REL_MAP_GENLIST \\ fs [Abbr`recc`]
  \\ once_rewrite_tac [v_rel_cases] \\ fs []
  \\ rw [MAP_EQ_f, FORALL_PROD]
  \\ qexists_tac `m`
  \\ simp [EVERY_MAP]
QED

Resume compile_correct[Fun]:
  fs [evaluate_def,flatSemTheory.evaluate_def,PULL_EXISTS,compile_def]
  \\ rpt strip_tac \\ `1 <= t.max_app` by fs [state_rel_def] \\ fs []
  \\ once_rewrite_tac [v_rel_cases] \\ fs []
  \\ metis_tac []
QED

Theorem dest_Constant_IMP:
  dest_Constant x = SOME c ⇔
    (∃t. x = Op t (BlockOp (Constant c)) []) ∨
    (∃t i. x = Op t (IntOp (Const i)) [] ∧ c = ConstInt i) ∨
    (∃t n. x = Op t (BlockOp (Cons n)) [] ∧ c = ConstCons n [])
Proof
  fs [DefnBase.one_line_ify NONE dest_Constant_def, AllCaseEqs()]
  \\ Cases_on ‘x’ \\ fs []
  \\ Cases_on ‘l’ \\ fs []
  \\ Cases_on ‘o'’ \\ fs []
  \\ eq_tac \\ rw []
QED

Theorem dest_Constants_IMP:
  ∀xs ys.
    dest_Constants xs = SOME ys ⇒
    LIST_REL (λx y. dest_Constant x = SOME y) xs ys
Proof
  Induct \\ fs [dest_Constants_def]
  \\ rw [] \\ gvs [AllCaseEqs()]
QED

Theorem dest_Constant_evaluate:
  dest_Constant x = SOME c ⇒
  evaluate ([x],db,s) = (Rval [make_const c], s)
Proof
  rw [] \\ imp_res_tac dest_Constant_IMP
  \\ gvs [evaluate_def,do_app_def,do_int_app_def,make_const_def]
QED

Theorem dest_Constants_evaluate:
  ∀xs x.
    dest_Constants xs = SOME x ⇒
    evaluate (xs,db,s) = (Rval (MAP make_const x), s)
Proof
  Induct \\ fs [dest_Constants_def]
  \\ rw [] \\ gvs [AllCaseEqs()]
  \\ imp_res_tac dest_Constant_evaluate \\ fs []
  \\ once_rewrite_tac [evaluate_CONS] \\ fs []
QED

Theorem evaluate_SmartCons:
  evaluate ([SmartCons t tag xs],db,s) = evaluate ([Op t (BlockOp (Cons tag)) xs],db,s)
Proof
  rw [SmartCons_def] \\ TRY CASE_TAC \\ fs [NULL_EQ]
  \\ fs [evaluate_def,do_app_def,make_const_def]
  \\ imp_res_tac dest_Constants_evaluate
  \\ fs [SF ETA_ss,MAP_REVERSE]
QED

Resume compile_correct[Con_NONE]:
  rpt strip_tac
  \\ fs [evaluate_def,compile_def,flatSemTheory.evaluate_def,evaluate_SmartCons]
  \\ fs [pair_case_eq,CaseEq"bool"] \\ fs []
  \\ first_x_assum drule
  \\ fs [EVERY_REVERSE, Q.ISPEC `no_Mat` ETA_THM]
  \\ (disch_then drule \\ impl_tac THEN1 (CCONTR_TAC \\ fs []))
  \\ strip_tac \\ fs []
  \\ fs [result_case_eq] \\ rveq \\ fs []
  \\ rveq \\ fs [] \\ fs [do_app_def]
  \\ once_rewrite_tac [v_rel_cases] \\ fs []
QED

Resume compile_correct[Con_SOME]:
  rpt strip_tac
  \\ fs [evaluate_def,compile_def,flatSemTheory.evaluate_def,evaluate_SmartCons]
  \\ fs [pair_case_eq,CaseEq"bool"] \\ fs []
  \\ first_x_assum drule
  \\ fs [EVERY_REVERSE, Q.ISPEC `no_Mat` ETA_THM]
  \\ (disch_then drule \\ impl_tac THEN1 (CCONTR_TAC \\ fs []))
  \\ strip_tac \\ fs []
  \\ fs [result_case_eq] \\ rveq \\ fs []
  \\ rveq \\ fs [] \\ fs [do_app_def]
  \\ once_rewrite_tac [v_rel_cases] \\ fs []
  \\ PairCases_on `cn` \\ fs []
QED

Resume compile_correct[Var_local]:
  fs [evaluate_def,flatSemTheory.evaluate_def,compile_def] \\ rpt strip_tac
  \\ pop_assum mp_tac \\ TOP_CASE_TAC \\ fs [env_rel_def]
QED

Theorem find_recfun_EL[local]:
  !l0 n.
    n < LENGTH l0 /\ ALL_DISTINCT (MAP FST l0) ==>
    find_recfun (FST (EL n l0)) l0 = SOME (SND (EL n l0))
Proof
  Induct \\ fs [] \\ simp [Once find_recfun_def,FORALL_PROD]
  \\ rpt strip_tac \\ Cases_on `n` \\ fs []
  \\ rw [] \\ fs [MEM_MAP] \\ fs [FORALL_PROD] \\ fs [MEM_EL]
  \\ metis_tac [PAIR,PAIR_EQ,FST]
QED

Theorem IMP_PAIR[local]:
  z = (x,y) ==> x = FST z /\ y = SND z
Proof
  Cases_on `z` \\ fs []
QED

Resume compile_correct[If]:
  rpt strip_tac
  \\ fs [evaluate_def,compile_def,flatSemTheory.evaluate_def]
  \\ fs [pair_case_eq] \\ fs []
  \\ first_x_assum drule
  \\ disch_then drule
  \\ impl_tac THEN1 (CCONTR_TAC \\ fs [])
  \\ strip_tac \\ fs []
  \\ fs [result_case_eq] \\ rveq \\ fs []
  \\ imp_res_tac evaluate_sing \\ fs [] \\ rveq \\ fs []
  \\ fs [option_case_eq] \\ fs []
  \\ fs [do_if_def,bool_case_eq] \\ rveq \\ fs []
  \\ first_x_assum drule
  \\ disch_then drule
  \\ strip_tac \\ fs []
  \\ fs [flatSemTheory.Boolv_def]
  \\ qpat_x_assum `v_rel _ _` mp_tac
  \\ once_rewrite_tac [v_rel_cases] \\ fs [Boolv_def]
QED

Resume compile_correct[Mat]:
  fs [no_Mat_def,dest_pat_thm]
QED

Theorem state_rel_LEAST:
  state_rel s1 t1 ==>
  (LEAST ptr. ptr ∉ FDOM t1.refs) = LENGTH s1.refs
Proof
  fs [state_rel_def,store_rel_def] \\ rw []
  \\ ho_match_mp_tac
    (WhileTheory.LEAST_ELIM
     |> ISPEC ``\x. x = LENGTH s1.refs``
     |> CONV_RULE (DEPTH_CONV BETA_CONV))
  \\ fs [] \\ rpt strip_tac \\ fs [FLOOKUP_DEF]
  THEN1
   (first_x_assum (qspec_then `LENGTH s1.refs` mp_tac)
    \\ fs [] \\ rw [] \\ asm_exists_tac \\ fs [])
  \\ `!i. i IN FDOM t1.refs <=> ~(LENGTH s1.refs <= i)` by
   (strip_tac \\ last_x_assum (qspec_then `i` mp_tac) \\ rw []
    \\ every_case_tac \\ fs[])
  \\ fs [] \\ CCONTR_TAC \\ fs []
  \\ `LENGTH s1.refs < ptr` by fs []
  \\ res_tac \\ fs []
QED

Theorem evaluate_Let_error:
  evaluate (es,env,s) = (Rerr err,s') ==>
  evaluate ([Let t es e],env,s) = (Rerr err,s')
Proof
  rw [evaluate_def]
QED

Theorem evaluate_Op_error:
  evaluate (es,env,s) = (Rerr err,s') ==>
  evaluate ([Op t op es],env,s) = (Rerr err,s')
Proof
  rw [evaluate_def]
QED

Theorem int_quot_rem_by_div_mod[local]:
  y ≠ 0 ⇒
  x quot y = (if x % y ≠ 0 ∧ (if x < 0 then 0 ≤ y else y < 0)
              then x / y + 1 else x / y) ∧
  x rem y = (if x % y ≠ 0 ∧ (if x < 0 then 0 ≤ y else y < 0)
             then x % y - y else x % y)
Proof
  strip_tac
  \\ Cases_on `x = 0`
  >- simp [integerTheory.INT_DIV_0, integerTheory.INT_MOD0,
           integerTheory.INT_QUOT_0, integerTheory.INT_REM0]
  \\ qspec_then `y` mp_tac integerTheory.INT_DIVISION
  \\ simp [] \\ disch_then (qspec_then `x` strip_assume_tac)
  \\ qabbrev_tac `d = x / y` \\ qabbrev_tac `m = x % y`
  \\ IF_CASES_TAC \\ simp []
  >- (
    conj_tac
    >- (
      irule integerTheory.INT_QUOT_UNIQUE \\ qexists_tac `m - y`
      \\ simp [integerTheory.INT_RDISTRIB, integerTheory.INT_ABS]
      \\ intLib.ARITH_TAC)
    \\ irule integerTheory.INT_REM_UNIQUE
    \\ simp [integerTheory.INT_ABS]
    \\ conj_tac
    >- (
      qexists_tac `d + 1` \\ simp [integerTheory.INT_RDISTRIB]
      \\ intLib.ARITH_TAC)
    \\ intLib.ARITH_TAC)
  \\ conj_tac
  >- (
    irule integerTheory.INT_QUOT_UNIQUE \\ qexists_tac `m`
    \\ simp [integerTheory.INT_ABS]
    \\ intLib.ARITH_TAC)
  \\ irule integerTheory.INT_REM_UNIQUE
  \\ simp [integerTheory.INT_ABS]
  \\ conj_tac >- (qexists_tac `d` \\ simp [])
  \\ intLib.ARITH_TAC
QED

Theorem evaluate_compile_trunc_div[local]:
  evaluate (xs,db,t) = (Rval ws,t1) ∧ 2 ≤ LENGTH ws ∧ k = LENGTH ws - 2 ∧
  EL k ws = Number y ∧ EL (k + 1) ws = Number x ⇒
  evaluate ([compile_trunc_div tt is_div k xs],db,t) =
    if y = 0 then (Rerr (Rraise (Exn (Block (backend_common$runtime_exn_tag div_tag) []))),t1)
    else (Rval [Number (if is_div then x quot y else x rem y)],t1)
Proof
  rpt strip_tac \\ gvs []
  \\ simp [compile_trunc_div_def, compile_quot_def, compile_rem_def,
           compile_sign_differs_def, evaluate_def, do_app_def, do_int_app_def,
           do_cmp_def, compare_int_eq_zero, EL_APPEND2, EL_APPEND1]
  \\ IF_CASES_TAC \\ simp []
  \\ Cases_on `is_div`
  \\ simp [evaluate_def, do_app_def, do_int_app_def, do_cmp_def, compare_int_eq_zero, EL_APPEND2,
           EL_APPEND1, rich_listTheory.EL_CONS]
  \\ simp [int_quot_rem_by_div_mod]
  \\ rw [] \\ gvs [Boolv_def, integerTheory.int_ge, integerTheory.INT_ADD_COMM]
QED

Theorem compile_op_evaluates_args:
  evaluate (xs,db,t) = (Rerr err,t1) /\
  op <> Src Opapp /\ op <> Src Eval /\ op <> Src (ThunkOp ForceThunk)
  ==>
  evaluate ([compile_op tra op xs],db,t) = (Rerr err,t1)
Proof
  Cases_on `op`
  >~ [`Src src`] >- (
    Cases_on `src`
    >~ [`Src (Arith _ _)`] >- (
      rename1 `Src (Arith a ty)` >> rw [compile_op_def] >>
      Cases_on `ty` >> Cases_on `a` >>
      simp [compile_arith_def, evaluate_compile_shift, evaluate_def] >>
      CASE_TAC >> simp [compile_trunc_div_def, evaluate_def]
    )
    >~ [`Src (UnsafeIndexArith _)`] >- (
      qmatch_goalsub_rename_tac `UnsafeIndexArith index_arith`
      \\ rpt strip_tac
      \\ simp [compile_op_def, compile_unsafe_index_def]
      \\ IF_CASES_TAC
      \\ simp [evaluate_def]
      \\ irule evaluate_compile_smallnum_const_arith_err \\ simp []
      \\ namedCases_on `index_arith`
           ["", "", "", "rnd", "rnd", "", "", "", "", "", "", "", "", "sh"]
      \\ simp [compile_smallnum_arith_def, compile_smallnum_div_def, evaluate_def]
      \\ Cases_on `rnd`
      \\ simp [compile_smallnum_div_def, compile_trunc_div_def, evaluate_def])
    >~ [`Src (UnsafeIndexTest _)`] >- (
      qmatch_goalsub_rename_tac `UnsafeIndexTest index_test`
      \\ rpt strip_tac
      \\ simp [compile_op_def, compile_unsafe_index_def]
      \\ IF_CASES_TAC
      \\ simp [evaluate_def]
      \\ namedCases_on `index_test` ["", "cmp", "fp_cmp"]
      \\ simp [compile_smallnum_test_def, evaluate_def]
      \\ Cases_on `cmp`
      \\ simp [compile_smallnum_test_def, evaluate_def])
    \\ fs [compile_op_def,compile_scan_def,evaluate_def,evaluate_APPEND,arg1_def,arg2_def]
    \\ every_case_tac \\ fs [evaluate_def]
    \\ fs [pair_case_eq,result_case_eq]
    \\ rw [] \\ fs [PULL_EXISTS,do_app_def,do_int_app_def]
  )
  (* FlatLang-specific ops *)
  \\ fs [compile_op_def,compile_smallnum_test_def,evaluate_def,
          evaluate_APPEND,arg1_def,arg2_def]
  \\ every_case_tac \\ fs [evaluate_def]
  \\ fs [pair_case_eq,result_case_eq]
  \\ rw [] \\ fs [PULL_EXISTS,do_app_def,do_int_app_def]
QED


Theorem v_rel_Boolv[simp]:
  v_rel (Boolv b) v = (v = Boolv b)
Proof
  Cases_on `b` \\ fs [Once v_rel_cases,flatSemTheory.Boolv_def]
  \\ rw [] \\ eq_tac \\ rw [] \\ EVAL_TAC
QED

Theorem v_rel_Unitv[simp]:
  v_rel Unitv v = (v = Block 0 [])
Proof
  simp [Unitv_def, v_rel_def]
QED

val op_goal =
  ``do_app s1 op vs = SOME (s2,res2) /\
    state_rel s1 (t1:('c,'ffi) closSem$state) /\
    evaluate (xs,db,t) = (Rval ws,t1) /\
    LIST_REL v_rel vs (REVERSE ws) /\
    LENGTH xs = LENGTH vs /\ op <> Src Opapp /\ op <> Src (ThunkOp ForceThunk) ==>
    ∃res2' t1.
      evaluate ([compile_op tt op xs],db,t) = (res2',t1) ∧
      state_rel s2 t1 ∧
      result_rel (LIST_REL v_rel) (exit_rel v_rel)
        (exn_result (evaluate$list_result res2)) res2'``;

Theorem op_refs:
  (op = Src Opref) \/
  (?n. op = El n) \/
  (op = Src Opassign) ==>
  ^op_goal
Proof
  Cases_on `op = Src Opref` THEN1
   (fs [flatSemTheory.do_app_def,list_case_eq,CaseEq "flatSem$v",PULL_EXISTS,
           CaseEq "ast$lit",store_assign_def,option_case_eq]
    \\ rw [] \\ fs [] \\ rveq \\ fs [LENGTH_EQ_NUM_compute] \\ rveq \\ fs []
    \\ fs [store_alloc_def] \\ rveq \\ fs [PULL_EXISTS]
    \\ simp [Once v_rel_cases]
    \\ fs [compile_op_def,evaluate_def,do_app_def,arg1_def]
    \\ imp_res_tac state_rel_LEAST \\ fs []
    \\ fs [state_rel_def,store_rel_def]
    \\ strip_tac
    \\ first_assum (qspec_then `i` mp_tac)
    \\ rewrite_tac [GSYM NOT_LESS,FLOOKUP_UPDATE,EL_LUPDATE]
    \\ Cases_on `LENGTH s1.refs = i` \\ rveq \\ fs [EL_LENGTH_APPEND]
    \\ IF_CASES_TAC \\ fs [EL_APPEND1])
  \\ Cases_on `?n. op = El n` THEN1
   (fs [flatSemTheory.do_app_def,list_case_eq,CaseEq "flatSem$v",PULL_EXISTS,
           CaseEq "ast$lit",store_assign_def,option_case_eq]
    \\ rw [] \\ fs [] \\ rveq \\ fs [LENGTH_EQ_NUM_compute] \\ rveq \\ fs []
    THEN1
     (qpat_x_assum `v_rel (Conv _ _) _` mp_tac
      \\ simp [Once v_rel_cases] \\ rw [] \\ fs [compile_op_def,arg1_def]
      \\ fs [compile_op_def,evaluate_def,do_app_def,do_int_app_def,arg1_def]
      \\ imp_res_tac LIST_REL_LENGTH \\ fs []
      \\ fs [LIST_REL_EL])
    \\ qpat_x_assum `v_rel (Loc _ _) _` mp_tac
    \\ simp [Once v_rel_cases]
    \\ Cases_on `v2` \\ fs []
    \\ fs [SWAP_REVERSE_SYM] \\ rw [] \\ fs [PULL_EXISTS]
    \\ fs [compile_op_def,evaluate_def,do_app_def,do_int_app_def,arg1_def]
    \\ fs [pair_case_eq,result_case_eq] \\ rveq \\ fs []
    \\ fs [state_rel_def,store_rel_def,store_lookup_def]
    \\ rename [`i < LENGTH s1.refs`]
    \\ first_assum (qspec_then `i` mp_tac)
    \\ rewrite_tac [GSYM NOT_LESS]
    \\ Cases_on `EL i s1.refs` \\ fs [store_v_same_type_def]
    \\ rpt strip_tac \\ fs []
    \\ fs [GSYM NOT_LESS,FLOOKUP_UPDATE,EL_LUPDATE])
  \\ Cases_on `op = Src Opassign` THEN1
   (fs [flatSemTheory.do_app_def,list_case_eq,CaseEq "flatSem$v",PULL_EXISTS,
           CaseEq "ast$lit",store_assign_def,option_case_eq]
    \\ rw [] \\ fs [] \\ rveq \\ fs [LENGTH_EQ_NUM_compute] \\ rveq \\ fs []
    \\ qpat_x_assum `v_rel (Loc _ _) _` mp_tac
    \\ simp [Once v_rel_cases]
    \\ fs [SWAP_REVERSE_SYM] \\ rw [] \\ fs [PULL_EXISTS]
    \\ fs [compile_op_def,evaluate_def,do_app_def]
    \\ fs [pair_case_eq,result_case_eq] \\ rveq \\ fs []
    \\ imp_res_tac evaluate_SING \\ rveq \\ fs [] \\ rveq \\ fs []
    \\ fs [arg2_def,evaluate_def,do_app_def,do_int_app_def]
    \\ fs [state_rel_def,store_rel_def]
    \\ rename [`i < LENGTH s1.refs`]
    \\ first_assum (qspec_then `i` mp_tac)
    \\ rewrite_tac [GSYM NOT_LESS]
    \\ Cases_on `EL i s1.refs` \\ fs [store_v_same_type_def]
    \\ rpt strip_tac \\ fs []
    \\ simp [Unit_def, EVAL ``tuple_tag``]
    \\ strip_tac
    \\ fs [GSYM NOT_LESS,FLOOKUP_UPDATE,EL_LUPDATE]
    \\ rename [`if i = j then _ else _`]
    \\ Cases_on `i = j` \\ fs [] \\ fs [LUPDATE_def])
  \\ fs []
QED

Theorem op_byte_arrays:
  op = Src Aw8length \/
  op = Src Aw8alloc \/
  op = Src Aw8sub_unsafe \/
  op = Src Aw8sub \/
  op = Src Aw8update_unsafe \/
  op = Src Aw8update ==>
  ^op_goal
Proof
  rpt strip_tac \\ rveq \\ fs []
  \\ fs [flatSemTheory.do_app_def,list_case_eq,CaseEq "flatSem$v",PULL_EXISTS,
         CaseEq "ast$lit",store_assign_def,option_case_eq,CaseEq "store_v"]
  \\ rw [] \\ fs [] \\ rveq \\ fs [LENGTH_EQ_NUM_compute] \\ rveq \\ fs []
  \\ fs [] \\ rveq \\ fs [PULL_EXISTS,SWAP_REVERSE_SYM,v_rel_def] \\ rveq \\ fs []
  \\ imp_res_tac lookup_byte_array
  \\ fs [compile_op_def,subscript_exn_v_def,v_rel_def]
  THEN1 fs [evaluate_def,do_app_def]
  THEN1
   (fs [evaluate_def,do_app_def,do_int_app_def,integerTheory.int_le]
    \\ rw [] \\ fs [] \\ rveq \\ fs [v_rel_def]
    \\ fs [store_alloc_def] \\ rveq \\ fs []
    \\ imp_res_tac state_rel_LEAST \\ fs []
    \\ fs [state_rel_def,store_rel_def,FLOOKUP_UPDATE,v_rel_def]
    \\ strip_tac
    \\ last_x_assum (qspec_then `i` mp_tac)
    \\ rename [`¬(k < 0)`]
    \\ `ABS k = k` by intLib.COOPER_TAC \\ simp []
    \\ Cases_on `i = LENGTH s1.refs` \\ fs [EL_APPEND2]
    \\ IF_CASES_TAC \\ fs [EL_APPEND1])
  THEN1
   (fs [evaluate_def,do_app_def,integerTheory.int_le]
    \\ rename [`¬(k < 0)`]
    \\ `Num (ABS k) < LENGTH ws' <=> k < &LENGTH ws'` by intLib.COOPER_TAC
    \\ fs [GREATER_EQ,GSYM NOT_LESS]
    \\ `ABS k = k` by intLib.COOPER_TAC \\ simp [])
  THEN1
   (fs [evaluate_def,do_app_def,integerTheory.int_le]
    \\ Cases_on `i < 0` \\ fs [] \\ rveq \\ fs [v_rel_def]
    \\ rename [`¬(k < 0)`]
    \\ `Num (ABS k) < LENGTH ws' <=> k < &LENGTH ws'` by intLib.COOPER_TAC
    \\ fs [GREATER_EQ,GSYM NOT_LESS]
    \\ IF_CASES_TAC \\ fs [] \\ rveq \\ fs [v_rel_def]
    \\ `ABS k = k` by intLib.COOPER_TAC \\ simp [])
  THEN1
   (fs [evaluate_def,do_app_def,integerTheory.int_le]
    \\ rename [`¬(k < 0)`]
    \\ `Num (ABS k) < LENGTH ws' <=> k < &LENGTH ws'` by intLib.COOPER_TAC
    \\ fs [GREATER_EQ,GSYM NOT_LESS]
    \\ fs [option_case_eq] \\ rveq \\ fs [v_rel_def,Unit_def,EVAL ``tuple_tag``]
    \\ rename [`store_v_same_type (EL j s1.refs)`]
    \\ Cases_on `EL j s1.refs` \\ fs [store_v_same_type_def]
    \\ fs [state_rel_def,store_rel_def]
    \\ strip_tac
    \\ last_x_assum (qspec_then `i` mp_tac)
    \\ fs [FLOOKUP_UPDATE] \\ IF_CASES_TAC \\ fs [EL_LUPDATE]
    \\ Cases_on `i = j` \\ fs []
    \\ rveq \\ fs [] \\ rpt strip_tac \\ rveq \\ fs []
    \\ `ABS k = k` by intLib.COOPER_TAC \\ simp [])
  THEN1
   (fs [evaluate_def,do_app_def,integerTheory.int_le]
    \\ rename [`¬(k < 0)`]
    \\ Cases_on `k < 0` \\ fs [] \\ rveq \\ fs [v_rel_def]
    \\ `Num (ABS k) < LENGTH ws' <=> k < &LENGTH ws'` by intLib.COOPER_TAC
    \\ fs [GREATER_EQ,GSYM NOT_LESS]
    \\ IF_CASES_TAC \\ fs [] \\ rveq \\ fs [v_rel_def]
    \\ fs [option_case_eq] \\ rveq \\ fs [v_rel_def,Unit_def,EVAL ``tuple_tag``]
    \\ rename [`store_v_same_type (EL j s1.refs)`]
    \\ Cases_on `EL j s1.refs` \\ fs [store_v_same_type_def]
    \\ fs [state_rel_def,store_rel_def]
    \\ strip_tac
    \\ last_x_assum (qspec_then `i` mp_tac)
    \\ fs [FLOOKUP_UPDATE] \\ IF_CASES_TAC \\ fs [EL_LUPDATE]
    \\ Cases_on `i = j` \\ fs []
    \\ rveq \\ fs [] \\ rpt strip_tac \\ rveq \\ fs []
    \\ `ABS k = k` by intLib.COOPER_TAC \\ simp [])
QED

Theorem op_byte_bits:
  op = Src Aw8subBit_unsafe \/
  op = Src Aw8updateBit_unsafe ==>
  ^op_goal
Proof
  rpt strip_tac \\ rveq \\ fs []
  \\ fs [flatSemTheory.do_app_def,list_case_eq,CaseEq "flatSem$v",PULL_EXISTS,
         CaseEq "ast$lit",store_assign_def,option_case_eq,CaseEq "store_v"]
  \\ rw [] \\ fs [] \\ rveq \\ fs [LENGTH_EQ_NUM_compute] \\ rveq \\ fs []
  \\ fs [] \\ rveq \\ fs [PULL_EXISTS,SWAP_REVERSE_SYM,v_rel_def] \\ rveq \\ fs []
  \\ imp_res_tac lookup_byte_array
  \\ fs [compile_op_def,v_rel_def]
  \\ fs [evaluate_def,do_app_def]
  \\ fs [v_rel_def,Unit_def,EVAL ``tuple_tag``]
  \\ rename [`store_v_same_type (EL j s1.refs)`]
  \\ Cases_on `EL j s1.refs` \\ fs [store_v_same_type_def]
  \\ fs [state_rel_def,store_rel_def]
  \\ strip_tac
  \\ last_x_assum (qspec_then `i` mp_tac)
  \\ fs [FLOOKUP_UPDATE] \\ IF_CASES_TAC \\ fs [EL_LUPDATE]
  \\ Cases_on `i = j` \\ fs []
  \\ rveq \\ fs [] \\ rpt strip_tac \\ rveq
  \\ fs [closSemTheory.Boolv_def, flatSemTheory.Boolv_def,
         backend_commonTheory.true_tag_def,
         backend_commonTheory.false_tag_def]
QED

Theorem op_byte_bits_safe:
  op = Src Aw8subBit \/ op = Src Aw8updateBit ==>
  ^op_goal
Proof
  rpt strip_tac \\ rveq \\ fs []
  \\ fs [flatSemTheory.do_app_def,list_case_eq,CaseEq "flatSem$v",PULL_EXISTS,
         CaseEq "ast$lit",store_assign_def,option_case_eq,CaseEq "store_v"]
  \\ rw [] \\ fs [] \\ rveq \\ fs [LENGTH_EQ_NUM_compute] \\ rveq \\ fs []
  \\ fs [] \\ rveq \\ fs [PULL_EXISTS,SWAP_REVERSE_SYM,v_rel_def] \\ rveq \\ fs []
  \\ imp_res_tac lookup_byte_array
  \\ fs [compile_op_def,subscript_exn_v_def,v_rel_def]
  \\ fs [evaluate_def,do_app_def]
  \\ gvs [closSemTheory.Boolv_def, flatSemTheory.Boolv_def,
          backend_commonTheory.true_tag_def,
          backend_commonTheory.false_tag_def]
  \\ IF_CASES_TAC \\ gvs [v_rel_def]
  \\ fs [option_case_eq] \\ rveq \\ fs [v_rel_def,Unit_def,EVAL ``tuple_tag``]
  \\ rename [`store_v_same_type (EL j s1.refs)`]
  \\ Cases_on `EL j s1.refs` \\ fs [store_v_same_type_def]
  \\ fs [state_rel_def,store_rel_def]
  \\ strip_tac
  \\ last_x_assum (qspec_then `i` mp_tac)
  \\ fs [FLOOKUP_UPDATE] \\ IF_CASES_TAC \\ fs [EL_LUPDATE]
  \\ Cases_on `i = j` \\ fs []
  \\ rveq \\ fs [] \\ rpt strip_tac \\ rveq \\ fs []
QED

Theorem evaluate_CopyWord_checked_new:
  do_app (if source_array then MemOp Length else BlockOp LengthBlock)
    [source] s = Rval (Number source_length,s) ==>
  evaluate ([CopyWord_checked trace source_array T],
    Number len::Number off::source::env,s) =
  if off < 0 \/ len < 0 \/ source_length < off + len then
    (Rerr (Rraise (Exn (Block (backend_common$runtime_exn_tag subscript_tag) []))),s)
  else
    evaluate ([Op trace (MemOp (CopyWord T))
      [Var trace 0; Var trace 1; Var trace 2]],
      Number len::Number off::source::env,s)
Proof
  Cases_on `source_array`
  \\ rw [do_app_def,AllCaseEqs()]
  \\ simp [CopyWord_checked_def,evaluate_def,do_app_def,do_int_app_def]
  \\ rpt (IF_CASES_TAC \\ gvs [])
  \\ fs [integerTheory.INT_ADD_COMM,integerTheory.INT_NOT_LT,
         integerTheory.INT_NOT_LE]
QED

Theorem evaluate_CopyWord_checked_write:
  do_app (if source_array then MemOp Length else BlockOp LengthBlock)
    [source] s = Rval (Number source_length,s) /\
  FLOOKUP s.refs destination = SOME (ValueArray destination_values) ==>
  evaluate ([CopyWord_checked trace source_array F],
    Number dstoff::RefPtr destination_flag destination::
      Number len::Number off::source::env,s) =
  if off < 0 \/ len < 0 \/ source_length < off + len \/
     dstoff < 0 \/ &(LENGTH destination_values) < dstoff + len then
    (Rerr (Rraise (Exn (Block (backend_common$runtime_exn_tag subscript_tag) []))),s)
  else
    evaluate ([Op trace (MemOp (CopyWord F))
      [Var trace 0; Var trace 1; Var trace 2; Var trace 3; Var trace 4]],
      Number dstoff::RefPtr destination_flag destination::
        Number len::Number off::source::env,s)
Proof
  Cases_on `source_array`
  \\ rw [do_app_def,AllCaseEqs()]
  \\ simp [CopyWord_checked_def,evaluate_def,do_app_def,do_int_app_def]
  \\ rpt (IF_CASES_TAC \\ gvs [])
  \\ fs [integerTheory.INT_ADD_COMM,integerTheory.INT_NOT_LT,
         integerTheory.INT_NOT_LE]
QED

Theorem state_rel_value_array_update[local]:
  state_rel s t /\ pointer < LENGTH s.refs /\
  LIST_REL v_rel values target_values ==>
  state_rel
    (s with refs := LUPDATE (Varray values) pointer s.refs)
    (t with refs := t.refs |+ (pointer,ValueArray target_values))
Proof
  rw [state_rel_def,store_rel_def,FLOOKUP_UPDATE,EL_LUPDATE]
  \\ qmatch_goalsub_rename_tac `LENGTH s.refs <= heap_index`
  \\ qpat_x_assum `!i. _` (qspec_then `heap_index` mp_tac)
  \\ Cases_on `heap_index = pointer`
  \\ gvs []
QED

Theorem op_word_copy:
  op = Src CopyVecVec \/ op = Src CopyVecArr \/
  op = Src CopyArrVec \/ op = Src CopyArrArr ==>
  ^op_goal
Proof
  rpt strip_tac
  \\ gvs []
  >~ [`compile_op _ (Src CopyVecVec) _`] >- (
    gvs [flatSemTheory.do_app_def,AllCaseEqs(),v_rel_def,SWAP_REVERSE_SYM]
    \\ rename1 `LIST_REL v_rel copy_source copy_target`
    \\ qmatch_asmsub_rename_tac `copy_array (copy_source,copy_offset) copy_length NONE`
    \\ `OPTREL (LIST_REL v_rel)
         (copy_array (copy_source,copy_offset) copy_length NONE)
         (copy_array (copy_target,copy_offset) copy_length NONE)` by (
      irule LIST_REL_copy_array
      \\ simp [OPTREL_def])
    \\ gvs [OPTREL_def]
    \\ simp [compile_op_def,evaluate_def]
    >~ [`Rraise _`] >- (
      `copy_offset < 0 \/ copy_length < 0 \/
       &(LENGTH copy_target) < copy_offset + copy_length` by (
        qpat_x_assum `copy_array (copy_target,_) _ NONE = NONE` mp_tac
        \\ simp [copy_array_def,LET_THM]
        \\ intLib.COOPER_TAC)
      \\ simp [Q.INST [`source_array` |-> `F`,
                    `source` |-> `Block 0 (copy_target:closSem$v list)`,
                    `source_length` |-> `&(LENGTH (copy_target:closSem$v list))`]
              evaluate_CopyWord_checked_new |> SIMP_RULE (srw_ss()) [do_app_def],
            subscript_exn_v_def,v_rel_def])
    >- (
      `~(copy_offset < 0 \/ copy_length < 0 \/
         &(LENGTH copy_target) < copy_offset + copy_length)` by (
        qpat_x_assum `copy_array (copy_target,_) _ NONE = SOME _` mp_tac
        \\ simp [copy_array_def,LET_THM]
        \\ strip_tac
        \\ intLib.COOPER_TAC)
      \\ simp [Q.INST [`source_array` |-> `F`,
                         `source` |-> `Block 0 (copy_target:closSem$v list)`,
                         `source_length` |-> `&(LENGTH (copy_target:closSem$v list))`]
                   evaluate_CopyWord_checked_new |>
                   SIMP_RULE (srw_ss()) [do_app_def],evaluate_def,do_app_def]))
  >~ [`compile_op _ (Src CopyVecArr) _`] >- (
    gvs [flatSemTheory.do_app_def,AllCaseEqs(),v_rel_def,SWAP_REVERSE_SYM]
    \\ imp_res_tac lookup_array
    \\ gvs []
    \\ qmatch_asmsub_rename_tac
         `copy_array (copy_source,copy_offset) copy_length
            (SOME (copy_destination,copy_destination_offset))`
    \\ rename1 `LIST_REL v_rel copy_source copy_target`
    \\ rename1 `LIST_REL v_rel copy_destination copy_target_destination`
    \\ qmatch_asmsub_rename_tac
         `store_lookup copy_destination_pointer s1.refs = SOME (Varray copy_destination)`
    \\ qmatch_asmsub_rename_tac `RefPtr copy_destination_flag copy_destination_pointer`
    \\ `OPTREL (LIST_REL v_rel)
         (copy_array (copy_source,copy_offset) copy_length
            (SOME (copy_destination,copy_destination_offset)))
         (copy_array (copy_target,copy_offset) copy_length
            (SOME (copy_target_destination,copy_destination_offset)))` by (
      irule LIST_REL_copy_array
      \\ simp [OPTREL_def])
    \\ gvs [OPTREL_def]
    \\ simp [compile_op_def,evaluate_def]
    >~ [`Rraise _`] >- (
      `do_app (BlockOp LengthBlock) [Block 0 copy_target] t1 =
       Rval (Number (&(LENGTH copy_target)),t1)` by simp [do_app_def]
      \\ drule_all (Q.INST [`source_array` |-> `F`]
           evaluate_CopyWord_checked_write |> SIMP_RULE (srw_ss()) [])
      \\ disch_then assume_tac
      \\ `copy_offset < 0 \/ copy_length < 0 \/
           &(LENGTH copy_target) < copy_offset + copy_length \/
           copy_destination_offset < 0 \/
           &(LENGTH copy_target_destination) < copy_destination_offset + copy_length` by (
        qpat_x_assum `copy_array (copy_target,_) _ (SOME _) = NONE` mp_tac
        \\ simp [copy_array_def,LET_THM,AllCaseEqs()]
        \\ intLib.COOPER_TAC)
      \\ simp [subscript_exn_v_def,v_rel_def])
    >- (
      `do_app (BlockOp LengthBlock) [Block 0 copy_target] t1 =
       Rval (Number (&(LENGTH copy_target)),t1)` by simp [do_app_def]
      \\ drule_all (Q.INST [`source_array` |-> `F`]
           evaluate_CopyWord_checked_write |> SIMP_RULE (srw_ss()) [])
      \\ disch_then assume_tac
      \\ `~(copy_offset < 0 \/ copy_length < 0 \/
             &(LENGTH copy_target) < copy_offset + copy_length \/
             copy_destination_offset < 0 \/
             &(LENGTH copy_target_destination) < copy_destination_offset + copy_length)` by (
        qpat_x_assum `copy_array (copy_target,_) _ (SOME _) = SOME _` mp_tac
        \\ simp [copy_array_def,LET_THM,AllCaseEqs()]
        \\ strip_tac
        \\ intLib.COOPER_TAC)
      \\ simp [evaluate_def,do_app_def,Unit_def,EVAL ``tuple_tag``]
      \\ gvs [store_assign_def]
      \\ irule state_rel_value_array_update
      \\ simp []))
  >~ [`compile_op _ (Src CopyArrVec) _`] >- (
    gvs [flatSemTheory.do_app_def,AllCaseEqs(),v_rel_def,SWAP_REVERSE_SYM]
    \\ imp_res_tac lookup_array
    \\ gvs []
    \\ qmatch_asmsub_rename_tac `store_lookup copy_pointer s1.refs = SOME (Varray _)`
    \\ qmatch_asmsub_rename_tac `RefPtr copy_flag copy_pointer`
    \\ rename1 `LIST_REL v_rel copy_source copy_target`
    \\ qmatch_asmsub_rename_tac `copy_array (copy_source,copy_offset) copy_length NONE`
    \\ `OPTREL (LIST_REL v_rel)
         (copy_array (copy_source,copy_offset) copy_length NONE)
         (copy_array (copy_target,copy_offset) copy_length NONE)` by (
      irule LIST_REL_copy_array
      \\ simp [OPTREL_def])
    \\ gvs [OPTREL_def]
    \\ simp [compile_op_def,evaluate_def]
    >~ [`Rraise _`] >- (
      `do_app (MemOp Length) [RefPtr copy_flag copy_pointer] t1 =
       Rval (Number (&(LENGTH copy_target)),t1)` by simp [do_app_def]
      \\ qpat_x_assum `do_app (MemOp Length) _ _ = _`
        (mp_then Any assume_tac
          (Q.INST [`source_array` |-> `T`] evaluate_CopyWord_checked_new |>
           SIMP_RULE (srw_ss()) []))
      \\ `copy_offset < 0 \/ copy_length < 0 \/
       &(LENGTH copy_target) < copy_offset + copy_length` by (
        qpat_x_assum `copy_array (copy_target,_) _ NONE = NONE` mp_tac
        \\ simp [copy_array_def,LET_THM]
        \\ intLib.COOPER_TAC)
      \\ simp [subscript_exn_v_def,v_rel_def])
    >- (
      `do_app (MemOp Length) [RefPtr copy_flag copy_pointer] t1 =
       Rval (Number (&(LENGTH copy_target)),t1)` by simp [do_app_def]
      \\ qpat_x_assum `do_app (MemOp Length) _ _ = _`
        (mp_then Any assume_tac
          (Q.INST [`source_array` |-> `T`] evaluate_CopyWord_checked_new |>
           SIMP_RULE (srw_ss()) []))
      \\ `~(copy_offset < 0 \/ copy_length < 0 \/
         &(LENGTH copy_target) < copy_offset + copy_length)` by (
        qpat_x_assum `copy_array (copy_target,_) _ NONE = SOME _` mp_tac
        \\ simp [copy_array_def,LET_THM]
        \\ strip_tac
        \\ intLib.COOPER_TAC)
      \\ simp [evaluate_def,do_app_def]))
  >~ [`compile_op _ (Src CopyArrArr) _`] >- (
    gvs [flatSemTheory.do_app_def,AllCaseEqs(),v_rel_def,SWAP_REVERSE_SYM]
    \\ imp_res_tac lookup_array
    \\ gvs []
    \\ qmatch_asmsub_rename_tac
         `copy_array (copy_source,copy_offset) copy_length
            (SOME (copy_destination,copy_destination_offset))`
    \\ rename1 `LIST_REL v_rel copy_source copy_target`
    \\ rename1 `LIST_REL v_rel copy_destination copy_target_destination`
    \\ qmatch_asmsub_rename_tac
         `store_lookup copy_destination_pointer s1.refs = SOME (Varray copy_destination)`
    \\ qmatch_asmsub_rename_tac `RefPtr copy_destination_flag copy_destination_pointer`
    \\ qmatch_asmsub_rename_tac
         `store_lookup copy_pointer s1.refs = SOME (Varray copy_source)`
    \\ qmatch_asmsub_rename_tac `RefPtr copy_flag copy_pointer`
    \\ `OPTREL (LIST_REL v_rel)
         (copy_array (copy_source,copy_offset) copy_length
            (SOME (copy_destination,copy_destination_offset)))
         (copy_array (copy_target,copy_offset) copy_length
            (SOME (copy_target_destination,copy_destination_offset)))` by (
      irule LIST_REL_copy_array
      \\ simp [OPTREL_def])
    \\ gvs [OPTREL_def]
    \\ simp [compile_op_def,evaluate_def]
    >~ [`Rraise _`] >- (
      `do_app (MemOp Length) [RefPtr copy_flag copy_pointer] t1 =
       Rval (Number (&(LENGTH copy_target)),t1)` by simp [do_app_def]
      \\ qpat_assum
           `FLOOKUP t1.refs copy_destination_pointer = SOME (ValueArray copy_target_destination)`
        (mp_then Any (drule_then assume_tac)
          (Q.INST [`source_array` |-> `T`] evaluate_CopyWord_checked_write |>
           SIMP_RULE (srw_ss()) []))
      \\ `copy_offset < 0 \/ copy_length < 0 \/
           &(LENGTH copy_target) < copy_offset + copy_length \/
           copy_destination_offset < 0 \/
           &(LENGTH copy_target_destination) < copy_destination_offset + copy_length` by (
        qpat_x_assum `copy_array (copy_target,_) _ (SOME _) = NONE` mp_tac
        \\ simp [copy_array_def,LET_THM,AllCaseEqs()]
        \\ intLib.COOPER_TAC)
      \\ simp [subscript_exn_v_def,v_rel_def])
    >- (
      `do_app (MemOp Length) [RefPtr copy_flag copy_pointer] t1 =
       Rval (Number (&(LENGTH copy_target)),t1)` by simp [do_app_def]
      \\ qpat_assum
           `FLOOKUP t1.refs copy_destination_pointer = SOME (ValueArray copy_target_destination)`
        (mp_then Any (drule_then assume_tac)
          (Q.INST [`source_array` |-> `T`] evaluate_CopyWord_checked_write |>
           SIMP_RULE (srw_ss()) []))
      \\ `~(copy_offset < 0 \/ copy_length < 0 \/
             &(LENGTH copy_target) < copy_offset + copy_length \/
             copy_destination_offset < 0 \/
             &(LENGTH copy_target_destination) < copy_destination_offset + copy_length)` by (
        qpat_x_assum `copy_array (copy_target,_) _ (SOME _) = SOME _` mp_tac
        \\ simp [copy_array_def,LET_THM,AllCaseEqs()]
        \\ strip_tac
        \\ intLib.COOPER_TAC)
      \\ simp [evaluate_def,do_app_def,Unit_def,EVAL ``tuple_tag``]
      \\ gvs [store_assign_def]
      \\ irule state_rel_value_array_update
      \\ simp []))
QED

Theorem bounded_smallnum_add_offsets[local]:
  0 ≤ a ∧ a ≤ &l ∧ 0 ≤ b ∧ b ≤ &l ⇒
  backendProps$bounded_smallnum_app (SOME (32 * l)) SmallAdd a b =
  SOME (INL (a + b))
Proof
  rw [backendPropsTheory.bounded_smallnum_app_def,
      backendPropsTheory.smallnum_app_def,
      semanticPrimitivesTheory.index_in_bounds_def]
  \\ intLib.COOPER_TAC
QED

Theorem if_offsets_in_bounds[local]:
  (if 0 ≤ len ∧ len ≤ l then
     if 0 ≤ off ∧ off ≤ l then if off + len ≤ l then x else y else y
   else y) =
  (if len < 0 then y else if off < 0 then y else
   if 0 ≤ off + len ∧ off + len ≤ l then x else (y:'a))
Proof
  rw [] \\ `F` suffices_by simp [] \\ intLib.COOPER_TAC
QED

Theorem op_byte_copy:
  op = Src CopyStrAw8 \/
  op = Src CopyAw8Str \/
  op = Src CopyAw8Aw8 \/
  op = Src CopyStrStr \/
  op = Src XorAw8Str_unsafe ==>
  ^op_goal
Proof
  rpt strip_tac \\ rveq \\ fs []
  \\ fs [flatSemTheory.do_app_def,list_case_eq,CaseEq "flatSem$v",PULL_EXISTS,
         CaseEq "ast$lit",store_assign_def,option_case_eq,CaseEq "store_v"]
  \\ rw [] \\ fs [] \\ rveq \\ fs [LENGTH_EQ_NUM_compute] \\ rveq \\ fs []
  \\ fs [] \\ rveq \\ fs [PULL_EXISTS,SWAP_REVERSE_SYM,v_rel_def] \\ rveq \\ fs []
  \\ imp_res_tac lookup_byte_array
  \\ fs [compile_op_def,subscript_exn_v_def,v_rel_def,CopyByteAw8_def,CopyByteStr_def]
  \\ simp [evaluate_def,do_app_def,do_int_app_def,
           closSemTheory.smallnum_witness_length_def,
           bounded_smallnum_add_offsets]
  \\ simp [if_offsets_in_bounds]
  THEN1
   (fs [copy_array_def,AllCaseEqs()]
    \\ first_x_assum $ irule_at $ Pos last
    \\ fs [ws_to_chars_def]
    \\ intLib.COOPER_TAC)
  THEN1
   (fs [copy_array_def] \\ fs [ws_to_chars_def]
    \\ reverse IF_CASES_TAC THEN1 (fs [] \\ intLib.COOPER_TAC)
    \\ reverse IF_CASES_TAC THEN1 (fs [] \\ intLib.COOPER_TAC)
    \\ fs [Unit_def,EVAL ``tuple_tag``] \\ rveq \\ fs []
    \\ fs [state_rel_def,store_rel_def,v_rel_def]
    \\ strip_tac \\ last_x_assum (qspec_then `i` mp_tac)
    \\ fs [FLOOKUP_UPDATE,EL_LUPDATE]
    \\ IF_CASES_TAC \\ fs []
    \\ Cases_on `i=dst` \\ fs []
    \\ fs [chars_to_ws_def,MAP_TAKE,MAP_DROP,MAP_MAP_o,o_DEF,ORD_CHR,
           integer_wordTheory.i2w_pos])
  THEN1
   (fs [copy_array_def]
    \\ rpt (IF_CASES_TAC \\ fs [ws_to_chars_def])
    \\ intLib.COOPER_TAC)
  THEN1
   (fs [copy_array_def] \\ fs [ws_to_chars_def]
    \\ reverse IF_CASES_TAC THEN1 (fs [] \\ intLib.COOPER_TAC)
    \\ fs [MAP_MAP_o,o_DEF])
  THEN1
   (fs [copy_array_def] \\ fs [ws_to_chars_def]
    \\ gvs [AllCaseEqs()]
    \\ first_x_assum $ irule_at $ Pos last
    \\ fs [ws_to_chars_def]
    \\ intLib.COOPER_TAC)
  THEN1
   (fs [copy_array_def] \\ fs [ws_to_chars_def]
    \\ reverse IF_CASES_TAC THEN1 (fs [] \\ intLib.COOPER_TAC)
    \\ reverse IF_CASES_TAC THEN1 (fs [] \\ intLib.COOPER_TAC)
    \\ fs [Unit_def,EVAL ``tuple_tag``] \\ rveq \\ fs []
    \\ fs [state_rel_def,store_rel_def]
    \\ strip_tac \\ last_x_assum (qspec_then `i` mp_tac)
    \\ fs [FLOOKUP_UPDATE,EL_LUPDATE]
    \\ IF_CASES_TAC \\ fs []
    \\ Cases_on `i=dst'` \\ fs [])
  THEN1
   (fs [copy_array_def] \\ fs [ws_to_chars_def]
    \\ rpt (IF_CASES_TAC \\ fs [] \\ rpt strip_tac \\ fs [])
    \\ intLib.COOPER_TAC)
  THEN1
   (fs [copy_array_def] \\ fs [ws_to_chars_def]
    \\ reverse IF_CASES_TAC THEN1 (fs [] \\ intLib.COOPER_TAC)
    \\ fs [] \\ rveq \\ fs [MAP_TAKE,MAP_DROP])
  THEN1
   (fs [copy_array_def] \\ fs [ws_to_chars_def]
    \\ fs [Unit_def,EVAL ``tuple_tag``] \\ rveq \\ fs []
    \\ fs [state_rel_def,store_rel_def,v_rel_def]
    \\ strip_tac \\ last_x_assum (qspec_then `i` mp_tac)
    \\ fs [FLOOKUP_UPDATE,EL_LUPDATE]
    \\ IF_CASES_TAC \\ fs []
    \\ IF_CASES_TAC \\ fs [])
QED

Theorem do_cmp_v_rel[local]:
  (!v1 v2 x1 x2 n.
    v_rel v1 x1 /\ v_rel v2 x2 /\ do_cmp v1 v2 = Cmp_val n ==>
    do_cmp x1 x2 = Cmp_val n) /\
  (!v1 v2 x1 x2 n.
    LIST_REL v_rel v1 x1 /\ LIST_REL v_rel v2 x2 /\
    do_cmp_list v1 v2 = Cmp_val n ==>
    do_cmp_list x1 x2 = Cmp_val n)
Proof
  ho_match_mp_tac flatSemTheory.do_cmp_ind >> rw [] >>
  fs [v_rel_def, flatSemTheory.do_cmp_def, bool_case_eq] >> rveq >> fs [] >>
  imp_res_tac LIST_REL_LENGTH
  >~ [`compare_lit l1 l2 = Cmp_val n`] >- (
    qmatch_asmsub_rename_tac `compare_lit left_literal right_literal` >>
    Cases_on `left_literal` >> Cases_on `right_literal` >>
    gvs [compare_lit_def, v_rel_def, closSemTheory.do_cmp_def,
         backend_commonTheory.bytes_to_mlstring_explode])
  >~ [`do_cmp_list (_::_) (_::_) = Cmp_val _`] >- (
    Cases_on `flatSem$do_cmp v1 v2` >> fs [] >>
    rpt (FULL_CASE_TAC >> gvs []) >>
    res_tac >> simp [CONJUNCT2 closSemTheory.do_cmp_def])
  >> fs [ctor_same_type_def, closSemTheory.do_cmp_def, encode_ctor_tag_eq,
         is_exn_tag_encode, EVAL ``backend_common$is_exn_tag 0``] >>
  imp_res_tac LIST_REL_NULL >> gvs [NULL_LENGTH] >>
  qmatch_goalsub_rename_tac `encode_ctor_tag _ type_id` >>
  Cases_on `type_id` >>
  gvs [encode_ctor_tag_def, compare_int_def, backend_commonTheory.runtime_ctor_tag_lt]
QED

Theorem op_eq_gc:
  op = Src PtrEq \/
  op = Src ConfigGC \/
  op = Src Equality \/
  op = Src PolyCompare ==>
  ^op_goal
Proof
  rpt strip_tac \\ rveq \\ fs []
  >- (
    gvs [flatSemTheory.do_app_def, AllCaseEqs(), SWAP_REVERSE_SYM]
    \\ fs [compile_op_def, evaluate_def, do_app_def]
    \\ imp_res_tac do_cmp_v_rel \\ fs []
    \\ fs [state_rel_def])
  \\ fs [flatSemTheory.do_app_def,list_case_eq,CaseEq "flatSem$v",PULL_EXISTS,
         CaseEq "ast$lit",store_assign_def,option_case_eq]
  \\ rw [] \\ fs [] \\ rveq \\ fs [LENGTH_EQ_NUM_compute] \\ rveq \\ fs []
  \\ fs [] \\ rveq \\ fs [PULL_EXISTS,SWAP_REVERSE_SYM] \\ rveq \\ fs []
  THEN1
   (ntac 2 (pop_assum mp_tac) \\ once_rewrite_tac [v_rel_cases] \\ fs []
    \\ rw [] \\ fs [compile_op_def,evaluate_def,do_app_def,Unit_def] \\ EVAL_TAC)
  \\ fs [CaseEq"cmp_result"] \\ rveq \\ fs []
  \\ fs [compile_op_def,evaluate_def,do_app_def]
  \\ imp_res_tac do_cmp_v_rel \\ fs [v_rel_def]
QED

Theorem v_rel_v_to_char_list:
  !x ls y.
    v_to_char_list x = SOME ls /\ v_rel x y ==>
    v_to_list y = SOME (MAP (Number ∘ $&) (MAP ORD ls))
Proof
  ho_match_mp_tac v_to_char_list_ind \\ rw []
  \\ fs [v_rel_def,v_to_list_def,v_to_char_list_def]
  \\ rveq \\ fs [option_case_eq] \\ rveq \\ fs []
QED

Theorem op_str:
  op = Src Explode \/
  op = Src Implode \/
  op = Src Strlen \/
  op = Src Strsub \/
  op = Src Strcat ==>
  ^op_goal
Proof
  rpt strip_tac \\ rveq \\ fs []
  \\ fs [flatSemTheory.do_app_def,list_case_eq,CaseEq "flatSem$v",PULL_EXISTS,
         CaseEq "ast$lit",store_assign_def,option_case_eq]
  \\ rw [] \\ fs [] \\ rveq \\ fs [LENGTH_EQ_NUM_compute] \\ rveq \\ fs []
  \\ fs [] \\ rveq \\ fs [PULL_EXISTS]
  \\ fs [compile_op_def,evaluate_def,do_app_def,get_global_def,v_rel_def]
  \\ rveq \\ fs [SWAP_REVERSE_SYM]
  \\ rveq \\ fs [SWAP_REVERSE_SYM]
  THEN1
   (match_mp_tac IMP_v_rel_to_list \\ rename [`MAP _ xs`]
    \\ qid_spec_tac `xs` \\ Induct \\ fs [v_rel_def,ORD_BOUND])
  THEN1
   (imp_res_tac v_rel_v_to_char_list \\ fs []
    \\ `!xs. MAP (Number ∘ $&) (MAP ORD ls) =
             MAP (Number ∘ $&) xs <=> xs = (MAP ORD ls)` by
       (qid_spec_tac `ls` \\ Induct \\ Cases_on `xs`
        \\ fs [] \\ rw [] \\ eq_tac \\ rw[])
    \\ fs []
    \\ `(!xs. xs = MAP ORD ls /\ EVERY (λn. n < 256n) xs <=>
              xs = MAP ORD ls /\ EVERY (λn. n < 256n) (MAP ORD ls))` by
          metis_tac [] \\ fs []
    \\ `!ls. EVERY (λn. n < 256) (MAP ORD ls)` by (Induct \\ fs [ORD_BOUND]) \\ fs []
    \\ fs [MAP_MAP_o,stringTheory.IMPLODE_EXPLODE_I])
  THEN1
   (fs [integerTheory.int_le] \\ rename [`~(i4 < 0)`]
    \\ Cases_on `i4 < 0` \\ fs [] \\ rveq \\ fs [subscript_exn_v_def,v_rel_def]
    \\ rename [`i4 < &strlen s₁`] \\ fs [GREATER_EQ,GSYM NOT_LESS]
    \\ `Num (ABS i4) < strlen s₁ <=> i4 < &strlen s₁` by intLib.COOPER_TAC \\ fs []
    \\ IF_CASES_TAC \\ fs [] \\ rveq \\ fs [v_rel_def]
    \\ Cases_on `i4` \\ fs []
    \\ namedCases_on ‘s₁’ ["s"] \\ Cases_on ‘s’
    \\ fs [EL_MAP,ORD_BOUND])
  \\ qsuff_tac `!x vs s₁ y.
        v_to_list x = SOME vs /\ vs_to_string vs = SOME s₁ /\ v_rel x y ==>
        ?wss. v_to_list y = SOME (MAP ByteVector wss) /\
              MAP (CHR o w2n) (FLAT wss) = explode s₁`
  \\ rename1 ‘vs_to_string _ = SOME str’
  \\ Cases_on ‘str’
  THEN1
   (rpt (disch_then drule \\ fs []) \\ strip_tac \\ fs []
    \\ `!xs ys. MAP ByteVector xs = MAP ByteVector ys <=> xs = ys` by
      (Induct \\ Cases_on `ys` \\ fs []) \\ fs [] \\ rveq
    \\ fs [MAP_MAP_o,o_DEF])
  \\ rpt (pop_assum kall_tac)
  \\ recInduct flatSemTheory.v_to_list_ind \\ rw [] \\ fs [v_rel_def]
  \\ rveq \\ fs [flatSemTheory.v_to_list_def] \\ rveq \\ fs [vs_to_string_def]
  \\ rveq \\ fs [] THEN1 (qexists_tac `[]` \\ EVAL_TAC)
  \\ fs [option_case_eq] \\ rveq
  \\ Cases_on `v1` \\ fs [flatSemTheory.v_to_list_def,vs_to_string_def]
  \\ Cases_on `l` \\ fs [flatSemTheory.v_to_list_def,vs_to_string_def,option_case_eq]
  \\ rveq \\ fs [v_rel_def,v_to_list_def,option_case_eq,PULL_EXISTS]
  \\ res_tac \\ fs [] \\ rveq \\ fs []
  \\ rename1 ‘MAP (n2w ∘ ORD) (explode s)’
  \\ qexists_tac `(MAP (n2w ∘ ORD) (explode s)) :: wss`
  \\ fs [MAP_MAP_o,o_DEF,ORD_BOUND,CHR_ORD]
QED

Theorem op_str_unsafe:
  op = Src Strsub_unsafe ==>
  ^op_goal
Proof
  rpt strip_tac \\ rveq \\ fs []
  \\ fs [flatSemTheory.do_app_def,list_case_eq,CaseEq "flatSem$v",PULL_EXISTS,
         CaseEq "ast$lit",option_case_eq]
  \\ rw [] \\ fs [] \\ rveq \\ fs [LENGTH_EQ_NUM_compute] \\ rveq \\ fs []
  \\ fs [compile_op_def,evaluate_def,do_app_def,v_rel_def]
  \\ rename1 ‘strsub str (Num i)’
  \\ ‘i < &strlen str’ by intLib.COOPER_TAC
  \\ namedCases_on ‘str’ ["s"] \\ fs [EL_MAP,ORD_BOUND]
QED

Theorem op_globals:
  (?n. op = GlobalVarLookup n) \/
  (?n. op = GlobalVarInit n) \/
  (?n. op = GlobalVarAlloc n) ==>
  ^op_goal
Proof
  rpt strip_tac \\ rveq \\ fs []
  \\ fs [flatSemTheory.do_app_def,list_case_eq,CaseEq "flatSem$v",PULL_EXISTS,
         CaseEq "ast$lit",store_assign_def,option_case_eq]
  \\ rw [] \\ fs [] \\ rveq \\ fs [LENGTH_EQ_NUM_compute] \\ rveq \\ fs []
  \\ fs [] \\ rveq \\ fs [PULL_EXISTS]
  \\ fs [compile_op_def,evaluate_def,do_app_def,do_int_app_def,get_global_def]
  THEN1
   (Cases_on `EL n s1.globals` \\ fs [state_rel_def]
    \\ imp_res_tac LIST_REL_LENGTH \\ fs []
    \\ Cases_on ‘t.globals’ \\ gvs []
    \\ fs [GSYM ADD1,EL]
    \\ fs [LIST_REL_EL] \\ res_tac \\ fs []
    \\ qpat_x_assum `EL _ _ = SOME x` assume_tac
    \\ CASE_TAC \\ fs []
    \\ res_tac \\ gvs [])
  THEN1
   (fs [state_rel_def]
    \\ imp_res_tac LIST_REL_LENGTH \\ fs []
    \\ Cases_on ‘t1.globals’ \\ gvs []
    \\ fs [GSYM ADD1,EL]
    \\ fs [LIST_REL_EL] \\ res_tac \\ fs []
    \\ qpat_x_assum `_ = NONE` assume_tac
    \\ rename [‘OPTREL _ _ (EL _ tt)’]
    \\ Cases_on `EL n tt` \\ fs []
    \\ simp [Once v_rel_cases,Unit_def,LUPDATE_def]
    \\ fs [EL_LUPDATE]
    \\ rw [] \\ EVAL_TAC)
  \\ simp [Once v_rel_cases,Unit_def]
  \\ fs [compile_op_def,evaluate_def,do_app_def,arg1_def]
  \\ fs [state_rel_def] \\ rw [EVAL “tuple_tag”]
  \\ Cases_on ‘t.globals’ \\ fs []
  \\ match_mp_tac EVERY2_APPEND_suff \\ fs []
  \\ qid_spec_tac `n` \\ Induct \\ fs []
QED

Theorem op_vectors:
  op = Src Vlength \/
  op = Src Vsub \/
  op = Src Vsub_unsafe \/
  op = Src VfromList ==>
  ^op_goal
Proof
  rpt strip_tac \\ rveq \\ fs []
  \\ fs [flatSemTheory.do_app_def,list_case_eq,CaseEq "flatSem$v",PULL_EXISTS,
         CaseEq "ast$lit",store_assign_def,option_case_eq]
  \\ rw [] \\ fs [] \\ rveq \\ fs [LENGTH_EQ_NUM_compute] \\ rveq \\ fs []
  \\ fs [v_rel_def] \\ rveq \\ fs [PULL_EXISTS]
  \\ fs [compile_op_def,evaluate_def,do_app_def]
  \\ imp_res_tac LIST_REL_LENGTH \\ fs [SWAP_REVERSE_SYM]
  THEN1
   (rveq \\ fs [] \\ rename [`0 <= i5`]
    \\ Cases_on `i5` \\ fs [bool_case_eq] \\ rveq \\ fs []
    \\ fs [subscript_exn_v_def,v_rel_def,GREATER_EQ]
    \\ fs [LIST_REL_EL]
    \\ first_x_assum (qspec_then `0` mp_tac) \\ fs []
    \\ rename [`wss <> []`] \\ Cases_on `wss` \\ fs [])
  THEN1
   (rveq \\ fs [] \\ rename [`0 <= i5`]
    \\ Cases_on `i5` \\ fs [bool_case_eq] \\ rveq \\ fs []
    \\ fs [subscript_exn_v_def,v_rel_def,GREATER_EQ]
    \\ fs [LIST_REL_EL]
    \\ first_x_assum (qspec_then `0` mp_tac) \\ fs []
    \\ rename [`wss <> []`] \\ Cases_on `wss` \\ fs [])
  \\ rename [`v_rel x y`]
  \\ imp_res_tac v_rel_to_list \\ fs []
QED

Theorem op_arrays:
  op = Src Aalloc \/
  op = Src AallocFixed \/
  op = Src Asub_unsafe \/
  op = Src Asub \/
  op = Src Alength \/
  op = Src Aupdate_unsafe \/
  op = Src Aupdate ==>
  ^op_goal
Proof
  rpt strip_tac \\ rveq \\ fs []
  \\ fs [flatSemTheory.do_app_def,list_case_eq,CaseEq "flatSem$v",PULL_EXISTS,
         CaseEq "ast$lit",store_assign_def,option_case_eq,store_alloc_def]
  \\ rw [] \\ fs [] \\ rveq \\ fs [LENGTH_EQ_NUM_compute] \\ rveq \\ fs []
  \\ fs [v_rel_def] \\ rveq \\ fs [PULL_EXISTS]
  \\ fs [compile_op_def,evaluate_def,do_app_def,oneline do_int_app_def,arg1_def]
  \\ imp_res_tac LIST_REL_LENGTH \\ fs [SWAP_REVERSE_SYM,list_case_eq]
  \\ rveq \\ fs [bool_case_eq] \\ rveq \\ fs []
  \\ fs [subscript_exn_v_def,v_rel_def,integerTheory.INT_NOT_LT,CaseEq"store_v"]
  \\ rveq \\ fs [PULL_EXISTS]
  \\ imp_res_tac state_rel_LEAST \\ fs []
  THEN1
   (rename [`0<=i`]
    \\ `Num (ABS i) = Num i` by intLib.COOPER_TAC \\ fs []
    \\ fs [state_rel_def,store_rel_def,EL_LUPDATE]
    \\ strip_tac
    \\ first_x_assum (qspec_then `i'` mp_tac)
    \\ IF_CASES_TAC
    \\ fs [FLOOKUP_UPDATE,EL_LUPDATE,EL_APPEND1,EL_APPEND2]
    \\ Cases_on `LENGTH s1.refs = i'` \\ fs [] \\ rveq \\ fs [] \\ rw []
    \\ qspec_tac (`Num i`,`j`) \\ Induct \\ fs [])
  THEN1
   (fs [] \\ rw []
    \\ fs [state_rel_def,store_rel_def,EL_LUPDATE]
    \\ strip_tac
    \\ first_x_assum (qspec_then `i` mp_tac)
    \\ IF_CASES_TAC
    \\ fs [FLOOKUP_UPDATE,EL_LUPDATE,EL_APPEND1,EL_APPEND2]
    \\ Cases_on `LENGTH s1.refs = i` \\ fs [] \\ rveq \\ fs [] \\ rw [])
  THEN1
   (imp_res_tac lookup_array \\ fs [GREATER_EQ,GSYM NOT_LESS,v_rel_def]
    \\ fs [bool_case_eq] \\ rveq \\ fs [integerTheory.int_le]
    \\ fs [v_rel_def]
    \\ imp_res_tac LIST_REL_LENGTH
    \\ fs [PULL_EXISTS]
    \\ rename [`i6 < _:int`]
    \\ reverse IF_CASES_TAC THEN1 `F` by intLib.COOPER_TAC \\ fs []
    \\ fs [LIST_REL_EL]
    \\ Cases_on `i6` \\ fs []
    \\ first_x_assum (qspec_then `0` mp_tac)
    \\ Cases_on `ws` \\ fs [])
  THEN1
   (imp_res_tac lookup_array \\ fs [GREATER_EQ,GSYM NOT_LESS,v_rel_def]
    \\ fs [bool_case_eq] \\ rveq \\ fs [integerTheory.int_le]
    \\ fs [v_rel_def]
    \\ imp_res_tac LIST_REL_LENGTH THEN1 intLib.COOPER_TAC
    \\ fs [PULL_EXISTS]
    \\ rename [`i6 < _:int`]
    \\ Cases_on `i6` \\ fs []
    \\ fs [LIST_REL_EL]
    \\ first_x_assum (qspec_then `0` mp_tac)
    \\ Cases_on `ws` \\ fs [])
  THEN1
   (imp_res_tac lookup_array \\ fs [GREATER_EQ,GSYM NOT_LESS,v_rel_def]
    \\ imp_res_tac LIST_REL_LENGTH \\ decide_tac)
  THEN1
   (imp_res_tac lookup_array \\ fs [GREATER_EQ,GSYM NOT_LESS,v_rel_def]
    \\ fs [bool_case_eq,CaseEq"option"]
    \\ rveq \\ fs [integerTheory.int_le,v_rel_def]
    \\ rename [`~(i7 < 0i)`]
    \\ `Num (ABS i7) = Num i7 /\
        (i7 < &LENGTH ws <=> Num i7 < LENGTH ws)` by intLib.COOPER_TAC
    \\ fs [] \\ imp_res_tac LIST_REL_LENGTH \\ fs []
    \\ fs [option_case_eq] \\ rveq \\ fs [v_rel_def,Unit_def,EVAL ``tuple_tag``]
    \\ fs [state_rel_def,store_rel_def,EL_LUPDATE]
    \\ strip_tac
    \\ first_x_assum (qspec_then `i` mp_tac)
    \\ IF_CASES_TAC
    \\ fs [FLOOKUP_UPDATE,EL_LUPDATE,EL_APPEND1,EL_APPEND2]
    \\ IF_CASES_TAC \\ fs []
    \\ CASE_TAC \\ fs [] \\ strip_tac \\ rveq \\ fs [LUPDATE_def]
    \\ match_mp_tac EVERY2_LUPDATE_same \\ fs [])
  \\ imp_res_tac lookup_array \\ fs [GREATER_EQ,GSYM NOT_LESS,v_rel_def]
  \\ fs [bool_case_eq] \\ rveq \\ fs [integerTheory.int_le,v_rel_def]
  \\ rename [`~(i7 < 0i)`]
  \\ `Num (ABS i7) = Num i7 /\
      (i7 < &LENGTH ws <=> Num i7 < LENGTH ws)` by intLib.COOPER_TAC
  \\ fs [] \\ imp_res_tac LIST_REL_LENGTH \\ fs []
  \\ fs [option_case_eq] \\ rveq \\ fs [v_rel_def,Unit_def,EVAL ``tuple_tag``]
  \\ fs [state_rel_def,store_rel_def,EL_LUPDATE]
  \\ strip_tac
  \\ first_x_assum (qspec_then `i` mp_tac)
  \\ IF_CASES_TAC
  \\ fs [FLOOKUP_UPDATE,EL_LUPDATE,EL_APPEND1,EL_APPEND2]
  \\ IF_CASES_TAC \\ fs []
  \\ CASE_TAC \\ fs [] \\ strip_tac \\ rveq \\ fs [LUPDATE_def]
  \\ match_mp_tac EVERY2_LUPDATE_same \\ fs []
QED

Theorem op_blocks:
  (?n0 n1. op = TagLenEq n0 n1) \/
  (?l. op = LenEq l) \/
  op = Src ListAppend ==>
  ^op_goal
Proof
  rpt strip_tac \\ rveq \\ fs []
  \\ fs [flatSemTheory.do_app_def,list_case_eq,CaseEq "flatSem$v",PULL_EXISTS,
         CaseEq "ast$lit",store_assign_def,option_case_eq]
  \\ rw [] \\ fs [] \\ rveq \\ fs [LENGTH_EQ_NUM_compute] \\ rveq \\ fs []
  \\ fs [v_rel_def] \\ rveq \\ fs [PULL_EXISTS]
  \\ fs [compile_op_def,evaluate_def,do_app_def,arg1_def]
  \\ imp_res_tac LIST_REL_LENGTH \\ fs [SWAP_REVERSE_SYM,list_case_eq]
  \\ rveq \\ fs []
  \\ imp_res_tac v_rel_to_list \\ fs []
  \\ rveq \\ fs []
  \\ match_mp_tac IMP_v_rel_to_list
  \\ match_mp_tac EVERY2_APPEND_suff \\ fs []
QED

Theorem MAP_n2w_ORD_eq[local]:
  ∀s s'. (MAP (n2w ∘ ORD) s = MAP (n2w ∘ ORD) s' :word8 list) ⇔ s = s'
Proof
  Induct \\ Cases_on ‘s'’ \\ gvs [ORD_BOUND,ORD_11]
QED

Theorem imp_cmp_eq_num_cmp:
  ∀cmp. int_cmp cmp (&m) (&n) ⇔ num_cmp cmp m n
Proof
  Cases \\ gvs [int_cmp_def] \\ intLib.COOPER_TAC
QED

Theorem check_type_IntT_flat_to_v[local]:
  check_type IntT (flat_to_v (v:flatSem$v)) ==> ?i. v = Litv (IntLit i)
Proof
  Cases_on `v`
  \\ simp [flat_to_v_def, semanticPrimitivesTheory.check_type_def,
           Boolv_def, semanticPrimitivesTheory.Boolv_def]
  \\ rw []
QED

Theorem check_type_Float64T_flat_to_v[local]:
  check_type Float64T (flat_to_v (v:flatSem$v)) ==> ?w. v = Litv (Float64 w)
Proof
  Cases_on `v`
  \\ simp [flat_to_v_def, semanticPrimitivesTheory.check_type_def,
           Boolv_def, semanticPrimitivesTheory.Boolv_def]
  \\ rw []
QED

Theorem check_type_WordT_W8_flat_to_v[local]:
  check_type (WordT W8) (flat_to_v (v:flatSem$v)) ==> ?w. v = Litv (Word8 w)
Proof
  Cases_on `v`
  \\ simp [flat_to_v_def, semanticPrimitivesTheory.check_type_def,
           Boolv_def, semanticPrimitivesTheory.Boolv_def]
  \\ rw []
QED

Theorem check_type_WordT_W64_flat_to_v[local]:
  check_type (WordT W64) (flat_to_v (v:flatSem$v)) ==> ?w. v = Litv (Word64 w)
Proof
  Cases_on `v`
  \\ simp [flat_to_v_def, semanticPrimitivesTheory.check_type_def,
           Boolv_def, semanticPrimitivesTheory.Boolv_def]
  \\ rw []
QED

Theorem check_type_CharT_flat_to_v[local]:
  check_type CharT (flat_to_v (v:flatSem$v)) ==> ?c. v = Litv (Char c)
Proof
  Cases_on `v`
  \\ simp [flat_to_v_def, semanticPrimitivesTheory.check_type_def,
           Boolv_def, semanticPrimitivesTheory.Boolv_def]
  \\ rw []
QED

Theorem check_type_BoolT_flat_to_v[local]:
  check_type BoolT (flat_to_v (v:flatSem$v)) ==> v = Boolv F ∨ v = Boolv T
Proof
  Cases_on `v`
  \\ simp [flat_to_v_def, semanticPrimitivesTheory.check_type_def,
           Boolv_def, semanticPrimitivesTheory.Boolv_def, Boolv_def,
           flatSemTheory.Boolv_def]
  \\ rw []
QED

Theorem op_arith:
  (∃a ty. op = Src (Arith a ty)) ==>
  ^op_goal
Proof
  rpt strip_tac >> gvs [flatSemTheory.do_app_def, AllCaseEqs()]
  >~ [`do_arith _ _ _ = SOME (INL _)`] >- (
    Cases_on `ty` using prim_type_cases >>
    gvs [semanticPrimitivesTheory.do_arith_def, AllCaseEqs(),
         LENGTH_EQ_NUM_compute, MAP_EQ_CONS, PULL_EXISTS] >>
    imp_res_tac check_type_IntT_flat_to_v >>
    gvs [flatSemTheory.flat_to_v_def, semanticPrimitivesTheory.the_Litv_IntLit_def,
         v_rel_def, SWAP_REVERSE_SYM] >>
    simp [compile_op_def, compile_arith_def, evaluate_def, do_app_def,
          do_int_app_def, do_cmp_def, compare_int_eq_zero, div_exn_v_def, v_rel_def] >>
    drule evaluate_compile_trunc_div >> simp []) >>
  Cases_on `ty` using prim_type_cases >>
  gvs [semanticPrimitivesTheory.do_arith_def, AllCaseEqs(),
       LENGTH_EQ_NUM_compute, MAP_EQ_CONS, PULL_EXISTS] >>
  imp_res_tac check_type_BoolT_flat_to_v >>
  imp_res_tac check_type_IntT_flat_to_v >>
  imp_res_tac check_type_Float64T_flat_to_v >>
  imp_res_tac check_type_WordT_W8_flat_to_v >>
  imp_res_tac check_type_WordT_W64_flat_to_v >>
  gvs [flatSemTheory.Boolv_def, semanticPrimitivesTheory.Boolv_def] >>
  gvs [flatSemTheory.flat_to_v_def, semanticPrimitivesTheory.the_Litv_IntLit_def,
       semanticPrimitivesTheory.the_Litv_Float64_def,
       semanticPrimitivesTheory.the_Litv_Word8_def,
       semanticPrimitivesTheory.the_Litv_Word64_def, v_rel_def, SWAP_REVERSE_SYM] >>
  gvs [flatSemTheory.Boolv_def, semanticPrimitivesTheory.Boolv_def,
       closSemTheory.Boolv_def, backend_commonTheory.true_tag_def,
       backend_commonTheory.false_tag_def] >>
  simp [compile_op_def, compile_arith_def, evaluate_compile_shift, evaluate_def,
        do_app_def, do_int_app_def, do_word_app_def, do_cmp_def, compare_int_eq_zero,
        flatSemTheory.v_to_flat_def, v_rel_def] >>
  simp [flatSemTheory.Boolv_def, semanticPrimitivesTheory.Boolv_def,
        closSemTheory.Boolv_def, backend_commonTheory.true_tag_def,
        backend_commonTheory.false_tag_def, v_rel_def] >>
  simp [fpSemTheory.fp_bop_comp_def, fpSemTheory.fp_uop_comp_def,
        fpSemTheory.fp_top_comp_def, fpSemTheory.fpfma_def]
  >>~- ([`compile_trunc_div _ _ _ _`],
    drule evaluate_compile_trunc_div >> simp [])
  >~ [`shift64_lookup sh _ _`] >- (
    Cases_on `sh` >> simp [shift64_lookup_def]) >>
  DEEP_INTRO_TAC some_intro >> simp [FORALL_PROD] >>
  Cases_on `sh` >> simp [shift8_lookup_def]
QED

Theorem op_from_to:
  (∃ty1 ty2. op = Src (FromTo ty1 ty2)) ==>
  ^op_goal
Proof
  rpt strip_tac \\ rveq \\ fs []
  \\ fs [flatSemTheory.do_app_def,list_case_eq,CaseEq "flatSem$v",PULL_EXISTS,
         CaseEq "ast$lit",store_assign_def,option_case_eq,CaseEq "sum"]
  \\ gvs [AllCaseEqs()]
  \\ Cases_on ‘ty1’ using prim_type_cases
  \\ Cases_on ‘ty2’ using prim_type_cases
  (* Only a few cases are handled; others make do_conversion return NONE *)
  \\ gvs [semanticPrimitivesTheory.do_conversion_def, AllCaseEqs()]
  >~ [‘FromTo (WordT W8) IntT’] >-
   (gvs [AllCaseEqs(), LENGTH_EQ_NUM_compute]
    \\ gvs [MAP_EQ_CONS, PULL_EXISTS]
    (* Derive concrete flatLang value from check_type *)
    \\ first_x_assum (strip_assume_tac o MATCH_MP check_type_WordT_W8_flat_to_v)
    \\ gvs [flatSemTheory.flat_to_v_def,
            semanticPrimitivesTheory.the_Litv_Word8_def]
    (* Derive closLang value form from v_rel *)
    \\ gvs [v_rel_def, SWAP_REVERSE_SYM]
    \\ fs [compile_op_def, arg1_def]
    \\ simp [closSemTheory.evaluate_def]
    \\ gvs [v_rel_def, flatSemTheory.v_to_flat_def])
  >~ [‘FromTo (WordT W8) CharT’] >-
   (gvs [AllCaseEqs(), LENGTH_EQ_NUM_compute]
    \\ gvs [MAP_EQ_CONS, PULL_EXISTS]
    \\ first_x_assum (strip_assume_tac o MATCH_MP check_type_WordT_W8_flat_to_v)
    \\ gvs [flatSemTheory.flat_to_v_def,
            semanticPrimitivesTheory.the_Litv_Word8_def]
    (* Derive closLang value form from v_rel *)
    \\ gvs [v_rel_def, SWAP_REVERSE_SYM]
    \\ fs [compile_op_def, arg1_def, evaluate_def]
    \\ gvs [v_rel_def, flatSemTheory.v_to_flat_def, GSYM ORD_CHR]
    \\ irule LESS_LESS_EQ_TRANS
    \\ irule_at Any w2n_lt \\ EVAL_TAC)
  >~ [‘FromTo CharT (WordT W8)’] >-
   (gvs [AllCaseEqs(), LENGTH_EQ_NUM_compute]
    \\ gvs [MAP_EQ_CONS, PULL_EXISTS]
    \\ first_x_assum (strip_assume_tac o MATCH_MP check_type_CharT_flat_to_v)
    \\ gvs [flatSemTheory.flat_to_v_def,
            semanticPrimitivesTheory.the_Litv_Word8_def]
    \\ gvs [v_rel_def, SWAP_REVERSE_SYM]
    \\ fs [compile_op_def, arg1_def, evaluate_def]
    \\ gvs [v_rel_def, flatSemTheory.v_to_flat_def, GSYM ORD_CHR, ORD_BOUND])
  >~ [‘FromTo (WordT W64) Float64T’] >-
   (gvs [AllCaseEqs(), LENGTH_EQ_NUM_compute]
    \\ gvs [MAP_EQ_CONS, PULL_EXISTS]
    (* Derive concrete flatLang value from check_type *)
    \\ drule check_type_WordT_W64_flat_to_v \\ strip_tac
    \\ gvs [flatSemTheory.flat_to_v_def,
            semanticPrimitivesTheory.the_Litv_Word64_def]
    (* Derive closLang value form from v_rel *)
    \\ gvs [v_rel_def, SWAP_REVERSE_SYM]
    \\ fs [compile_op_def, arg1_def]
    \\ simp [closSemTheory.evaluate_def]
    \\ gvs [v_rel_def, flatSemTheory.v_to_flat_def])
  >~ [‘FromTo Float64T (WordT W64)’] >-
   (gvs [AllCaseEqs(), LENGTH_EQ_NUM_compute]
    \\ gvs [MAP_EQ_CONS, PULL_EXISTS]
    (* Derive concrete flatLang value from check_type *)
    \\ drule check_type_Float64T_flat_to_v \\ strip_tac
    \\ gvs [flatSemTheory.flat_to_v_def,
            semanticPrimitivesTheory.the_Litv_Word64_def]
    (* Derive closLang value form from v_rel *)
    \\ gvs [v_rel_def, SWAP_REVERSE_SYM]
    \\ fs [compile_op_def, arg1_def]
    \\ simp [closSemTheory.evaluate_def]
    \\ gvs [v_rel_def, flatSemTheory.v_to_flat_def])
  >~ [‘FromTo (WordT W64) IntT’] >-
   (gvs [AllCaseEqs(), LENGTH_EQ_NUM_compute]
    \\ gvs [MAP_EQ_CONS, PULL_EXISTS]
    \\ drule check_type_WordT_W64_flat_to_v \\ strip_tac
    \\ gvs [flatSemTheory.flat_to_v_def,
            semanticPrimitivesTheory.the_Litv_Word64_def]
    \\ gvs [v_rel_def, SWAP_REVERSE_SYM]
    \\ fs [compile_op_def]
    \\ simp [closSemTheory.evaluate_def, closSemTheory.do_app_def,
             closSemTheory.do_word_app_def]
    \\ gvs [v_rel_def, flatSemTheory.v_to_flat_def])
  >~ [‘FromTo IntT (WordT W8)’] >-
   (gvs [AllCaseEqs(), LENGTH_EQ_NUM_compute]
    \\ gvs [MAP_EQ_CONS, PULL_EXISTS]
    \\ drule check_type_IntT_flat_to_v \\ strip_tac
    \\ gvs [flatSemTheory.flat_to_v_def,
            semanticPrimitivesTheory.the_Litv_IntLit_def]
    \\ gvs [v_rel_def, SWAP_REVERSE_SYM]
    \\ fs [compile_op_def, arg1_def]
    \\ simp [closSemTheory.evaluate_def, closSemTheory.do_app_def,
             closSemTheory.do_int_app_def]
    \\ rw [v_rel_def, flatSemTheory.v_to_flat_def, integer_wordTheory.w2n_i2w]
    \\ intLib.COOPER_TAC)
  >~ [‘FromTo IntT (WordT W64)’] >-
   (gvs [AllCaseEqs(), LENGTH_EQ_NUM_compute]
    \\ gvs [MAP_EQ_CONS, PULL_EXISTS]
    \\ drule check_type_IntT_flat_to_v \\ strip_tac
    \\ gvs [flatSemTheory.flat_to_v_def,
            semanticPrimitivesTheory.the_Litv_IntLit_def]
    \\ gvs [v_rel_def, SWAP_REVERSE_SYM]
    \\ fs [compile_op_def]
    \\ simp [closSemTheory.evaluate_def, closSemTheory.do_app_def,
             closSemTheory.do_word_app_def]
    \\ gvs [v_rel_def, flatSemTheory.v_to_flat_def])
  >~ [‘FromTo CharT IntT’] >-
   (gvs [AllCaseEqs(), LENGTH_EQ_NUM_compute]
    \\ gvs [MAP_EQ_CONS, PULL_EXISTS]
    \\ drule check_type_CharT_flat_to_v \\ strip_tac
    \\ gvs [flatSemTheory.flat_to_v_def,
            semanticPrimitivesTheory.the_Litv_Char_def]
    \\ gvs [v_rel_def, SWAP_REVERSE_SYM]
    \\ fs [compile_op_def, arg1_def]
    \\ simp [closSemTheory.evaluate_def]
    \\ gvs [v_rel_def, flatSemTheory.v_to_flat_def])
  (* IntT CharT case - handle both exception and success paths *)
  (* Exception case: i < 0 *)
  >- (drule check_type_IntT_flat_to_v \\ strip_tac
      \\ gvs [flatSemTheory.flat_to_v_def,
              semanticPrimitivesTheory.the_Litv_IntLit_def]
      \\ gvs [v_rel_def]
      \\ fs [compile_op_def]
      \\ simp [closSemTheory.evaluate_def, closSemTheory.do_app_def,
               closSemTheory.do_int_app_def]
      \\ simp [chr_exn_v_def, v_rel_def])
  (* Exception case: i > 255 *)
  >- (drule check_type_IntT_flat_to_v \\ strip_tac
      \\ gvs [flatSemTheory.flat_to_v_def,
              semanticPrimitivesTheory.the_Litv_IntLit_def]
      \\ gvs [v_rel_def]
      \\ fs [compile_op_def]
      \\ simp [closSemTheory.evaluate_def, closSemTheory.do_app_def,
               closSemTheory.do_int_app_def]
      \\ IF_CASES_TAC \\ gvs [chr_exn_v_def, v_rel_def]
      \\ ‘255 < i’ by intLib.COOPER_TAC \\ simp [])
  (* Success case: 0 <= i <= 255 *)
  \\ drule check_type_IntT_flat_to_v \\ strip_tac
  \\ gvs [flatSemTheory.flat_to_v_def,
          semanticPrimitivesTheory.the_Litv_IntLit_def]
  \\ gvs [v_rel_def]
  \\ fs [compile_op_def]
  \\ simp [closSemTheory.evaluate_def, closSemTheory.do_app_def,
           closSemTheory.do_int_app_def]
  \\ ‘~(255 < i)’ by intLib.COOPER_TAC \\ simp []
  \\ simp [flatSemTheory.v_to_flat_def, v_rel_def,
           integerTheory.INT_ABS, integerTheory.INT_OF_NUM]
  \\ ‘Num i < 256’ by (Cases_on ‘i’ \\ gvs [])
  \\ gvs [GSYM ORD_CHR, integerTheory.INT_OF_NUM]
  \\ intLib.COOPER_TAC
QED

Theorem op_test:
  (∃test ty. op = Src (Test test ty)) ==>
  ^op_goal
Proof
  rpt strip_tac \\ rveq \\ fs []
  \\ fs [flatSemTheory.do_app_def,list_case_eq,CaseEq "flatSem$v",PULL_EXISTS,
         CaseEq "ast$lit",store_assign_def,option_case_eq]
  \\ rw [] \\ fs [] \\ rveq \\ fs [LENGTH_EQ_NUM_compute] \\ rveq \\ fs []
  \\ gvs [listTheory.SWAP_REVERSE_SYM,CaseEq"eq_result"]
  \\ gvs [compile_op_def]
  \\ reverse $ gvs [oneline do_test_def,AllCaseEqs()]
  >-
   (gvs [oneline dest_Litv_def, AllCaseEqs()]
    \\ fs [Once v_rel_cases] \\ gvs []
    \\ simp [Once evaluate_def, do_app_def, str_test_def]
    \\ simp [MAP_MAP_o,o_DEF,ORD_BOUND])
  >-
   (gvs [oneline dest_Litv_def, AllCaseEqs()]
    \\ fs [Once v_rel_cases] \\ gvs []
    \\ Cases_on ‘cmp’
    \\ gvs [closSemTheory.evaluate_def,closSemTheory.do_app_def,
            fpSemTheory.fp_cmp_def,
            closSemTheory.do_word_app_def,fpSemTheory.fp_cmp_comp_def])
  >-
   (gvs [oneline dest_Litv_def, AllCaseEqs()]
    \\ fs [Once v_rel_cases] \\ gvs []
    \\ gvs [closSemTheory.evaluate_def,
            closSemTheory.do_app_def,imp_cmp_eq_num_cmp,
            w2n_lt |> INST_TYPE [alpha|->“:8”] |> SRULE [],
            closSemTheory.do_word_app_def])
  >-
   (gvs [oneline dest_Litv_def, AllCaseEqs()]
    \\ fs [Once v_rel_cases] \\ gvs []
    \\ simp [Once evaluate_def, do_app_def, str_test_def]
    \\ simp [MAP_MAP_o,o_DEF,ORD_BOUND])
  >-
   (gvs [oneline dest_Litv_def, AllCaseEqs()]
    \\ fs [Once v_rel_cases] \\ gvs []
    \\ gvs [closSemTheory.evaluate_def,char_lt_def,char_le_def,
            closSemTheory.do_app_def,imp_cmp_eq_num_cmp,ORD_BOUND,
            closSemTheory.do_word_app_def])
  >-
   (gvs [oneline dest_Litv_def, AllCaseEqs()]
    \\ fs [Once v_rel_cases] \\ gvs []
    \\ rename [‘int_cmp cmp’]
    \\ Cases_on ‘cmp’ \\ gvs []
    \\ gvs [closSemTheory.evaluate_def,do_int_app_def,
            closSemTheory.do_app_def,imp_cmp_eq_num_cmp,
            w2n_lt |> INST_TYPE [alpha|->“:8”] |> SRULE [],
            closSemTheory.do_word_app_def])
  >- (
    imp_res_tac do_cmp_v_rel >>
    Cases_on `ty` using prim_type_cases >>
    gvs [closSemTheory.evaluate_def, closSemTheory.do_app_def] >>
    gvs [flatSemTheory.check_type_def, v_rel_def, flatSemTheory.do_cmp_def,
         compare_lit_def, compare_int_eq_zero, flatSemTheory.Boolv_def,
         do_int_app_def, str_test_def, MAP_MAP_o, o_DEF,
         closSemTheory.do_cmp_def, ORD_BOUND, closSemTheory.do_word_app_def,
         closSemTheory.Boolv_def, ORD_11,
         w2n_lt |> INST_TYPE [alpha |-> ``:8``] |> SRULE []] >>
    gvs [ctor_same_type_def, backend_commonTheory.true_tag_def,
         backend_commonTheory.false_tag_def, compare_int_eq_zero,
         EVAL ``backend_common$is_exn_tag 0``, EVAL ``backend_common$is_exn_tag 1``] >>
    (* the string case *)
    rpt (pop_assum kall_tac) >> rw [] >>
    gvs [mlstringTheory.mlstring_lt_nonrefl, AllCaseEqs()] >>
    metis_tac [mlstringTheory.mlstring_lt_cases])
  \\ gvs [flatSemTheory.check_type_def]
  \\ fs [Once v_rel_cases] \\ gvs [the_Litv_Float64_def]
  \\ gvs [closSemTheory.evaluate_def,closSemTheory.do_word_app_def,
          closSemTheory.do_app_def,AllCaseEqs(),
          closSemTheory.Boolv_def,fpSemTheory.fp_cmp_comp_def]
  \\ CCONTR_TAC \\ gvs []
QED

Theorem evaluate_compile_smallnum_arith[local]:
  evaluate (xs,db,t) = (Rval (witnesses ++ [Number i2; Number i1]),t1) /\
  backendProps$unsafe_index_bound (closSem$smallnum_witness_length t1.refs)
    witnesses = SOME bound /\
  do_arith a IntT [Litv (IntLit i1); Litv (IntLit i2)] =
    SOME (INR (Litv (IntLit result))) /\
  index_in_bounds bound i1 /\ index_in_bounds bound i2 /\
  index_in_bounds bound result ==>
  evaluate ([compile_smallnum_arith tt a xs],db,t) = (Rval [Number result],t1)
Proof
  rpt strip_tac
  \\ `index_in_bounds bound 0` by (
    Cases_on `bound` \\ simp [index_in_bounds_def])
  \\ gvs [oneline backendPropsTheory.unsafe_index_bound_def, AllCaseEqs()]
  \\ imp_res_tac evaluate_IMP_LENGTH
  \\ namedCases_on `a`
       ["", "", "", "rnd", "rnd", "", "", "", "", "", "", "", "", "sh"]
  \\ gvs [semanticPrimitivesTheory.do_arith_def,
          TypeBase.case_eq_of ``:ast$shift``, compile_smallnum_arith_def,
          compile_smallnum_div_def, evaluate_def, do_app_def, do_int_app_def,
          bounded_smallnum_app_def, smallnum_app_def]
  \\ Cases_on `rnd`
  \\ gvs [compile_smallnum_div_def, evaluate_def, do_app_def, do_int_app_def,
          bounded_smallnum_app_def, smallnum_app_def]
  \\ drule evaluate_compile_trunc_div \\ simp []
QED

Theorem dest_pow2_SOME[local]:
  !n k. dest_pow2 n = SOME k ==> n = 2 ** k
Proof
  ho_match_mp_tac dest_pow2_ind \\ rw []
  \\ pop_assum mp_tac
  \\ simp [Once dest_pow2_def, AllCaseEqs()]
  \\ rw [] \\ gvs [GSYM ADD1, EXP]
  \\ qspec_then `2` mp_tac DIVISION
  \\ simp [] \\ disch_then (qspec_then `n` mp_tac) \\ simp []
QED

Theorem BIT_MOD_2EXP[local]:
  BIT n (m MOD 2 ** k) <=> n < k /\ BIT n m
Proof
  Cases_on `n < k`
  >- (
    Cases_on `k`
    \\ gvs [bitTheory.BITS_ZERO3 |> GSYM, bitTheory.BIT_OF_BITS_THM])
  \\ simp []
  \\ irule bitTheory.NOT_BIT_GT_TWOEXP
  \\ irule LESS_LESS_EQ_TRANS
  \\ qexists_tac `2 ** k` \\ simp []
QED

Theorem BIT_mask_sub[local]:
  r < 2 ** k ==> (BIT n (2 ** k - (r + 1)) <=> n < k /\ ~BIT n r)
Proof
  strip_tac
  \\ Cases_on `r + 1 = 2 ** k`
  >- (
    `r = 2 ** k - 1` by decide_tac
    \\ simp [bitTheory.BIT_EXP_SUB1, bitTheory.BIT_ZERO])
  \\ `r + 1 < 2 ** k` by decide_tac
  \\ mp_tac (Q.SPECL [`k`,`n`,`r + 1`] bitTheory.BIT_COMPLEMENT)
  \\ simp []
QED

Theorem int_mod_complement[local]:
  0 < n ==> (-&p - 1) % &n = &(n - (p MOD n + 1)) : int
Proof
  strip_tac
  \\ irule integerTheory.INT_MOD_UNIQUE
  \\ drule DIVISION
  \\ disch_then (qspec_then `p` strip_assume_tac)
  \\ qabbrev_tac `q = p DIV n`
  \\ qabbrev_tac `d = p MOD n`
  \\ `&p = &q * &n + &d : int` by
    asm_simp_tac std_ss [integerTheory.INT_MUL, integerTheory.INT_ADD]
  \\ `&(n - (d + 1)) = &n - &d - 1 : int` by intLib.ARITH_TAC
  \\ simp []
  \\ qexists_tac `-&q - 1`
  \\ asm_rewrite_tac [integerTheory.INT_SUB_RDISTRIB, integerTheory.INT_MUL_LID,
                      GSYM integerTheory.INT_NEG_LMUL]
  \\ intLib.ARITH_TAC
QED

Theorem int_and_mask[local]:
  int_and i (2 ** k - 1) = i % 2 ** k
Proof
  `(2:int) ** k - 1 = &(2 ** k - 1)` by
    simp [integerTheory.INT_EXP, integerTheory.INT_SUB]
  \\ pop_assum SUBST1_TAC
  \\ rewrite_tac [integerTheory.INT_EXP]
  \\ rw [int_bitwiseTheory.int_bit_equiv, int_bitwiseTheory.int_bit_and]
  \\ Cases_on `0 <= i`
  >- (
    `?m. i = &m` by metis_tac [integerTheory.NUM_POSINT_EXISTS]
    \\ gvs [integerTheory.INT_MOD, int_bitwiseTheory.int_bit_def,
            BIT_MOD_2EXP, bitTheory.BIT_EXP_SUB1]
    \\ metis_tac [])
  \\ `?p. -i - 1 = &p` by (
    irule integerTheory.NUM_POSINT_EXISTS \\ intLib.ARITH_TAC)
  \\ `i = -&p - 1` by intLib.ARITH_TAC
  \\ `i % &(2 ** k) = &(2 ** k - (p MOD 2 ** k + 1))` by
    simp [int_mod_complement]
  \\ pop_assum SUBST1_TAC
  \\ `-&p - 1 < 0` by intLib.ARITH_TAC
  \\ gvs [int_bitwiseTheory.int_bit_def, int_bitwiseTheory.int_not_def,
          BIT_mask_sub, BIT_MOD_2EXP, bitTheory.BIT_EXP_SUB1]
  \\ metis_tac []
QED

Theorem dest_pow2_int[local]:
  ~(i < 0) /\ dest_pow2 (Num i) = SOME k ==>
  0 < i /\ &(2 ** k) = i /\ (!n. int_and n (i - 1) = n % i) /\
  (index_in_bounds NONE i ==> index_in_bounds NONE (i - 1))
Proof
  strip_tac
  \\ imp_res_tac dest_pow2_SOME
  \\ `i = 2 ** k` by (
    rewrite_tac [integerTheory.INT_EXP]
    \\ pop_assum (fn th => rewrite_tac [GSYM th])
    \\ intLib.ARITH_TAC)
  \\ `0 < i` by simp [integerTheory.INT_EXP]
  \\ conj_tac >- simp []
  \\ conj_tac >- simp [integerTheory.INT_EXP]
  \\ conj_tac >- asm_rewrite_tac [int_and_mask]
  \\ simp_tac std_ss [index_in_bounds_def]
  \\ qpat_x_assum `0 < i` mp_tac
  \\ rpt (pop_assum kall_tac)
  \\ simp [] \\ intLib.ARITH_TAC
QED

Theorem evaluate_compile_smallnum_arith_exn[local]:
  evaluate (xs,db,t) = (Rval (witnesses ++ [Number i2; Number i1]),t1) /\
  backendProps$unsafe_index_bound (closSem$smallnum_witness_length t1.refs)
    witnesses = SOME bound /\
  do_arith a IntT [Litv (IntLit i1); Litv (IntLit i2)] = SOME (INL exn) /\
  index_in_bounds bound i1 /\ index_in_bounds bound i2 ==>
  evaluate ([compile_smallnum_arith tt a xs],db,t) =
    (Rerr (Rraise (Exn (Block (backend_common$runtime_exn_tag div_tag) []))),t1)
Proof
  rpt strip_tac
  \\ gvs [oneline backendPropsTheory.unsafe_index_bound_def, AllCaseEqs()]
  \\ imp_res_tac evaluate_IMP_LENGTH
  \\ namedCases_on `a`
       ["", "", "", "rnd", "rnd", "", "", "", "", "", "", "", "", "sh"]
  \\ gvs [semanticPrimitivesTheory.do_arith_def,
          TypeBase.case_eq_of ``:ast$shift``, compile_smallnum_arith_def,
          compile_smallnum_div_def, evaluate_def, do_app_def, do_int_app_def,
          bounded_smallnum_app_def, smallnum_app_def]
  \\ Cases_on `rnd`
  \\ gvs [compile_smallnum_div_def, evaluate_def, do_app_def, do_int_app_def,
          bounded_smallnum_app_def, smallnum_app_def]
  \\ drule evaluate_compile_trunc_div \\ simp []
QED

Theorem evaluate_compile_smallnum_const_arith[local]:
  evaluate (xs,db,t) = (Rval (witnesses ++ [Number i2; Number i1]),t1) /\
  backendProps$unsafe_index_bound (closSem$smallnum_witness_length t1.refs)
    witnesses = SOME bound /\
  do_arith a IntT [Litv (IntLit i1); Litv (IntLit i2)] =
    SOME (INR (Litv (IntLit result))) /\
  index_in_bounds bound i1 /\ index_in_bounds bound i2 /\
  index_in_bounds bound result ==>
  evaluate ([compile_smallnum_const_arith tt a xs],db,t) =
    (Rval [Number result],t1)
Proof
  rpt strip_tac
  \\ drule_all evaluate_compile_smallnum_arith \\ strip_tac
  \\ simp [compile_smallnum_const_arith_def]
  \\ Cases_on `dest_const_arg xs` \\ simp []
  \\ qmatch_asmsub_rename_tac `dest_const_arg xs = SOME const_arg`
  \\ PairCases_on `const_arg`
  \\ gvs [dest_const_arg_SOME]
  \\ drule evaluate_dest_const \\ strip_tac
  \\ qpat_x_assum `evaluate ([_; _],_,_) = _` mp_tac
  \\ simp [evaluate_def, AllCaseEqs(), PULL_EXISTS]
  \\ rpt strip_tac
  \\ imp_res_tac evaluate_IMP_LENGTH
  \\ Cases_on `witnesses`
  \\ gvs [LENGTH_EQ_NUM_compute, backendPropsTheory.unsafe_index_bound_def]
  \\ Cases_on `a` \\ simp []
  >~ [`SmallLsl`] >- (
    rw []
    \\ gvs [evaluate_def, semanticPrimitivesTheory.do_arith_def,
            TypeBase.case_eq_of ``:ast$shift``, integerTheory.Num_neg,
            int_bitwiseTheory.int_shift_def, do_app_def, do_int_app_def])
  \\ Cases_on `d` \\ simp []
  \\ gvs [semanticPrimitivesTheory.do_arith_def]
  \\ rpt (CASE_TAC \\ simp [])
  \\ gvs [AllCaseEqs()]
  \\ drule_all dest_pow2_int \\ strip_tac
  \\ gvs [evaluate_def, do_app_def, do_int_app_def, bounded_smallnum_app_def,
          smallnum_app_def]
QED

Theorem evaluate_compile_smallnum_const_arith_exn[local]:
  evaluate (xs,db,t) = (Rval (witnesses ++ [Number i2; Number i1]),t1) /\
  backendProps$unsafe_index_bound (closSem$smallnum_witness_length t1.refs)
    witnesses = SOME bound /\
  do_arith a IntT [Litv (IntLit i1); Litv (IntLit i2)] = SOME (INL exn) /\
  index_in_bounds bound i1 /\ index_in_bounds bound i2 ==>
  evaluate ([compile_smallnum_const_arith tt a xs],db,t) =
    (Rerr (Rraise (Exn (Block (backend_common$runtime_exn_tag div_tag) []))),t1)
Proof
  rpt strip_tac
  \\ drule_all evaluate_compile_smallnum_arith_exn \\ strip_tac
  \\ simp [compile_smallnum_const_arith_def]
  \\ Cases_on `dest_const_arg xs` \\ simp []
  \\ qmatch_asmsub_rename_tac `dest_const_arg xs = SOME const_arg`
  \\ PairCases_on `const_arg`
  \\ gvs [dest_const_arg_SOME]
  \\ drule evaluate_dest_const \\ strip_tac
  \\ qpat_x_assum `evaluate ([_; _],_,_) = _` mp_tac
  \\ simp [evaluate_def, AllCaseEqs(), PULL_EXISTS]
  \\ rpt strip_tac
  \\ imp_res_tac evaluate_IMP_LENGTH
  \\ Cases_on `witnesses`
  \\ gvs [LENGTH_EQ_NUM_compute, backendPropsTheory.unsafe_index_bound_def]
  \\ Cases_on `a` \\ rw []
  \\ gvs [semanticPrimitivesTheory.do_arith_def,
          TypeBase.case_eq_of ``:ast$shift``]
  \\ Cases_on `d`
  \\ gvs [semanticPrimitivesTheory.do_arith_def, Once dest_pow2_def]
QED

Theorem evaluate_compile_smallnum_test[local]:
  evaluate (xs,db,t) = (Rval (witnesses ++ [Number i2; Number i1]),t1) /\
  backendProps$unsafe_index_bound (closSem$smallnum_witness_length t1.refs)
    witnesses = SOME bound /\
  semanticPrimitives$do_test test IntT
    (semanticPrimitives$Litv (IntLit i1))
    (semanticPrimitives$Litv (IntLit i2)) = Eq_val result /\
  index_in_bounds bound i1 /\ index_in_bounds bound i2 ==>
  evaluate ([compile_smallnum_test tt test xs],db,t) = (Rval [Boolv result],t1)
Proof
  rpt strip_tac
  \\ gvs [oneline backendPropsTheory.unsafe_index_bound_def, AllCaseEqs()]
  \\ namedCases_on `test` ["", "cmp", "alt_cmp"]
  \\ gvs [semanticPrimitivesTheory.do_test_def,
          semanticPrimitivesTheory.check_type_def,
          semanticPrimitivesTheory.do_eq_def, semanticPrimitivesTheory.dest_Litv_def,
          semanticPrimitivesTheory.lit_same_type_def,
          compile_smallnum_test_def, evaluate_def, do_app_def, do_int_app_def,
          bounded_smallnum_app_def, smallnum_app_def]
  \\ Cases_on `cmp`
  \\ gvs [compile_smallnum_test_def, evaluate_def, do_app_def, do_int_app_def,
          bounded_smallnum_app_def, smallnum_app_def]
QED

Theorem op_unsafe_arith:
  (∃a. op = Src (UnsafeIndexArith a)) ==>
  ^op_goal
Proof
  rpt strip_tac
  \\ gvs [flatSemTheory.do_app_def, AllCaseEqs(),
          rich_listTheory.LIST_REL_REVERSE1, LIST_REL_SPLIT1, v_rel_def]
  \\ drule_all smallnum_args_bound
  \\ disch_then (qx_choose_then `target_bound` strip_assume_tac)
  \\ res_tac
  \\ `2 <= LENGTH xs /\ LENGTH xs <= 3` by decide_tac
  \\ simp [compile_op_def, compile_unsafe_index_arity]
  >~ [`do_arith _ IntT _ = SOME (INL _)`] >- (
    full_simp_tac std_ss [GSYM APPEND_ASSOC, APPEND]
    \\ drule_all evaluate_compile_smallnum_const_arith_exn
    \\ strip_tac
    \\ simp [flatSemTheory.div_exn_v_def, v_rel_def])
  \\ full_simp_tac std_ss [GSYM APPEND_ASSOC, APPEND]
  \\ drule_all evaluate_compile_smallnum_const_arith
  \\ strip_tac
  \\ simp []
QED

Theorem op_unsafe_test:
  (∃test. op = Src (UnsafeIndexTest test)) ==>
  ^op_goal
Proof
  rpt strip_tac
  \\ gvs [flatSemTheory.do_app_def, AllCaseEqs(),
          rich_listTheory.LIST_REL_REVERSE1, LIST_REL_SPLIT1, v_rel_def]
  \\ drule_all smallnum_args_bound
  \\ disch_then (qx_choose_then `target_bound` strip_assume_tac)
  \\ res_tac
  \\ `2 <= LENGTH xs /\ LENGTH xs <= 3` by decide_tac
  \\ simp [compile_op_def, compile_unsafe_index_arity]
  \\ full_simp_tac std_ss [GSYM APPEND_ASSOC, APPEND]
  \\ drule_all evaluate_compile_smallnum_test
  \\ strip_tac
  \\ simp []
QED

Theorem op_ffi:
  (?n. op = Src (FFI n)) ==>
  ^op_goal
Proof
  rpt strip_tac \\ rveq \\ fs []
  \\ fs [flatSemTheory.do_app_def,list_case_eq,CaseEq "flatSem$v",PULL_EXISTS,
         CaseEq "ast$lit",store_assign_def,option_case_eq]
  \\ rw [] \\ fs [] \\ rveq \\ fs [LENGTH_EQ_NUM_compute] \\ rveq \\ fs []
  \\ fs [v_rel_def] \\ rveq \\ fs [PULL_EXISTS]
  \\ fs [compile_op_def,evaluate_def,do_app_def,arg1_def]
  \\ fs [CaseEq "store_v",CaseEq"ffi_result",option_case_eq,bool_case_eq]
  \\ rveq \\ fs [SWAP_REVERSE_SYM] \\ rveq \\ fs []
  \\ imp_res_tac lookup_byte_array \\ fs []
  \\ `t1.ffi = s1.ffi` by fs[state_rel_def] \\ fs [o_DEF]
  \\ fs [v_rel_def,Unit_def,EVAL ``tuple_tag``]
  \\ fs [state_rel_def,store_rel_def,EL_LUPDATE]
  \\ strip_tac
  \\ first_x_assum (qspec_then `i` mp_tac)
  \\ IF_CASES_TAC \\ fs [FLOOKUP_UPDATE]
  \\ IF_CASES_TAC \\ fs []
QED

Theorem op_id:
  op = Id ==>
  ^op_goal
Proof
  rpt strip_tac \\ rveq \\ fs[]
  \\ fs[flatSemTheory.do_app_def] \\ Cases_on ‘vs’ \\ fs[]
  \\ Cases_on ‘t'’ \\ fs[]
  \\ rveq \\ fs[compile_op_def]
  \\ gvs[LENGTH_EQ_NUM_compute,arg1_def]
QED

Theorem op_eval:
  op = Src Eval ==>
  ^op_goal
Proof
  simp [compile_op_def, flatSemTheory.do_app_def]
QED

Theorem op_thunk:
  ∀th_op. op = Src (ThunkOp th_op) ==> ^op_goal
Proof
  rpt strip_tac \\ rveq
  \\ gvs [flatSemTheory.do_app_def, compile_op_def, evaluate_def, do_app_def]
  \\ Cases_on `vs` \\ gvs []
  \\ Cases_on `th_op` \\ gvs []
  >- (
    Cases_on `t'` \\ gvs []
    \\ pairarg_tac \\ gvs []
    \\ rw []
    >- (
      gvs [flatSemTheory.bad_thunk_update_def, bad_thunk_update_def]
      \\ gvs [oneline flatSemTheory.dest_thunk_def, oneline dest_thunk_def,
              AllCaseEqs()]
      \\ Cases_on `y` \\ gvs [Once v_rel_cases]
      \\ gvs [state_rel_def, store_rel_def, store_lookup_def]
      \\ last_x_assum $ qspec_then `n'` assume_tac \\ gvs [])
    >- (
      gvs [store_alloc_def]
      \\ drule state_rel_LEAST \\ rw []
      \\ gvs [state_rel_def, store_rel_def] \\ rw []
      >- (
        gvs [FLOOKUP_UPDATE]
        \\ last_x_assum $ qspec_then `i` assume_tac \\ gvs [])
    \\ rw [EL_APPEND, FLOOKUP_UPDATE] \\ gvs []
    \\ last_x_assum $ qspec_then `i` assume_tac \\ gvs [])
    >- (simp [Once v_rel_cases] \\ gvs [store_alloc_def, state_rel_LEAST]))
  \\ gvs [AllCaseEqs(), PULL_EXISTS]
  \\ qpat_x_assum `v_rel (Loc _ _) _` mp_tac
  \\ rw [Once v_rel_cases]
  \\ qpat_x_assum `store_assign _ _ _ = _` mp_tac
  \\ simp [store_assign_def, store_v_same_type_def]
  \\ ntac 2 CASE_TAC \\ rw [GSYM PULL_EXISTS]
  >- (
    gvs [flatSemTheory.bad_thunk_update_def, bad_thunk_update_def] \\ rw []
    \\ gvs [oneline flatSemTheory.dest_thunk_def, oneline dest_thunk_def,
            AllCaseEqs()]
    \\ Cases_on `y'` \\ gvs [Once v_rel_cases]
    \\ gvs [state_rel_def, store_rel_def, store_lookup_def]
    \\ last_x_assum $ qspec_then `n` assume_tac \\ gvs [])
  >- (
    gvs [state_rel_def, store_rel_def]
    \\ first_x_assum (qspec_then `lnum` mp_tac) \\ gvs [] \\ rw []
    \\ simp [SF SFY_ss])
  >- (
    gvs [state_rel_def, store_rel_def]
    \\ rw [FLOOKUP_UPDATE, EL_LUPDATE]
    >- (last_x_assum $ qspec_then `i` assume_tac \\ gvs [])
    \\ CASE_TAC \\ rw []
    \\ last_x_assum $ qspec_then `i` assume_tac \\ gvs [])
  >- simp [Once v_rel_cases, Unit_def, EVAL ``tuple_tag``]
QED

Theorem scan_MAP_ORD[local]:
  ∀neq cs c.
    LENGTH (FST (SPLITP (λw:word8. (w = n2w (ORD c)) ⇔ ¬neq)
                       (MAP (n2w ∘ ORD) cs))) =
    LENGTH (FST (SPLITP (λx. (x = c) ⇔ ¬neq) cs))
Proof
  gen_tac \\ Induct \\ simp [SPLITP,ORD_BOUND,ORD_11] \\ rw []
QED

Theorem op_scan:
  op = Src Aw8ScanEq ∨ op = Src Aw8ScanNeq ∨
  op = Src StrScanEq ∨ op = Src StrScanNeq ⇒
  ^op_goal
Proof
  rpt strip_tac \\ rveq \\ fs []
  \\ gvs [flatSemTheory.do_app_def,AllCaseEqs(),PULL_EXISTS]
  \\ gvs [LENGTH_EQ_NUM_compute,v_rel_def,SWAP_REVERSE_SYM]
  \\ imp_res_tac lookup_byte_array
  \\ gvs [compile_op_def,compile_scan_def]
  \\ simp [evaluate_def,do_app_def,ORD_BOUND]
  \\ rewrite_tac [GSYM MAP_TAKE,GSYM MAP_DROP]
  \\ simp [subscript_exn_v_def,v_rel_def,w2n_lt |> INST_TYPE [alpha|->“:8”] |> SRULE [],
           integer_wordTheory.i2w_def,mlstringTheory.scan_eq_def,
           mlstringTheory.scan_neq_def,
           scan_MAP_ORD |> Q.SPEC ‘F’ |> SRULE [],
           scan_MAP_ORD |> Q.SPEC ‘T’ |> SRULE []]
QED

Theorem compile_op_correct:
  ^op_goal
Proof
  EVERY (map assume_tac
    [op_refs, op_str, op_str_unsafe, op_thunk, op_eq_gc, op_byte_arrays, op_scan,
     op_arrays, op_test, op_arith, op_unsafe_arith, op_unsafe_test,
     op_from_to, op_globals, op_blocks,
     op_ffi, op_byte_copy, op_word_copy, op_byte_bits, op_byte_bits_safe, op_eval, op_vectors, op_id])
  \\ `?this_is_case. this_is_case op` by (qexists_tac `K T` \\ fs [])
  \\ rpt strip_tac \\ fs [] \\ Cases_on `op`
  >- (
    qmatch_goalsub_rename_tac `compile_op _ (Src source_op) _`
    \\ Cases_on `source_op` \\ fs [] \\ gvs [flatSemTheory.do_app_def])
  \\ fs []
QED

Theorem v_rel_to_words:
  !x y xs. v_rel x y /\ flatSem$v_to_words x = SOME xs ==>
           ?ys. closSem$v_to_words y = SOME xs
Proof
  simp [flatSemTheory.v_to_words_def, closSemTheory.v_to_words_def]
  \\ rpt gen_tac
  \\ DEEP_INTRO_TAC some_intro
  \\ DEEP_INTRO_TAC some_intro
  \\ rpt strip_tac
  \\ fs []
  \\ drule_then drule v_rel_to_list
  >- (
    simp [LIST_REL_MAP1, CONV_RULE (DEPTH_CONV ETA_CONV) LIST_REL_MAP2]
    \\ simp [v_rel_def, EQ_SYM_EQ, ETA_THM]
    \\ CONV_TAC (DEPTH_CONV ETA_CONV)
    \\ simp []
  )
  \\ strip_tac
  \\ last_x_assum (qspec_then `xs` mp_tac)
  \\ rveq \\ fs []
  \\ simp [Once EQ_SYM_EQ]
  \\ full_simp_tac bool_ss [LIST_REL_MAP1, GSYM LIST_REL_eq]
  \\ first_x_assum mp_tac
  \\ match_mp_tac LIST_REL_mono
  \\ simp [Once v_rel_cases]
QED

Theorem v_rel_to_mlstring:
  !x y s. v_rel x y /\ flatSem$v_to_mlstring x = SOME s ==>
          closSem$v_to_mlstring y = SOME s
Proof
  rpt gen_tac
  \\ simp [flatSemTheory.v_to_mlstring_def, AllCaseEqs()]
  \\ strip_tac \\ gvs []
  \\ gvs [Once v_rel_cases, closSemTheory.v_to_mlstring_def,
          backend_commonTheory.bytes_to_mlstring_explode]
QED

Theorem do_eval_install:
  do_eval xs s.eval_config = SOME res /\
  state_rel s t /\
  LIST_REL v_rel xs ys ==>
  ?decs exps eval_config t'.
  state_rel (s with <|eval_config := eval_config;
                      ptr_eq_oracle := shift_seq 1 s.ptr_eq_oracle|>) t' /\
  res = (decs, eval_config, Unitv) /\
  do_install ys t = (if t'.clock = 0
    then (Rerr (Rabort Rtimeout_error), t')
    else (Rval (exps ++ compile [] [Con None NONE []]), dec_clock 1 t')) /\
  no_Mat_decs decs /\
  (?envv dsv. xs = [envv; dsv]) /\
  (t'.clock <> 0 ==> exps = compile_decs decs)
Proof
  rw []
  \\ `install_config_rel' s.eval_config t.compile_oracle t.compile`
    by fs [state_rel_def]
  \\ fs [install_config_rel'_def]
  \\ fs [do_eval_def, case_eq_thms]
  \\ fs [listTheory.SWAP_REVERSE_SYM]
  \\ rpt (pairarg_tac \\ fs [])
  \\ rveq \\ fs [case_eq_thms, pair_case_eq]
  \\ rveq \\ fs []
  \\ drule_then drule v_rel_to_mlstring
  \\ drule_then drule v_rel_to_words
  \\ rw []
  \\ fs [do_install_def, pure_co_def |> REWRITE_RULE [FUN_EQ_THM],
    shift_seq_def |> REWRITE_RULE [FUN_EQ_THM]]
  \\ fs [pure_cc_def, inc_compile_decs'_def, compile_decs_def]
  \\ qexists_tac `compile_decs decs`
  \\ qexists_tac `t with <| compile_oracle := shift_seq 1 t.compile_oracle;
        ptr_eq_oracle := shift_seq 1 t.ptr_eq_oracle;
        code := t.code |++ [] |>`
  \\ conj_tac
  >- (
    fs [state_rel_def, install_config_rel'_def, shift_seq_def, o_DEF]
  )
  \\ first_x_assum (qspec_then `0` mp_tac)
  \\ simp [dec_clock_def, bool_case_eq]
  \\ simp [state_component_equality]
QED

Theorem compile_single_DEEP_INTRO:
  !P. (!exp'. flat_to_clos$compile m [exp] = [exp'] ==> P [exp']) ==>
  P (flat_to_clos$compile m [exp])
Proof
  qspecl_then [`m`, `[exp]`] assume_tac LENGTH_compile
  \\ fs [LENGTH_EQ_NUM_compute]
QED

Theorem rel_update_thunk[local]:
  state_rel s1 s2 ∧
  LIST_REL v_rel vs ys ⇒
    (update_thunk [Loc v ptr] s1.refs vs = SOME refs1 ⇒
       ∃refs2. update_thunk [RefPtr v ptr] s2.refs ys = SOME refs2 ∧
               state_rel (s1 with refs := refs1) (s2 with refs := refs2))
Proof
  rw []
  \\ gvs [oneline flatSemTheory.update_thunk_def, oneline update_thunk_def,
          AllCaseEqs()] \\ rw []
  \\ gvs [store_assign_def, store_v_same_type_def]
  \\ Cases_on `EL ptr s1.refs` \\ gvs []
  \\ Cases_on `t` \\ gvs []
  \\ `∃b. FLOOKUP s2.refs ptr = SOME (Thunk NotEvaluated b)` by (
    gvs [state_rel_def, store_rel_def]
    \\ last_x_assum $ qspec_then `ptr` assume_tac \\ gvs [])
  \\ gvs [oneline flatSemTheory.dest_thunk_def, oneline dest_thunk_def,
          AllCaseEqs()]
  \\ gvs [Once v_rel_cases, store_thunk_def, AllCaseEqs(), PULL_EXISTS]
  \\ (
    TRY (drule_all lookup_refv \\ rw [] \\ gvs [])
    \\ TRY (drule_all lookup_byte_array \\ rw [] \\ gvs [])
    \\ TRY (drule_all lookup_array \\ rw [] \\ gvs [])
    \\ gvs [state_rel_def, store_rel_def, FLOOKUP_UPDATE, EL_LUPDATE] \\ rw []
    >- (
      rename1 `FLOOKUP s2.refs idx = _`
      \\ last_x_assum $ qspec_then `idx` assume_tac \\ gvs [])
    >- (simp [Once v_rel_cases] \\ metis_tac [])
    >- (
      rename1 `EL idx s1.refs`
      \\ last_x_assum $ qspec_then `idx` assume_tac \\ gvs []))
QED

Theorem stop_exits_IMP[local]:
  stop_exits x = (s,r) ∧ r ≠ Rerr (Rabort Rtype_error) ⇒
  x = (s,r) ∧ ∀n vs. r ≠ Rerr (Rraise (ExitTo n vs))
Proof
  metis_tac [stop_exits_no_type_error]
QED

Theorem block_exits_exit_rel[local]:
  result_rel R (exit_rel v_rel) r1 r2 ∧ closSem$evaluate x = (r2,t) ∧
  (∀n vs. r1 ≠ Rerr (Rraise (ExitTo n vs))) ⇒
  block_exits (r2,t) = (r2,t)
Proof
  rw [block_exits_cases] \\ CCONTR_TAC \\ gvs []
  \\ rename1 `exit_rel _ e1 (ExitTo _ _)` \\ Cases_on `e1` \\ gvs []
QED

Theorem evaluate_decs_no_exit[local]:
  ∀ds s s1 n vs. evaluate_decs s ds ≠ (s1,SOME (Rraise (ExitTo n vs)))
Proof
  Induct \\ rw [flatSemTheory.evaluate_def, AllCaseEqs()]
  \\ CCONTR_TAC \\ gvs [] \\ metis_tac []
QED

Resume compile_correct[App]:
  rpt strip_tac
  \\ fs [evaluate_def,compile_def,flatSemTheory.evaluate_def]
  \\ rfs [pair_case_eq]
  \\ fs [EVERY_REVERSE, Q.ISPEC `no_Mat` ETA_THM]
  \\ first_x_assum drule
  \\ disch_then drule
  \\ impl_tac THEN1 (CCONTR_TAC \\ fs [])
  \\ strip_tac
  \\ Cases_on `op = Src (ThunkOp ForceThunk)` >- (
    gvs [dest_nop_def, compile_op_def, evaluate_def, AllCaseEqs(), PULL_EXISTS]
    \\ gvs [oneline flatSemTheory.dest_thunk_def, oneline dest_thunk_def,
            AllCaseEqs(), PULL_EXISTS]
    \\ rgs [Once v_rel_cases]
    \\ drule_all lookup_thunk \\ rw [] \\ gvs []
    \\ imp_res_tac state_rel_IMP_clock \\ gvs [PULL_EXISTS]
    \\ imp_res_tac state_rel_dec_clock
    >- (
      last_x_assum $ qspecl_then [`[SOME «f»]`, `[w]`, `t1`] mp_tac
      \\ impl_tac
      >- gvs [env_rel_def, findi_def, flatSemTheory.AppUnit_def]
      \\ rw [AppUnit_def, flatSemTheory.AppUnit_def, dest_nop_def, compile_op_def,
             arg2_def, findi_def, SmartCons_def, compile_def]
      \\ goal_assum drule \\ gvs []
      \\ drule_all rel_update_thunk \\ rw [])
    \\ drule stop_exits_IMP \\ simp [] \\ strip_tac
    \\ last_x_assum drule
    \\ disch_then $ qspecl_then [`[SOME «f»]`, `[w]`, `t1`] mp_tac
    \\ rw [env_rel_def, AppUnit_def, flatSemTheory.AppUnit_def, dest_nop_def, compile_op_def,
           arg2_def, findi_def, SmartCons_def, compile_def]
    \\ goal_assum drule \\ gvs [])
  \\ Cases_on `op = Src Opapp` \\ fs []
  THEN1
   (fs [compile_op_def,dest_nop_def] \\ rveq
    \\ reverse (fs [result_case_eq] \\ rveq \\ fs [] \\ rveq \\ fs [])
    THEN1
     (Cases_on `compile m (REVERSE es)` \\ fs [arg2_def]
      \\ fs [evaluate_def]
      \\ rename [`_ = _::ys`] \\ Cases_on `ys` \\ fs [arg2_def]
      \\ fs [evaluate_def]
      \\ rename [`_ = _::_::ys`] \\ Cases_on `ys` \\ fs [arg2_def]
      \\ fs [evaluate_def] \\ fs [pair_case_eq,result_case_eq])
    \\ fs [option_case_eq,pair_case_eq] \\ rveq \\ fs []
    \\ fs [flatSemTheory.do_opapp_def]
    \\ `?f x. vs = [x;f]` by fs [list_case_eq,SWAP_REVERSE_SYM]
    \\ rveq \\ fs [] \\ rveq \\ fs []
    \\ `?ef ex. es = [ex;ef]` by
      (imp_res_tac evaluate_IMP_LENGTH \\ fs [LENGTH_compile]
       \\ Cases_on `es` \\ fs [] \\ Cases_on `t'` \\ fs [])
    \\ rveq \\ fs [] \\ rveq \\ fs []
    \\ `compile m [ef; ex] = HD (compile m [ef]) :: HD (compile m [ex]) :: []` by
          fs [compile_def,LENGTH_compile]
    \\ asm_rewrite_tac [arg2_def] \\ fs []
    \\ fs [evaluate_def,LENGTH_compile]
    \\ qpat_x_assum `evaluate _ = _` mp_tac
    \\ once_rewrite_tac [evaluate_CONS] \\ fs []
    \\ fs [pair_case_eq,result_case_eq,PULL_EXISTS]
    \\ rpt strip_tac \\ rveq \\ fs []
    \\ `?vx. v = [vx]` by
        (imp_res_tac evaluate_IMP_LENGTH \\ fs [LENGTH_compile] \\ Cases_on `v` \\ fs [])
    \\ rveq \\ fs []
    \\ fs [evaluate_def]
    \\ Cases_on `f` \\ fs [] \\ rveq \\ fs []
    \\ qpat_x_assum `v_rel _ _` mp_tac
    \\ once_rewrite_tac [v_rel_cases] \\ fs []
    \\ strip_tac \\ fs []
    \\ rename [`state_rel s1 t1`]
    \\ `1 <= t1.max_app /\ t1.clock = s1.clock` by fs [state_rel_def]
    \\ fs [dest_closure_def,check_loc_def] \\ rveq \\ fs []
    THEN1
     (Cases_on `s1.clock = 0`
      THEN1 (fs [] \\ fs [state_rel_def] \\ rveq \\ fs[])
      \\ fs []
      \\ rename [`compile (SOME vn::m1) [e],vx::db1,dec_clock 1 t1`]
      \\ `state_rel (dec_clock s1) (dec_clock 1 t1)` by
           fs [flatSemTheory.dec_clock_def,dec_clock_def,state_rel_def]
      \\ drule_all stop_exits_IMP \\ strip_tac
      \\ first_x_assum drule \\ disch_then drule
      \\ `env_rel (e' with v updated_by (λenv. (vn,x)::env))
                (SOME vn::m1) (vx::db1)` by
            (ho_match_mp_tac env_rel_CONS_upd \\ fs [env_rel_def])
      \\ disch_then drule \\ simp [] \\ strip_tac \\ fs []
      \\ drule_then drule block_exits_exit_rel
      \\ simp [] \\ disch_then kall_tac
      \\ Cases_on `res1` \\ fs [] \\ rveq \\ fs []
      \\ imp_res_tac evaluate_sing \\ rveq \\ fs [])
    \\ fs [EL_MAP]
    \\ CONV_TAC (DEPTH_CONV PairRules.PBETA_CONV) \\ fs []
    \\ Cases_on `s1.clock = 0`
    THEN1 (fs [] \\ fs [state_rel_def] \\ rveq \\ fs[])
    \\ fs [option_case_eq,pair_case_eq] \\ rveq \\ fs []
    \\ `state_rel (dec_clock s1) (dec_clock 1 t1)` by
         fs [flatSemTheory.dec_clock_def,dec_clock_def,state_rel_def]
    \\ drule_all stop_exits_IMP \\ strip_tac
    \\ first_x_assum drule \\ disch_then drule
    \\ qpat_x_assum `ALL_DISTINCT (MAP FST l0)` assume_tac
    \\ fs [find_recfun_EL]
    \\ qpat_x_assum `SND (EL n l0) = (_,_)` assume_tac
    \\ drule IMP_PAIR \\ strip_tac \\ rveq
    \\ fs []
    \\ qmatch_goalsub_abbrev_tac `evaluate (compile m2 _, db2, _)`
    \\ disch_then (qspecl_then [`m2`,`db2`] mp_tac)
    \\ reverse impl_tac
    THEN1
     (strip_tac \\ fs []
      \\ drule_then drule block_exits_exit_rel
      \\ simp [] \\ disch_then kall_tac
      \\ rpt (goal_assum (first_assum o mp_then Any mp_tac))
      \\ Cases_on `res1` \\ fs []
      \\ rveq \\ fs [] \\ imp_res_tac evaluate_sing \\ fs [])
    \\ unabbrev_all_tac
    \\ reverse conj_tac
    THEN1 (fs [EVERY_EL] \\ fs [EL_MAP])
    \\ fs []
    \\ match_mp_tac env_rel_CONS
    \\ fs [build_rec_env_eq_MAP]
    \\ match_mp_tac env_rel_APPEND \\ fs []
    \\ fs [MAP_MAP_o,o_DEF]
    \\ CONV_TAC (DEPTH_CONV PairRules.PBETA_CONV) \\ fs []
    \\ match_mp_tac LIST_REL_MAP_GENLIST \\ fs [] \\ rw []
    \\ once_rewrite_tac [v_rel_cases] \\ fs []
    \\ rename [`env_rel env3 m3 db3`]
    \\ qexists_tac `m3` \\ fs []
    \\ fs [o_DEF])
  \\ Cases_on `op = Src Eval`
  THEN1 (
    simp [compile_op_def, evaluate_def, dest_nop_def]
    \\ fs [case_eq_thms, pair_case_eq] \\ rveq \\ fs []
    \\ drule (Q.INST [`ys` |-> `REVERSE zs`] do_eval_install)
    \\ simp []
    \\ rpt (disch_then drule)
    \\ strip_tac
    \\ drule_then strip_assume_tac state_rel_dec_clock
    \\ fs []
    \\ fs [bool_case_eq] \\ rveq \\ fs []
    \\ fs [Q.ISPEC `(x, y)` EQ_SYM_EQ, pair_case_eq]
    \\ fs []
    \\ last_x_assum drule
    \\ impl_tac >- (CCONTR_TAC \\ fs [])
    \\ rw []
    \\ fs [option_case_eq] \\ rveq \\ fs []
    \\ rveq \\ fs []
    \\ simp [evaluate_append, compile_def, evaluate_def, do_app_def,
             evaluate_SmartCons]
    \\ simp [v_rel_def, Unitv_def]
    \\ rename1 `exc_rel _ e e1`
    \\ Cases_on `e` \\ fs []
    \\ rename1 `exit_rel _ r _` \\ Cases_on `r` \\ fs [evaluate_decs_no_exit]
  )
  \\ Cases_on ‘dest_nop op es’
  THEN1
   (reverse (fs [result_case_eq])
    \\ rveq \\ fs [] \\ rveq \\ fs []
    THEN1 (drule compile_op_evaluates_args \\ fs [])
    \\ fs [option_case_eq,pair_case_eq] \\ rveq \\ fs []
    \\ rename [`state_rel s1 t1`,`LIST_REL v_rel vs ws`,`_ = SOME (s2,res2)`]
    \\ qmatch_goalsub_rename_tac `compile_op tt op cexps`
    \\ drule EVERY2_REVERSE
    \\ qmatch_goalsub_rename_tac `LIST_REL _ vvs`
    \\ fs [] \\ rw []
    \\ match_mp_tac (GEN_ALL compile_op_correct)
    \\ rpt (asm_exists_tac \\ fs [])
    \\ imp_res_tac evaluate_IMP_LENGTH
    \\ imp_res_tac LIST_REL_LENGTH \\ fs [])
  \\ gvs [dest_nop_thm,AllCaseEqs(),PULL_EXISTS]
  \\ qpat_x_assum ‘_ = (_,_)’ mp_tac
  \\ simp [Once compile_def,dest_nop_def,compile_op_def]
  \\ fs [arg1_def]
  \\ DEEP_INTRO_TAC compile_single_DEEP_INTRO \\ ntac 2 strip_tac
  \\ last_x_assum mp_tac
  \\ last_x_assum mp_tac
  \\ fs [flatSemTheory.evaluate_def,AllCaseEqs(),PULL_EXISTS]
  \\ fs [flatSemTheory.do_app_def,AllCaseEqs(),PULL_EXISTS,check_type_def,
         do_conversion_def,v_to_flat_def,flat_to_v_def]
  \\ fs [evaluate_def,AllCaseEqs(),PULL_EXISTS] \\ rw []
  \\ imp_res_tac closPropsTheory.evaluate_IMP_LENGTH
  \\ gvs [LENGTH_EQ_NUM_compute]
  \\ fs [check_type_def]
  \\ gvs [semanticPrimitivesTheory.check_type_def]
  \\ qpat_x_assum ‘v_rel _ _’ mp_tac
  \\ once_rewrite_tac [v_rel_cases] \\ fs [evaluate_def,AllCaseEqs()]
  \\ rw [] \\ gvs [integer_wordTheory.i2w_pos,ORD_BOUND,evaluate_def]
  \\ fs [v_to_flat_def]
  \\ ‘w2n w < dimword (:8)’ by fs [w2n_lt] \\ fs []
  \\ ‘¬(&w2n w > 255i)’ by intLib.COOPER_TAC \\ fs[]
  \\ rw [] \\ fs [] \\ gvs []
QED

Resume compile_correct[dec]:
  rw []
  \\ fs [flatSemTheory.evaluate_def, pair_case_eq]
  \\ fs [compile_decs_def]
  \\ rename1 `stop_exits _ = (_,r)`
  \\ `r ≠ Rerr (Rabort Rtype_error)` by (CCONTR_TAC \\ fs [])
  \\ drule_all stop_exits_IMP \\ strip_tac
  \\ first_x_assum (qspecl_then [`[]`, `[]`] drule)
  \\ simp [env_rel_def]
  \\ disch_then drule
  \\ strip_tac
  \\ fs []
  \\ fs [case_eq_thms, bool_case_eq]
  \\ rveq \\ fs []
QED

Resume compile_correct[decs_nil]:
  rw []
  \\ fs [compile_decs_def, flatSemTheory.evaluate_def, evaluate_def]
  \\ rveq \\ fs []
QED

Resume compile_correct[decs_cons]:
  rw []
  \\ fs [compile_decs_def, flatSemTheory.evaluate_def, evaluate_def]
  \\ fs [pair_case_eq]
  \\ fs []
  \\ first_x_assum drule
  \\ reverse (fs [option_case_eq])
  >- (
    rveq \\ fs []
    \\ Cases_on `d` \\ fs []
    \\ fs [compile_decs_def, evaluate_append]
    \\ rw []
    \\ fs [evaluate_def]
  )
  \\ Cases_on `d` \\ fs []
  \\ fs [compile_decs_def, evaluate_append]
  \\ rw []
  \\ first_x_assum drule
  \\ rw []
  \\ fs [evaluate_def]
  \\ rveq \\ fs []
  \\ EVERY_CASE_TAC \\ fs []
  \\ metis_tac [LIST_REL_APPEND_suff]
QED

Finalise compile_correct;

Theorem compile_decs_correct = last (CONJUNCTS compile_correct)

Theorem compile_decs_correct2:
  evaluate_decs s1 decs = res_tup /\
  evaluate (compile_decs decs, [], s2) = (res2, t2) /\
  state_rel s1 s2 /\ no_Mat_decs decs /\
  SND res_tup ≠ SOME (Rabort Rtype_error) ==>
  state_rel (FST res_tup) t2 /\
  result_rel (\x y. T) (exit_rel v_rel)
    (case SND res_tup of NONE => Rval [] | SOME e => Rerr e) res2
Proof
  PairCases_on `res_tup`
  \\ rw []
  \\ drule_then drule compile_decs_correct
  \\ simp []
  \\ rw []
  \\ CASE_TAC \\ fs []
QED

Theorem FST_SND_EQ_CASE:
  FST = (\(a, b). a) /\ SND = (\(a, b). b)
Proof
  simp [FUN_EQ_THM, FORALL_PROD]
QED

Theorem evaluate_compile_prog_initial_state:
  0 < max_app ⇒
  (evaluate (compile_prog ds,[], initial_state ffi max_app FEMPTY co cc pe k) =
   case evaluate (compile_decs ds,[],
          initial_state' (has_install_list (compile_decs ds)) ffi max_app FEMPTY co cc pe k) of
   | (Rval vs1,s1) => (Rval (Unit::vs1),s1)
   | res => res)
Proof
  fs [compile_prog_def,clos_interpTheory.attach_interpreter_def]
  \\ simp [Once closPropsTheory.evaluate_CONS]
  \\ Cases_on ‘has_install_list (compile_decs ds)’ \\ fs []
  \\ fs [compile_prog_def,clos_interpTheory.compile_init_def]
  \\ fs [closSemTheory.evaluate_def]
  \\ fs [closSemTheory.do_app_def,closSemTheory.do_int_app_def,initial_state_def,get_global_def,LUPDATE_def,
         EVAL “REPLICATE 1 x”]
  \\ CASE_TAC \\ fs [initial_state'_def, EVAL “Unit : closSem$v”]
QED

Theorem evaluate_compile_prog_initial_state_FST_Err:
  0 < max_app ⇒
  (FST (evaluate (compile_prog ds,[], initial_state ffi max_app FEMPTY co cc pe k)) = Rerr e ⇔
   FST (evaluate (compile_decs ds,[], initial_state' (has_install_list (compile_decs ds))
                                                    ffi max_app FEMPTY co cc pe k)) = Rerr e)
Proof
  fs [compile_prog_def,clos_interpTheory.attach_interpreter_def]
  \\ simp [Once closPropsTheory.evaluate_CONS]
  \\ Cases_on ‘has_install_list (compile_decs ds)’ \\ fs []
  \\ fs [compile_prog_def,clos_interpTheory.compile_init_def]
  \\ fs [closSemTheory.evaluate_def]
  \\ fs [closSemTheory.do_app_def,closSemTheory.do_int_app_def,
        initial_state_def,get_global_def,LUPDATE_def,
         EVAL “REPLICATE 1 x”]
  \\ CASE_TAC \\ fs [initial_state'_def, EVAL “Unit : closSem$v”]
  \\ CASE_TAC \\ fs [initial_state'_def, EVAL “Unit : closSem$v”]
QED

Theorem compile_semantics_body[local]:
   0 < max_app /\ no_Mat_decs ds /\ install_config_rel' ec co cc ==>
   flatSem$semantics ec (ffi:'ffi ffi_state) pe ds ≠ Fail ==>
   closSem$semantics_body ffi max_app FEMPTY co cc pe (compile_prog ds) =
   flatSem$semantics ec ffi pe ds
Proof
  strip_tac
  \\ simp[flatSemTheory.semantics_def]
  \\ IF_CASES_TAC \\ fs[]
  \\ DEEP_INTRO_TAC some_intro \\ simp[]
  \\ conj_tac
  >- (
    rw[] \\ simp[closSemTheory.semantics_body_def,evaluate_compile_prog_initial_state_FST_Err]
    \\ IF_CASES_TAC \\ fs[]
    THEN1
     (
      qhdtm_x_assum`flatSem$evaluate_decs`kall_tac
      \\ last_x_assum(qspec_then`k'`mp_tac) \\ simp[]
      \\ fs [FST_SND_EQ_CASE]
      \\ rpt (pairarg_tac \\ fs [])
      \\ drule_then drule compile_decs_correct2
      \\ simp [state_rel_initial_state]
      \\ CCONTR_TAC \\ fs [] \\ fs []
      \\ fs [option_case_eq])
    \\ DEEP_INTRO_TAC some_intro \\ simp[]
    \\ conj_tac
    >- (
      rw[evaluate_compile_prog_initial_state]
      \\ qmatch_assum_abbrev_tac`flatSem$evaluate_decs ss es = _`
      \\ fs [option_case_eq,result_case_eq]
      \\ qmatch_asmsub_abbrev_tac`closSem$evaluate bp`
      \\ drule (Q.GENL [`extra`, `res2`, `s2`]
            evaluate_decs_add_to_clock_io_events_mono_alt)
      \\ Q.ISPEC_THEN`bp`(mp_tac o Q.GEN`extra`)
            (CONJUNCT1 closPropsTheory.evaluate_add_to_clock_io_events_mono)
      \\ simp[Abbr`ss`,Abbr`bp`]
      \\ disch_then(qspec_then`k`strip_assume_tac)
      \\ disch_then(qspec_then`k'`strip_assume_tac)
      \\ gvs [CaseEq"prod"]
      \\ drule(GEN_ALL(SIMP_RULE std_ss [](CONJUNCT1 closPropsTheory.evaluate_add_to_clock)))
      \\ disch_then(qspec_then `k` mp_tac)
      \\ impl_tac >- rpt(PURE_FULL_CASE_TAC \\ fs[])
      \\ drule(GEN_ALL(SIMP_RULE std_ss []
           (ONCE_REWRITE_RULE [CONJ_COMM] flatPropsTheory.evaluate_decs_add_to_clock)))
      \\ disch_then(qspec_then `k'` mp_tac)
      \\ impl_tac >- rpt(PURE_FULL_CASE_TAC \\ fs[])
      \\ ntac 2 strip_tac \\ fs[]
      \\ drule_then drule compile_decs_correct2
      \\ simp [flatPropsTheory.initial_state_clock,
               closPropsTheory.initial_state_clock,
               state_rel_initial_state]
      \\ impl_tac >- (CCONTR_TAC \\ fs [])
      \\ strip_tac \\ unabbrev_all_tac \\ fs[]
      \\ fs[initial_state_def] \\ rfs[]
      \\ rveq \\ fs []
      \\ every_case_tac
      \\ fs[state_component_equality] \\ fs [state_rel_def])
    \\ qexists_tac `k`
    \\ simp [PAIR_FST_SND_EQ]
    \\ simp [FST_SND_EQ_CASE]
    \\ pairarg_tac \\ fs []
    \\ gs [evaluate_compile_prog_initial_state,CaseEq"prod"]
    \\ drule_then drule compile_decs_correct2
    \\ simp [state_rel_initial_state]
    \\ impl_tac >- (CCONTR_TAC \\ fs [])
    \\ strip_tac \\ fs []
    \\ every_case_tac \\ gvs [])
  \\ strip_tac
  \\ fs [GSYM IMP_DISJ_THM]
  \\ simp[closSemTheory.semantics_body_def]
  \\ IF_CASES_TAC \\ fs [] >- (
    last_x_assum(qspec_then`k`strip_assume_tac)
    \\ gs [FST_SND_EQ_CASE,evaluate_compile_prog_initial_state_FST_Err]
    \\ rpt (pairarg_tac \\ fs [])
    \\ rveq \\ fs []
    \\ drule_then drule compile_decs_correct2
    \\ simp [state_rel_initial_state]
    \\ res_tac
    \\ every_case_tac
  )
  \\ DEEP_INTRO_TAC some_intro \\ simp[]
  \\ conj_tac
  >- (
    spose_not_then strip_assume_tac
    \\ last_x_assum(qspec_then`k`mp_tac)
    \\ simp [FST_SND_EQ_CASE]
    \\ rpt (pairarg_tac \\ fs [])
    \\ gs [FST_SND_EQ_CASE,evaluate_compile_prog_initial_state,CaseEq"prod"]
    \\ rveq \\ fs []
    \\ CCONTR_TAC
    \\ drule_then drule compile_decs_correct2
    \\ simp [state_rel_initial_state]
    \\ res_tac
    \\ every_case_tac \\ fs [])
  \\ strip_tac
  \\ rpt (AP_TERM_TAC ORELSE AP_THM_TAC)
  \\ simp[FUN_EQ_THM] \\ gen_tac
  \\ rpt (AP_TERM_TAC ORELSE AP_THM_TAC)
  \\ gs [FST_SND_EQ_CASE,evaluate_compile_prog_initial_state_FST_Err]
  \\ simp [FST_SND_EQ_CASE]
  \\ rpt (pairarg_tac \\ fs [])
  \\ gs [FST_SND_EQ_CASE,evaluate_compile_prog_initial_state,CaseEq"prod"]
  \\ drule_then drule compile_decs_correct2
  \\ simp [state_rel_initial_state]
  \\ impl_tac
  >- (last_x_assum (qspec_then `k` mp_tac) \\ fs [])
  \\ gvs [AllCaseEqs(),state_rel_def]
QED

Theorem compile_semantics':
   0 < max_app /\ no_Mat_decs ds /\ install_config_rel' ec co cc ==>
   flatSem$semantics ec (ffi:'ffi ffi_state) pe ds ≠ Fail ==>
   closSem$semantics ffi max_app FEMPTY co cc pe (compile_prog ds) =
   flatSem$semantics ec ffi pe ds
Proof
  rpt strip_tac
  \\ drule_all compile_semantics_body
  \\ simp [closSemTheory.semantics_def]
  \\ strip_tac
  \\ IF_CASES_TAC \\ fs []
  \\ qpat_x_assum `_ ≠ Fail` mp_tac
  \\ simp [flatSemTheory.semantics_def]
  \\ IF_CASES_TAC \\ fs []
  \\ `F` suffices_by simp []
  \\ first_x_assum (qspec_then `k` mp_tac)
  \\ gs [FST_SND_EQ_CASE, evaluate_compile_prog_initial_state_FST_Err]
  \\ rpt (pairarg_tac \\ gvs [])
  \\ drule_then drule compile_decs_correct2
  \\ simp [state_rel_initial_state]
  \\ rename1 `evaluate_decs _ ds = (_,r)`
  \\ Cases_on `r` \\ simp []
  \\ rename1 `evaluate_decs _ ds = (_,SOME e)`
  \\ Cases_on `e` \\ simp []
  \\ rename1 `evaluate_decs _ ds = (_,SOME (Rraise r))`
  \\ Cases_on `r` \\ fs [evaluate_decs_no_exit]
QED

Theorem inc_compile_decs_intro[local]:
  pure_co (insert_interp ## I) ∘ pure_co inc_compile_decs' ∘ f =
  pure_co inc_compile_decs ∘ f ∧
  pure_cc inc_compile_decs' (pure_cc (insert_interp ## I) cc) =
  pure_cc inc_compile_decs cc
Proof
  fs [pure_co_def,FUN_EQ_THM,pure_cc_def,inc_compile_decs_def,FORALL_PROD,
      inc_compile_decs'_def] \\ rw []
  \\ Cases_on ‘f x’ \\ fs []
  \\ fs [inc_compile_decs_def,inc_compile_decs'_def]
QED

Definition install_config_rel_def:
  install_config_rel ic co cc ⇔
    (∀i. no_Mat_decs (SND (ic.compile_oracle i))) ∧
    co = pure_co inc_compile_decs ∘ ic.compile_oracle ∧
    ic.compile = pure_cc inc_compile_decs cc
End

Theorem compile_semantics:
  0 < max_app ∧ no_Mat_decs ds ∧ install_config_rel ec co cc ⇒
  semantics ec ffi pe ds ≠ Fail ⇒
  semantics ffi max_app FEMPTY co cc pe (compile_prog ds) =
  semantics ec ffi pe ds
Proof
  rpt strip_tac
  \\ drule_at (Pos last) compile_semantics'
  \\ disch_then $ drule_then $ mp_tac o GSYM
  \\ fs [install_config_rel'_def]
  \\ fs [install_config_rel_def,GSYM inc_compile_decs_intro]
  \\ disch_then $ qspec_then ‘pure_cc (insert_interp ## I) cc’ mp_tac
  \\ impl_tac >- fs []
  \\ strip_tac \\ fs []
  \\ fs [compile_prog_def]
  \\ irule semantics_attach_interpreter
  \\ fs [] \\ rw []
  \\ fs [inc_compile_decs'_def]
QED

Theorem contains_App_SOME_APPEND:
  closProps$contains_App_SOME ma (xs ++ ys) <=>
  closProps$contains_App_SOME ma xs \/ closProps$contains_App_SOME ma ys
Proof
  simp [Once closPropsTheory.contains_App_SOME_EXISTS]
  \\ simp [GSYM closPropsTheory.contains_App_SOME_EXISTS]
QED

Theorem CopyWord_checked_props:
  set_globals (CopyWord_checked trace source_array alloc_new) = {||} /\
  esgc_free (CopyWord_checked trace source_array alloc_new) /\
  no_mti (CopyWord_checked trace source_array alloc_new) /\
  every_Fn_vs_NONE [CopyWord_checked trace source_array alloc_new] /\
  ~contains_App_SOME max_app [CopyWord_checked trace source_array alloc_new]
Proof
  Cases_on `source_array`
  \\ Cases_on `alloc_new`
  \\ simp [CopyWord_checked_def,closPropsTheory.set_globals_def,
           closPropsTheory.esgc_free_def,closPropsTheory.no_mti_def,
           closPropsTheory.every_Fn_vs_NONE_def,
           closPropsTheory.contains_App_SOME_def,closPropsTheory.op_gbag_def]
QED

val props_defs = [CopyWord_checked_props, compile_shift_props, closPropsTheory.contains_App_SOME_def,
    closPropsTheory.every_Fn_vs_NONE_def,
    closPropsTheory.no_mti_def, Q.ISPEC `no_mti` ETA_THM,
    closPropsTheory.esgc_free_def]

Theorem EVERY_IMP_HD:
  EVERY P xs /\ ~ NULL xs ==> P (HD xs)
Proof
  Cases_on `xs` \\ simp []
QED

Theorem elist_globals_empty:
   !es. closProps$elist_globals es = {||} <=>
        !e. MEM e es ==> set_globals e = {||}
Proof
  Induct \\ fs [] \\ rw [] \\ eq_tac \\ rw [] \\ fs []
QED

Theorem set_globals_SmartCons:
  set_globals (SmartCons t tag xs) = elist_globals xs
Proof
  rw [SmartCons_def] \\ TRY CASE_TAC \\ fs [op_gbag_def,NULL_EQ]
  \\ drule dest_Constants_IMP
  \\ qid_spec_tac ‘x’ \\ qid_spec_tac ‘xs’
  \\ Induct \\ fs [] \\ rw [] \\ res_tac \\ fs []
  \\ imp_res_tac dest_Constant_IMP \\ gvs [op_gbag_def]
QED

Theorem esgc_free_SmartCons:
  esgc_free (SmartCons t tag xs) = EVERY esgc_free xs
Proof
  rw [SmartCons_def] \\ TRY CASE_TAC \\ fs [esgc_free_def,NULL_EQ]
  \\ drule dest_Constants_IMP
  \\ qid_spec_tac ‘x’ \\ qid_spec_tac ‘xs’
  \\ Induct \\ fs [] \\ rw [] \\ res_tac \\ fs []
  \\ imp_res_tac dest_Constant_IMP \\ gvs [esgc_free_def]
QED

Theorem flat_FINITE_BAG_set_globals[simp]:
  (∀e. FINITE_BAG (flatProps$set_globals e)) ∧
  (∀e. FINITE_BAG (flatProps$elist_globals e))
Proof
  ho_match_mp_tac flatPropsTheory.set_globals_ind
  \\ fs [flatPropsTheory.set_globals_def]
  \\ Cases \\ fs [flatPropsTheory.op_gbag_def]
QED

Theorem clos_FINITE_BAG_set_globals[simp]:
  (∀e. FINITE_BAG (closProps$set_globals e)) ∧
  (∀e. FINITE_BAG (closProps$elist_globals e))
Proof
  ho_match_mp_tac closPropsTheory.set_globals_ind
  \\ fs [closPropsTheory.set_globals_def]
  \\ Cases \\ fs [closPropsTheory.op_gbag_def]
  \\ rename1 ‘GlobOp g’ \\ Cases_on ‘g’
  \\ fs [closPropsTheory.op_gbag_def]
QED

Theorem BAG_IMAGE_FOLDR_lemma[local]:
  ∀xs.
    BAG_IMAGE SUC (FOLDR $⊎ {||} (MAP flatProps$set_globals xs)) =
    FOLDR $⊎ {||} (MAP (BAG_IMAGE SUC o set_globals) xs) ∧
    FINITE_BAG (FOLDR $⊎ {||} (MAP flatProps$set_globals xs))
Proof
  Induct \\ fs []
QED

Theorem compile_smallnum_div_props[simp]:
  set_globals (compile_smallnum_div t op xs) = elist_globals xs /\
  (esgc_free (compile_smallnum_div t op xs) = EVERY esgc_free xs) /\
  (no_mti (compile_smallnum_div t op xs) = EVERY no_mti xs) /\
  (every_Fn_vs_NONE [compile_smallnum_div t op xs] = every_Fn_vs_NONE xs) /\
  (contains_App_SOME max_app [compile_smallnum_div t op xs] =
   contains_App_SOME max_app xs)
Proof
  simp ([compile_smallnum_div_def, closPropsTheory.op_gbag_def]
        @ props_defs)
  \\ IF_CASES_TAC
  \\ simp (props_defs @ [closPropsTheory.op_gbag_def, EVERY_GENLIST,
       Once every_Fn_vs_NONE_EVERY, Once contains_App_SOME_EXISTS,
       EXISTS_MEM, MEM_GENLIST])
  \\ simp [elist_globals_empty, MEM_GENLIST, PULL_EXISTS, contains_App_SOME_def]
QED

Theorem compile_trunc_div_props[simp]:
  set_globals (compile_trunc_div t is_div k xs) = elist_globals xs /\
  (esgc_free (compile_trunc_div t is_div k xs) = EVERY esgc_free xs) /\
  (no_mti (compile_trunc_div t is_div k xs) = EVERY no_mti xs) /\
  (every_Fn_vs_NONE [compile_trunc_div t is_div k xs] = every_Fn_vs_NONE xs) /\
  (contains_App_SOME max_app [compile_trunc_div t is_div k xs] =
   contains_App_SOME max_app xs)
Proof
  Cases_on `is_div`
  \\ simp ([compile_trunc_div_def, compile_quot_def, compile_rem_def,
            compile_sign_differs_def, closPropsTheory.op_gbag_def] @ props_defs)
QED

Theorem compile_scan_props[simp]:
  set_globals (compile_scan t neq xs) = elist_globals xs ∧
  (esgc_free (compile_scan t neq xs) = EVERY esgc_free xs) ∧
  (no_mti (compile_scan t neq xs) = EVERY no_mti xs) ∧
  (every_Fn_vs_NONE [compile_scan t neq xs] = every_Fn_vs_NONE xs) ∧
  (contains_App_SOME max_app [compile_scan t neq xs] =
   contains_App_SOME max_app xs)
Proof
  simp ([compile_scan_def,closPropsTheory.op_gbag_def] @ props_defs)
QED

Theorem compile_smallnum_arith_props[local]:
  set_globals (compile_smallnum_arith t a xs) = elist_globals xs ∧
  (esgc_free (compile_smallnum_arith t a xs) = EVERY esgc_free xs) ∧
  (no_mti (compile_smallnum_arith t a xs) = EVERY no_mti xs) ∧
  (every_Fn_vs_NONE [compile_smallnum_arith t a xs] = every_Fn_vs_NONE xs) ∧
  (contains_App_SOME max_app [compile_smallnum_arith t a xs] =
   contains_App_SOME max_app xs)
Proof
  Cases_on `a`
  \\ simp ([compile_smallnum_arith_def, closPropsTheory.op_gbag_def] @ props_defs)
  \\ Cases_on `d`
  \\ simp ([compile_smallnum_arith_def, closPropsTheory.op_gbag_def] @ props_defs)
QED

Theorem compile_smallnum_const_arith_props[simp]:
  set_globals (compile_smallnum_const_arith t a xs) = elist_globals xs ∧
  (esgc_free (compile_smallnum_const_arith t a xs) = EVERY esgc_free xs) ∧
  (no_mti (compile_smallnum_const_arith t a xs) = EVERY no_mti xs) ∧
  (every_Fn_vs_NONE [compile_smallnum_const_arith t a xs] =
   every_Fn_vs_NONE xs) ∧
  (contains_App_SOME max_app [compile_smallnum_const_arith t a xs] =
   contains_App_SOME max_app xs)
Proof
  simp [compile_smallnum_const_arith_def]
  \\ Cases_on `dest_const_arg xs` \\ simp [compile_smallnum_arith_props]
  \\ qmatch_asmsub_rename_tac `dest_const_arg xs = SOME const_arg`
  \\ PairCases_on `const_arg`
  \\ gvs [dest_const_arg_SOME]
  \\ drule dest_const_SOME \\ strip_tac \\ gvs []
  \\ Cases_on `a` \\ simp [compile_smallnum_arith_props]
  \\ rpt (CASE_TAC \\ simp [compile_smallnum_arith_props])
  \\ simp ([compile_smallnum_arith_props, closPropsTheory.op_gbag_def] @ props_defs)
QED

Theorem compile_set_globals:
  ∀m e. EVERY no_Mat e ==>
  closProps$elist_globals (compile m e) = BAG_IMAGE SUC (flatProps$elist_globals e)
Proof
  ho_match_mp_tac flat_to_closTheory.compile_ind
  \\ simp [compile_def, elist_globals_REVERSE]
  \\ rw []
  \\ fs [EVERY_REVERSE, Q.ISPEC `no_Mat` ETA_THM]
  \\ gvs [dest_nop_thm]
  >~ [‘dest_nop op es’] >- (
    qmatch_goalsub_abbrev_tac `compile_op _ op` \\ Cases_on `op`
      \\ simp ([compile_op_def, compile_arith_def,
                compile_unsafe_index_def, compile_smallnum_test_def,
                compile_smallnum_arith_def] @ props_defs)
    >~ [`dest_nop (Src _) es`] >- (
      qmatch_asmsub_rename_tac `dest_nop (Src source_op) es`
      \\ Cases_on `source_op`
      \\ gvs []
      \\ rpt (CASE_TAC \\ simp props_defs)
        \\ simp [compile_def, closPropsTheory.op_gbag_def,set_globals_SmartCons,
                 flatPropsTheory.op_gbag_def, closPropsTheory.elist_globals_append]
        \\ ntac 2
                (fs [dest_nop_def]
                 \\ simp ([CopyByteAw8_def, CopyByteStr_def] @ props_defs)
                 \\ simp [arg1_def, arg2_def]
                 \\ gvs [AllCaseEqs()]
                 \\ EVERY_CASE_TAC
                 \\ simp [flatPropsTheory.op_gbag_def, closPropsTheory.op_gbag_def]
                 \\ fs [Q.ISPEC `{||}` EQ_SYM_EQ, COMM_BAG_UNION, dest_pat_def]
                 \\ rpt (DEEP_INTRO_TAC compile_single_DEEP_INTRO
                         \\ rw [] \\ fs [])))
      \\ rpt (CASE_TAC \\ simp props_defs)
      \\ simp [compile_def, closPropsTheory.op_gbag_def,set_globals_SmartCons,
               flatPropsTheory.op_gbag_def, closPropsTheory.elist_globals_append]
      \\ ntac 2
              (fs [dest_nop_def]
               \\ simp ([CopyByteAw8_def, CopyByteStr_def] @ props_defs)
               \\ simp [arg1_def, arg2_def]
               \\ gvs [AllCaseEqs()]
               \\ EVERY_CASE_TAC
               \\ simp [flatPropsTheory.op_gbag_def, closPropsTheory.op_gbag_def]
               \\ fs [Q.ISPEC `{||}` EQ_SYM_EQ, COMM_BAG_UNION, dest_pat_def]
               \\ rpt (DEEP_INTRO_TAC compile_single_DEEP_INTRO
                       \\ rw [] \\ fs [])))
  >~ [`compile_lit _ _`] >- (
    qmatch_goalsub_rename_tac `compile_lit _ literal`
    \\ Cases_on `literal` \\ simp [compile_lit_def,op_gbag_def])
  \\ simp [compile_def, closPropsTheory.op_gbag_def,set_globals_SmartCons,
    flatPropsTheory.op_gbag_def, closPropsTheory.elist_globals_append]
  \\ rpt (
    DEEP_INTRO_TAC compile_single_DEEP_INTRO
    \\ rw [] \\ fs []
  )
  \\ fs [dest_nop_def]
  \\ simp ([CopyByteAw8_def, CopyByteStr_def] @ props_defs)
  \\ simp [arg1_def, arg2_def]
  \\ gvs [AllCaseEqs()]
  \\ EVERY_CASE_TAC
  \\ simp [flatPropsTheory.op_gbag_def, closPropsTheory.op_gbag_def]
  \\ fs [Q.ISPEC `{||}` EQ_SYM_EQ, COMM_BAG_UNION, dest_pat_def]
  \\ rpt (DEEP_INTRO_TAC compile_single_DEEP_INTRO
          \\ rw [] \\ fs [])
  \\ fs [dest_pat_def]
  \\ simp [flatPropsTheory.elist_globals_FOLDR,
           closPropsTheory.elist_globals_FOLDR]
  \\ pop_assum kall_tac
  \\ rewrite_tac [BAG_IMAGE_FOLDR_lemma]
  \\ irule FOLDR_CONG
  \\ simp [MAP_MAP_o]
  \\ irule MAP_CONG
  \\ simp [FORALL_PROD]
  \\ rw []
  \\ fs [EVERY_MAP]
  \\ fs [EVERY_MEM]
  \\ res_tac
  \\ fs []
  \\ rpt (DEEP_INTRO_TAC compile_single_DEEP_INTRO
          \\ rw [] \\ fs [])
QED

Theorem compile_eq_set_globals:
  flat_to_clos$compile m exps = exps' /\
  EVERY no_Mat exps ==>
  closProps$elist_globals exps' = BAG_IMAGE SUC (flatProps$elist_globals exps)
Proof
  metis_tac [compile_set_globals]
QED

Theorem compile_decs_set_globals:
  ∀decs. no_Mat_decs decs ==>
  closProps$elist_globals (compile_decs decs) =
  BAG_IMAGE SUC (flatProps$elist_globals decs)
Proof
  Induct
  \\ simp [compile_decs_def]
  \\ Cases
  \\ simp [compile_decs_def, closPropsTheory.elist_globals_append]
  \\ simp [compile_set_globals]
QED

Theorem compile_prog_set_globals:
  ∀decs. no_Mat_decs decs ==>
  closProps$elist_globals (compile_prog decs) =
  {|0|} ⊎ BAG_IMAGE SUC (flatProps$elist_globals decs)
Proof
  fs [compile_prog_def,clos_interpTheory.attach_interpreter_def,
      op_gbag_def,compile_decs_set_globals,clos_interpTheory.compile_init_def]
  \\ rw [] \\ fs [op_gbag_def,EVAL “set_globals clos_interpreter”]
QED

Theorem compile_esgc_free:
  !m e. EVERY flatProps$esgc_free e /\ EVERY no_Mat e ==>
    EVERY closProps$esgc_free (flat_to_clos$compile m e)
Proof
  ho_match_mp_tac compile_ind
  \\ simp [compile_def, closPropsTheory.esgc_free_def]
  \\ simp [EVERY_REVERSE]
  \\ rw []
  \\ fs [EVERY_REVERSE, Q.ISPEC `no_Mat` ETA_THM]
  >~ [`compile_lit _ _`] >- (
    qmatch_goalsub_rename_tac `compile_lit _ literal`
    \\ Cases_on `literal` \\ simp [compile_lit_def])
  >~ [`dest_nop op es`] >- (
    reverse (Cases_on `dest_nop op es`) \\ fs []
    THEN1 (gvs [dest_nop_thm])
    \\ last_x_assum kall_tac
    \\ qmatch_goalsub_rename_tac `compile_op _ flat_op _`
    \\ Cases_on `flat_op`
    >~ [`dest_nop (Src _) es`] >- (
      qmatch_asmsub_rename_tac `dest_nop (Src source_op) es`
      \\ Cases_on `source_op`
      \\ simp ([compile_op_def, compile_arith_def,
                compile_unsafe_index_def, compile_smallnum_test_def,
                compile_smallnum_arith_def] @ props_defs)
      \\ rpt (CASE_TAC \\ simp props_defs)
      \\ simp [compile_def, closPropsTheory.op_gbag_def,esgc_free_SmartCons,
        flatPropsTheory.op_gbag_def, closPropsTheory.elist_globals_append]
      \\ rpt (
        DEEP_INTRO_TAC compile_single_DEEP_INTRO
        \\ rw [] \\ fs []
      )
      \\ fs [dest_nop_def]
      \\ simp ([CopyByteAw8_def, CopyByteStr_def] @ props_defs)
      \\ simp [arg1_def, arg2_def]
      \\ EVERY_CASE_TAC
      \\ simp [flatPropsTheory.op_gbag_def, closPropsTheory.op_gbag_def]
      \\ fs [])
    \\ simp ([compile_op_def, compile_arith_def,
              compile_unsafe_index_def, compile_smallnum_test_def,
              compile_smallnum_arith_def] @ props_defs)
    \\ rpt (CASE_TAC \\ simp props_defs)
    \\ simp [compile_def, closPropsTheory.op_gbag_def,esgc_free_SmartCons,
      flatPropsTheory.op_gbag_def, closPropsTheory.elist_globals_append]
    \\ rpt (
      DEEP_INTRO_TAC compile_single_DEEP_INTRO
      \\ rw [] \\ fs []
    )
    \\ fs [dest_nop_def]
    \\ simp ([CopyByteAw8_def, CopyByteStr_def] @ props_defs)
    \\ simp [arg1_def, arg2_def]
    \\ EVERY_CASE_TAC
    \\ simp [flatPropsTheory.op_gbag_def, closPropsTheory.op_gbag_def]
    \\ fs [])
  \\ simp [compile_def, closPropsTheory.op_gbag_def,esgc_free_SmartCons,
    flatPropsTheory.op_gbag_def, closPropsTheory.elist_globals_append]
  \\ rpt (
    DEEP_INTRO_TAC compile_single_DEEP_INTRO
    \\ rw [] \\ fs []
  )
  \\ fs [dest_nop_def]
  \\ simp ([CopyByteAw8_def, CopyByteStr_def] @ props_defs)
  \\ simp [arg1_def, arg2_def]
  \\ EVERY_CASE_TAC
  \\ simp [flatPropsTheory.op_gbag_def, closPropsTheory.op_gbag_def]
  \\ fs [Q.ISPEC `{||}` EQ_SYM_EQ, EVERY_REVERSE]
  \\ imp_res_tac compile_eq_set_globals
  \\ fs []
  \\ rpt (DEEP_INTRO_TAC compile_single_DEEP_INTRO
    \\ rw [] \\ fs [])
  \\ fs [dest_pat_def]
  \\ simp [elglobals_EQ_EMPTY, MEM_MAP, PULL_EXISTS]
  \\ fs [flatPropsTheory.elist_globals_eq_empty,
    FORALL_PROD, MEM_MAP, PULL_EXISTS]
  \\ rw []
  \\ res_tac
  \\ DEEP_INTRO_TAC compile_single_DEEP_INTRO
  \\ rw [] \\ fs []
  \\ imp_res_tac compile_eq_set_globals
  \\ fs [EVERY_MEM, MEM_MAP, PULL_EXISTS, FORALL_PROD]
  \\ res_tac
  \\ fs []
QED

Theorem compile_decs_esgc_free:
  !decs. EVERY (flatProps$esgc_free) decs /\
  no_Mat_decs decs ==>
  EVERY closProps$esgc_free (compile_decs decs)
Proof
  Induct
  \\ simp [compile_decs_def]
  \\ Cases
  \\ simp [compile_decs_def]
  \\ simp [compile_esgc_free]
QED

Theorem compile_prog_esgc_free:
  !decs. EVERY (flatProps$esgc_free) decs /\
  no_Mat_decs decs ==>
  EVERY closProps$esgc_free (compile_prog decs)
Proof
  fs [compile_decs_esgc_free,compile_prog_def]
  \\ rw [clos_interpTheory.attach_interpreter_def,
         clos_interpTheory.compile_init_def,compile_decs_esgc_free]
  \\ EVAL_TAC  \\ fs []
QED

Theorem contains_App_SOME_SmartCons:
  contains_App_SOME max_app [SmartCons t tag xs] =
  contains_App_SOME max_app xs
Proof
  rw [SmartCons_def] \\ TRY CASE_TAC \\ fs [contains_App_SOME_def,NULL_EQ]
  \\ drule dest_Constants_IMP
  \\ qid_spec_tac ‘x’ \\ qid_spec_tac ‘xs’
  \\ Induct \\ fs [] \\ rw [] \\ res_tac \\ fs [contains_App_SOME_def]
  \\ imp_res_tac dest_Constant_IMP \\ gvs [contains_App_SOME_def]
  \\ pop_assum mp_tac
  \\ once_rewrite_tac [contains_App_SOME_EXISTS]
  \\ fs [EXISTS_MEM,EVERY_MEM]
  \\ fs [contains_App_SOME_def]
QED

Theorem every_Fn_vs_NONE_SmartCons:
  every_Fn_vs_NONE [SmartCons t tag xs] =
  every_Fn_vs_NONE xs
Proof
  rw [SmartCons_def] \\ TRY CASE_TAC \\ fs [every_Fn_vs_NONE_def,NULL_EQ]
  \\ drule dest_Constants_IMP
  \\ qid_spec_tac ‘x’ \\ qid_spec_tac ‘xs’
  \\ Induct \\ fs [] \\ rw [] \\ res_tac \\ fs [every_Fn_vs_NONE_def]
  \\ imp_res_tac dest_Constant_IMP \\ gvs [every_Fn_vs_NONE_def]
  \\ Cases_on ‘xs'’ \\ fs []
QED

Theorem no_mti_SmartCons:
  no_mti (SmartCons t tag xs) = EVERY no_mti xs
Proof
  rw [SmartCons_def] \\ TRY CASE_TAC \\ fs [no_mti_def,SF ETA_ss,NULL_EQ]
  \\ drule dest_Constants_IMP
  \\ qid_spec_tac ‘x’ \\ qid_spec_tac ‘xs’
  \\ Induct \\ fs [] \\ rw [] \\ res_tac \\ fs [no_mti_def]
  \\ imp_res_tac dest_Constant_IMP \\ gvs [no_mti_def]
QED

Theorem compile_syntactic_props:
  0 < max_app ⇒ ∀m e.
    ¬closProps$contains_App_SOME max_app (compile m e) /\
    EVERY closProps$no_mti (compile m e) /\
    closProps$every_Fn_vs_NONE (compile m e)
Proof
  disch_tac
  \\ ho_match_mp_tac compile_ind
  \\ simp ([compile_def] @ props_defs)
  \\ simp [contains_App_SOME_APPEND, EVERY_REVERSE,contains_App_SOME_SmartCons,
           no_mti_SmartCons, every_Fn_vs_NONE_SmartCons]
  \\ rpt CONJ_TAC \\ rpt gen_tac \\ rpt (disch_then strip_assume_tac)
  >~ [`compile_lit _ _`] >- (
    qmatch_goalsub_rename_tac `compile_lit _ literal`
    \\ Cases_on `literal` \\ simp ([compile_lit_def] @ props_defs))
  >~ [`dest_nop op es`] >- (
    reverse (Cases_on `dest_nop op es`) \\ fs []
    \\ qmatch_goalsub_rename_tac `compile_op _ flat_op _`
    \\ Cases_on `flat_op`
    >~ [`dest_nop (Src _) es`] >- (
      qmatch_asmsub_rename_tac `dest_nop (Src source_op) es`
      \\ Cases_on `source_op`
      \\ simp ([compile_op_def, compile_arith_def,
                compile_unsafe_index_def, compile_smallnum_test_def,
                compile_smallnum_arith_def] @ props_defs)
      \\ rpt (CASE_TAC \\ simp props_defs)
      \\ fs [dest_nop_def]
      \\ simp ([CopyByteAw8_def, CopyByteStr_def] @ props_defs)
      \\ simp [arg1_def, arg2_def]
      \\ EVERY_CASE_TAC
      \\ fs props_defs
      \\ imp_res_tac EVERY_IMP_HD
      \\ fs [NULL_LENGTH, EVERY_REVERSE]
      \\ simp [Once closPropsTheory.contains_App_SOME_EXISTS,
            Once closPropsTheory.every_Fn_vs_NONE_EVERY,
            EVERY_MAP, ELIM_UNCURRY]
      \\ rw [EVERY_MEM, FORALL_PROD]
      \\ qmatch_goalsub_rename_tac `closLang$ThunkOp thunk_kind`
      \\ Cases_on `thunk_kind`
      \\ fs props_defs)
    \\ simp ([compile_op_def, compile_arith_def,
              compile_unsafe_index_def, compile_smallnum_test_def,
              compile_smallnum_arith_def] @ props_defs)
    \\ rpt (CASE_TAC \\ simp props_defs)
    \\ fs [dest_nop_def]
    \\ simp ([CopyByteAw8_def, CopyByteStr_def] @ props_defs)
    \\ simp [arg1_def, arg2_def]
    \\ EVERY_CASE_TAC
    \\ fs props_defs
    \\ imp_res_tac EVERY_IMP_HD
    \\ fs [NULL_LENGTH, EVERY_REVERSE]
    \\ simp [Once closPropsTheory.contains_App_SOME_EXISTS,
          Once closPropsTheory.every_Fn_vs_NONE_EVERY,
          EVERY_MAP, ELIM_UNCURRY]
    \\ rw [EVERY_MEM, FORALL_PROD]
    \\ first_x_assum drule
    \\ rw []
    \\ imp_res_tac EVERY_IMP_HD
    \\ fs [NULL_LENGTH])
  \\ fs [dest_nop_def]
  \\ simp ([CopyByteAw8_def, CopyByteStr_def] @ props_defs)
  \\ simp [arg1_def, arg2_def]
  \\ EVERY_CASE_TAC
  \\ fs props_defs
  \\ imp_res_tac EVERY_IMP_HD
  \\ fs [NULL_LENGTH, EVERY_REVERSE]
  \\ simp [Once closPropsTheory.contains_App_SOME_EXISTS,
        Once closPropsTheory.every_Fn_vs_NONE_EVERY,
        EVERY_MAP, ELIM_UNCURRY]
  \\ rw [EVERY_MEM, FORALL_PROD]
  \\ first_x_assum drule
  \\ rw []
  \\ imp_res_tac EVERY_IMP_HD
  \\ fs [NULL_LENGTH]
QED

Theorem compile_decs_syntactic_props:
  !decs. EVERY closProps$no_mti (compile_decs decs) /\
    closProps$every_Fn_vs_NONE (compile_decs decs) /\
    (0 < max_app ==> ¬closProps$contains_App_SOME max_app (compile_decs decs))
Proof
  Induct
  \\ simp ([compile_decs_def] @ props_defs)
  \\ Cases
  \\ simp ([compile_decs_def, contains_App_SOME_APPEND] @ props_defs)
  \\ rw [] \\ simp [compile_syntactic_props]
QED

Theorem contains_App_SOME_compile_init[local]:
  0 < max_app ⇒ ¬contains_App_SOME max_app [compile_init b]
Proof
  EVAL_TAC \\ rw [] \\ EVAL_TAC \\ fs []
QED

Theorem no_mti_compile_init[local]:
  no_mti (compile_init b)
Proof
  Cases_on ‘b’ \\ fs [] \\ EVAL_TAC
QED

Theorem every_Fn_vs_NONE_compile_init[local]:
  every_Fn_vs_NONE [compile_init b]
Proof
  Cases_on ‘b’ \\ fs [] \\ EVAL_TAC
QED

Theorem contains_App_SOME_compile_init[local]:
  1 ≤ max_app ⇒
  contains_App_SOME max_app [compile_init b] = F
Proof
  Cases_on ‘b’ \\ fs [] \\ EVAL_TAC \\ fs []
QED

Theorem compile_prog_syntactic_props:
  !decs. EVERY closProps$no_mti (compile_prog decs) /\
    closProps$every_Fn_vs_NONE (compile_prog decs) /\
    (0 < max_app ==> ¬closProps$contains_App_SOME max_app (compile_prog decs))
Proof
  fs [compile_prog_def] \\ rw []
  \\ fs [compile_decs_syntactic_props,clos_interpTheory.attach_interpreter_def]
  \\ Cases_on ‘compile_decs decs’
  \\ fs [no_mti_compile_init,every_Fn_vs_NONE_compile_init]
  \\ fs [contains_App_SOME_def,contains_App_SOME_compile_init]
  \\ pop_assum $ assume_tac o GSYM
  \\ fs [compile_decs_syntactic_props,contains_App_SOME_compile_init]
QED

Theorem FST_inc_compile_syntactic_props:
  EVERY closProps$no_mti (FST (inc_compile_decs decs)) /\
  closProps$every_Fn_vs_NONE (FST (inc_compile_decs decs)) /\
  (0 < max_app ==> ¬closProps$contains_App_SOME max_app (FST (inc_compile_decs decs)))
Proof
  rw [inc_compile_decs_def, compile_decs_syntactic_props, contains_App_SOME_APPEND,
      EVERY_MEM,MEM_MAP]
  \\ rpt $ irule_at Any contains_App_SOME_insert_interp
  \\ rpt $ irule every_Fn_vs_NONE_insert_interp \\ fs []
  \\ rw [compile_decs_syntactic_props, contains_App_SOME_APPEND, EVERY_MEM,MEM_MAP]
  \\ drule_then irule insert_interp_no_mti
  \\ rw [compile_decs_syntactic_props, EVERY_MEM,MEM_MAP]
QED

Theorem FST_inc_compile_set_globals:
  ∀decs. no_Mat_decs decs ==>
  closProps$elist_globals (FST (inc_compile_decs decs)) =
  BAG_IMAGE SUC (flatProps$elist_globals decs)
Proof
  simp [inc_compile_decs_def, closPropsTheory.elist_globals_append,
        elist_globals_insert_interp]
  \\ simp [compile_decs_set_globals]
QED

Theorem FST_inc_compile_esgc_free:
  EVERY (flatProps$esgc_free) decs /\
  no_Mat_decs decs ==>
  EVERY closProps$esgc_free (FST (inc_compile_decs decs))
Proof
  simp [inc_compile_decs_def]
  \\ simp [compile_decs_esgc_free,insert_interp_esgc_free]
QED
