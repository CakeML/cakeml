(*
  Proof of type soundness: a type-correct program does not crash.
*)
Theory typeSound
Libs
  preamble
Ancestors
  ast typeSystem semanticPrimitives fpSem evaluate namespaceProps
  semanticPrimitivesProps evaluateProps weakening
  typeSysProps typeSoundInvariants semantics
  primSemEnv[qualified]

val _ = temp_delsimps ["NORMEQ_CONV"]

val _ = temp_delsimps ["lift_disj_eq", "lift_imp_disj"]

val type_num_defs = LIST_CONJ [
    Tarray_num_def,
    Tbool_num_def,
    Tchar_num_def,
    Texn_num_def,
    Tfn_num_def,
    Tint_num_def,
    Tlist_num_def,
    Tref_num_def,
    Tstring_num_def,
    Ttup_num_def,
    Tvector_num_def,
    Tword64_num_def,
    Tword8_num_def,
    Tword8array_num_def,
    Tdouble_num_def];

Theorem list_rel_flat:
  !R l1 l2. LIST_REL (LIST_REL R) l1 l2 ⇒ LIST_REL R (FLAT l1) (FLAT l2)
Proof
  Induct_on `l1`
  >> rw [FLAT]
  >> rw [FLAT]
  >> irule EVERY2_APPEND_suff
  >> rw []
QED

Theorem fst_triple[local]:
  (\ (x,y,z). x) = FST
Proof
  rw [FUN_EQ_THM]
  >> pairarg_tac
  >> rw []
QED

Theorem disjoint_image:
  !s1 s2 f. DISJOINT (IMAGE f s1) (IMAGE f s2) ⇒ DISJOINT s1 s2
Proof
  rw [DISJOINT_DEF, EXTENSION]
  >> metis_tac []
QED

Theorem sing_list[local]:
  !l. LENGTH l = 1 ⇔ ?x. l = [x]
Proof
  Cases
  >> rw []
  >> Cases_on `t`
  >> rw []
QED

Theorem EVERY_LIST_REL[local]:
  EVERY (\x. f x y) l = LIST_REL (\x y. f x y) l (REPLICATE (LENGTH l) y)
Proof
  induct_on `l` >>
  srw_tac[][REPLICATE]
QED

Theorem v_unchanged[simp]:
  !tenv x. tenv with v := tenv.v = tenv
Proof
  srw_tac[][type_env_component_equality]
QED

Theorem check_dup_ctors_thm:
  check_dup_ctors (tvs,tn,condefs) = ALL_DISTINCT (MAP FST condefs)
Proof
  rw [check_dup_ctors_def] >>
  induct_on `condefs` >>
  rw [] >>
  pairarg_tac >>
  fs [] >>
  eq_tac >>
  rw [] >>
  induct_on `condefs` >>
  rw [] >>
  pairarg_tac >>
  fs []
QED

(* Classifying values of basic types *)
Theorem prim_canonical_values_thm:
  (type_v tvs ctMap tenvS v Tint ∧ ctMap_ok ctMap ⇒ (∃n. v = Litv (IntLit n))) ∧
  (type_v tvs ctMap tenvS v Tchar ∧ ctMap_ok ctMap ⇒ (∃c. v = Litv (Char c))) ∧
  (type_v tvs ctMap tenvS v Tstring ∧ ctMap_ok ctMap ⇒ (∃s. v = Litv (StrLit s))) ∧
  (type_v tvs ctMap tenvS v Tword8 ∧ ctMap_ok ctMap ⇒ (∃n. v = Litv (Word8 n))) ∧
  (type_v tvs ctMap tenvS v Tword64 ∧ ctMap_ok ctMap ⇒ (∃n. v = Litv (Word64 n))) /\
  (type_v tvs ctMap tenvS v Tdouble /\ ctMap_ok ctMap ==> ∃n. v = Litv (Float64 n)) ∧
  (type_v tvs ctMap tenvS v (Ttup ts) ∧ ctMap_ok ctMap ⇒
   (∃vs. v = Conv NONE vs ∧ LENGTH ts = LENGTH vs)) ∧
  (type_v tvs ctMap tenvS v (Tfn t1 t2) ∧ ctMap_ok ctMap ⇒
   (∃env n e. v = Closure env n e) ∨
   (∃env funs n. v = Recclosure env funs n)) ∧
  (type_v tvs ctMap tenvS v (Tref t1) ∧ ctMap_ok ctMap ∧ type_s ctMap envS tenvS ⇒
   (∃n v2. v = Loc T n ∧ store_lookup n envS = SOME (Refv v2) ∧
           type_v 0 ctMap tenvS v2 t1)) ∧
  (type_v tvs ctMap tenvS v Tword8array ∧ ctMap_ok ctMap ∧ type_s ctMap envS tenvS ⇒
   (∃n ws. v = Loc T n ∧ store_lookup n envS = SOME (W8array ws) ∧
           FLOOKUP tenvS n = SOME W8array_t)) ∧
  (type_v tvs ctMap tenvS v (Tarray t) ∧ ctMap_ok ctMap ∧ type_s ctMap envS tenvS ⇒
   (∃n vs. v = Loc T n ∧ store_lookup n envS = SOME (Varray vs) ∧
           EVERY (\v. type_v 0 ctMap tenvS v t) vs ∧
           FLOOKUP tenvS n = SOME (Varray_t t))) ∧
  (type_v tvs ctMap tenvS v (Tvector t) ∧ ctMap_ok ctMap ⇒
   (?vs. v = Vectorv vs ∧ EVERY (\v. type_v tvs ctMap tenvS v t) vs))
Proof
  strip_tac >>
  rpt (conj_tac) >>
  simp [Once type_v_cases] >>
  fs [prim_type_nums_def, ctMap_ok_def, type_num_defs] >>
  rw [] >>
  imp_res_tac type_funs_Tfn >>
  fs [type_num_defs] >>
  TRY (Cases_on `stamp` >> res_tac >> fs [] >> NO_TAC) >>
  fs [type_s_def]
  >- metis_tac [LIST_REL_LENGTH] >>
  res_tac >>
  Cases_on `v` >>
  fs [type_sv_def]
QED

Theorem has_lists_v_to_list[local]:
  !ctMap tvs tenvS t3.
    ctMap_ok ctMap ∧
    ctMap_has_lists ctMap ∧
    type_v tvs ctMap tenvS v (Tlist t3)
    ⇒
    ?vs. v_to_list v = SOME vs ∧
         EVERY (\v. type_v tvs ctMap tenvS v t3) vs ∧
         (t3 = Tchar ⇒ ?vs. v_to_char_list v = SOME vs) ∧
         (t3 = Tstring ⇒ ∃str. vs_to_string vs = SOME str)
Proof
  measureInduct_on `v_size v` >>
  srw_tac[][] >>
  pop_assum mp_tac >>
  srw_tac[][Once type_v_cases] >>
  full_simp_tac(srw_ss())[] >>
  imp_res_tac type_funs_Tfn >>
  fs []
  >>~- ([`Tlist_num = _`], fs [type_num_defs]) >>
  `?cn pos. stamp = TypeStamp cn list_type_num pos`
    by (
    fs [ctMap_ok_def, ctMap_has_lists_def] >>
    metis_tac [same_type_def, stamp_nchotomy]) >>
  rw [] >>
  qpat_assum `ctMap_has_lists _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [ctMap_has_lists_def]) >>
  `(cn,pos) = («::»,1) ∨ (cn,pos) = («[]»,0)` by metis_tac [NOT_SOME_NONE] >>
  srw_tac[][] >>
  full_simp_tac(srw_ss())[] >>
  srw_tac[][] >>
  fs [EVERY2_THM] >>
  full_simp_tac(srw_ss())[] >>
  srw_tac[][v_to_list_def,v_to_char_list_def,vs_to_string_def] >>
  full_simp_tac(srw_ss())[type_subst_def] >>
  rename1 `type_v _ _ _ v _` >>
  LAST_X_ASSUM (mp_tac o Q.SPEC `v`) >>
  simp [v_size_def] >>
  disch_then drule >>
  simp [] >>
  disch_then drule >>
  fs [flookup_fupdate_list] >>
  rw [] >>
  rw [] >>
  imp_res_tac (SIMP_RULE (srw_ss()) [] prim_canonical_values_thm) >>
  rw [v_to_char_list_def, vs_to_string_def]
QED

Theorem ctor_canonical_values_thm:
  (type_v tvs ctMap tenvS v Tbool ∧ ctMap_ok ctMap ∧ ctMap_has_bools ctMap ⇒
   (∃b. v = Boolv b)) /\
  (type_v tvs ctMap tenvS v (Tlist t) ∧ ctMap_ok ctMap ∧ ctMap_has_lists ctMap ⇒
   ?vs.
     v_to_list v = SOME vs ∧
     EVERY (\v. type_v tvs ctMap tenvS v t) vs ∧
     (t = Tchar ⇒ ?vs. v_to_char_list v = SOME vs) ∧
     (t = Tstring ⇒ ∃str. vs_to_string vs = SOME str)) ∧
  (type_v tvs ctMap tenvS v (Tapp ts ti) ∧
   ctMap_ok ctMap ∧
   FLOOKUP ctMap stamp = SOME (tvs',ts',ti) ⇒
   (?cn n pos vs. same_type stamp (TypeStamp cn n pos) ∧
     v = Conv (SOME (TypeStamp cn n pos)) vs) ∨
   (?n vs. same_type stamp (ExnStamp n) ∧ v = Conv (SOME (ExnStamp n)) vs))
Proof
  rw []
  >- (
  fs [Once type_v_cases] >>
  full_simp_tac std_ss [ctMap_has_bools_def, Boolv_def, type_num_defs, ctMap_ok_def] >>
  imp_res_tac type_funs_Tfn
  >- (
    `stamp = TypeStamp «True» bool_type_num 1 ∨ stamp = TypeStamp «False» bool_type_num 0`
       by metis_tac [NOT_SOME_NONE, same_type_def, stamp_nchotomy] >>
    var_eq_tac >>
    rpt (qpat_x_assum `LIST_REL _ _ _` mp_tac) >>
    rpt (qpat_x_assum `FLOOKUP _ _ = SOME _` mp_tac) >>
    simp_tac list_ss [] >>
    metis_tac [])
  >- fs [])
  >- metis_tac [has_lists_v_to_list, Tlist_def, Tchar_def, Tstring_def]
  >- (
  fs [Once type_v_cases, ctMap_ok_def, type_num_defs] >>
  rw [] >>
  fs [] >>
  res_tac >>
  fs [] >>
  imp_res_tac type_funs_Tfn >>
  fs [prim_type_nums_def, type_num_defs] >>
  Cases_on `stamp` >>
  fs [same_type_def] >>
  res_tac >>
  fs [] >>
  Cases_on `stamp'` >>
  fs [same_type_def] >>
  res_tac >>
  fs [])
QED

Theorem same_type_refl[local]:
  !t. same_type t t
Proof
  Cases_on `t` >>
  rw [same_type_def]
QED

Theorem eq_same_type[local]:
  (!v1 v2 tvs ctMap cns tenvS t.
     ctMap_ok ctMap ∧
     type_v tvs ctMap tenvS v1 t ∧
     type_v tvs ctMap tenvS v2 t
     ⇒
     do_eq v1 v2 ≠ Eq_type_error) ∧
  (!vs1 vs2 tvs ctMap cns tenvS ts.
     ctMap_ok ctMap ∧
     LIST_REL (type_v tvs ctMap tenvS) vs1 ts ∧
     LIST_REL (type_v tvs ctMap tenvS) vs2 ts
     ⇒
     do_eq_list vs1 vs2 ≠ Eq_type_error)
Proof
  ho_match_mp_tac do_eq_ind >>
  rw [do_eq_def] >>
  TRY (
    (* Solve most non-constructor cases *)
    ONCE_REWRITE_TAC [type_v_cases] >>
    rw [] >>
    CCONTR_TAC >>
    fs [] >>
    imp_res_tac type_funs_Tfn >>
    fs [prim_type_nums_def, lit_same_type_def,ctor_same_type_def, type_num_defs] >>
    NO_TAC) >>
  TRY (
    (* Solve trivial constructor cases *)
    ONCE_REWRITE_TAC [type_v_cases] >>
    CCONTR_TAC >>
    fs [] >>
    rw [] >>
    fs [ctMap_ok_def] >>
    rw [] >>
    imp_res_tac type_funs_Tfn >>
    TRY (fs [prim_type_nums_def, type_num_defs] >> NO_TAC) >>
    Cases_on `stamp` >>
    res_tac >>
    fs [prim_type_nums_def, type_num_defs] >>
    NO_TAC) >>
  TRY (
    (* floating-point value trees *)
    rename1 `Boolv (compress_bool fp)` >>
    fs[Once type_v_cases] >> NO_TAC)
  >- (
  (* Same constructor and type *)
  rpt (qpat_x_assum `type_v _ _ _ _ _` mp_tac) >>
  ONCE_REWRITE_TAC [type_v_cases] >>
  rw [] >>
  fs [] >>
  metis_tac [])
  >- (
  (* Different constructor and type *)
  ONCE_REWRITE_TAC [type_v_cases] >>
  CCONTR_TAC >>
  fs [] >>
  rw [] >>
  fs [ctor_same_type_def] >>
  fs [ctMap_ok_def] >>
  rw [] >>
  metis_tac [prim_type_nums_def, same_type_refl, stamp_nchotomy, MEM,
             Q.prove (`Ttup_num ≠ Texn_num`, rw [type_num_defs])])
  (* Vectors *)
  >- (
  rpt (qpat_x_assum `type_v _ _ _ _ _` mp_tac) >>
  ONCE_REWRITE_TAC [type_v_cases] >>
  srw_tac[][] >>
  full_simp_tac(srw_ss())[combinTheory.o_DEF, EVERY_LIST_REL] >>
  `(\x y. type_v tvs ctMap tenvS x y) = type_v tvs ctMap tenvS` by metis_tac [] >>
  full_simp_tac(srw_ss())[] >>
  metis_tac [])
  >- (FULL_CASE_TAC \\
      full_simp_tac(srw_ss())[bool_case_eq]
      \\ metis_tac[])
QED

Theorem type_env_conv_thm[local]:
  ∀ctMap envC tenvC.
    nsAll2 (type_ctor ctMap) envC tenvC ⇒
    ∀cn tvs ts tn ti.
      (nsLookup tenvC cn = SOME (tvs,ts,ti) ⇒
       ?cn' stamp.
         nsLookup envC cn = SOME (LENGTH ts,stamp) ∧
         FLOOKUP ctMap stamp = SOME (tvs, ts, ti)) ∧
      (nsLookup tenvC cn = NONE ⇒ nsLookup envC cn = NONE)
Proof
  rw []
  >> imp_res_tac nsAll2_nsLookup2
  >> TRY (PairCases_on `v1`)
  >> fs [type_ctor_def] >>
  rw [] >>
  metis_tac [nsAll2_nsLookup_none]
QED

Theorem type_funs_fst[local]:
  !tenv tenvE funs tenv'.
    type_funs tenv tenvE funs tenv'
    ⇒
    MAP FST funs = MAP FST tenv'
Proof
  induct_on `funs` >>
  srw_tac[][] >>
  pop_assum (mp_tac o SIMP_RULE (srw_ss()) [Once type_e_cases]) >>
  srw_tac[][] >>
  srw_tac[][] >>
  metis_tac []
QED

Theorem type_recfun_env_help[local]:
  ∀fn funs funs' ctMap tenv bindings tenvE env tenvS tvs bindings'.
    ALL_DISTINCT (MAP FST funs') ∧
    tenv_ok tenv ∧
    type_all_env ctMap tenvS env (tenv with v := add_tenvE tenvE tenv.v) ∧
    tenv_val_exp_ok tenvE ∧
    num_tvs tenvE = 0 ∧
    (!fn t. (ALOOKUP bindings fn = SOME t) ⇒ (ALOOKUP bindings' fn = SOME t)) ∧
    type_funs tenv (bind_var_list 0 bindings' (bind_tvar tvs tenvE)) funs' bindings' ∧
    type_funs tenv (bind_var_list 0 bindings' (bind_tvar tvs tenvE)) funs bindings
    ⇒
    LIST_REL (λ(x,y) (x',y'). x = x' ∧ (λ(tvs,t). type_v tvs ctMap tenvS y t) y')
             (MAP (λ(fn,n,e). (fn,Recclosure env funs' fn)) funs)
             (MAP (λ(x,t). (x,tvs,t)) bindings)
Proof
  induct_on `funs`
  >> srw_tac[][]
  >> pop_assum mp_tac
  >> simp [Once type_e_cases]
  >> rw []
  >> rw []
  >- (
  simp [Once type_v_cases]
  >> qexists_tac `tenv`
  >> qexists_tac `tenvE`
  >> rw []
  >> fs [type_all_env_def]
  >> simp []
  >> qexists_tac `bindings'`
  >> rw []
  >> imp_res_tac type_funs_fst
  >> fs []
  >> first_x_assum (qspec_then `fn` mp_tac)
  >> rw []
  >> drule ALOOKUP_MEM
  >> rw [MEM_MAP]
  >> metis_tac [FST])
  >- (
  first_x_assum irule
  >> simp []
  >> qexists_tac `bindings'`
  >> qexists_tac `tenv`
  >> qexists_tac `tenvE`
  >> simp []
  >> rw []
  >> fs []
  >> metis_tac [SOME_11, NOT_SOME_NONE])
QED

Theorem type_recfun_env[local]:
  ∀funs ctMap tenvS tvs tenv tenvE env bindings.
    tenv_ok tenv ∧
    type_all_env ctMap tenvS env (tenv with v := add_tenvE tenvE tenv.v) ∧
    tenv_val_exp_ok tenvE ∧
    num_tvs tenvE = 0 ∧
    type_funs tenv (bind_var_list 0 bindings (bind_tvar tvs tenvE)) funs bindings ∧
    ALL_DISTINCT (MAP FST funs)
    ⇒
    LIST_REL (λ(x,y) (x',y'). x = x' ∧ (λ(tvs,t). type_v tvs ctMap tenvS y t) y')
             (MAP (λ(fn,n,e). (fn,Recclosure env funs fn)) funs)
             (MAP (λ(x,t). (x,tvs,t)) bindings)
Proof
  metis_tac [type_recfun_env_help]
QED

val type_v_exn = SIMP_RULE (srw_ss()) [] (Q.prove (
                                           `!tvs cenv senv.
                                             ctMap_has_exns cenv ⇒
                                           type_v tvs cenv senv (Conv (SOME chr_stamp) []) Texn ∧
                                           type_v tvs cenv senv (Conv (SOME subscript_stamp) []) Texn ∧
                                           type_v tvs cenv senv (Conv (SOME bind_stamp) []) Texn ∧
                                           type_v tvs cenv senv (Conv (SOME div_stamp) []) Texn`,
                                                  ONCE_REWRITE_TAC [type_v_cases] >>
                                           srw_tac[][ctMap_has_exns_def] >>
                                           metis_tac [type_v_rules]));

Theorem type_v_Boolv[local]:
  ctMap_has_bools ctMap ⇒ type_v tvs ctMap tenvS (Boolv b) Tbool
Proof
  srw_tac[][Boolv_def] >>
  srw_tac[][Once type_v_cases,LENGTH_NIL] >>
  full_simp_tac(srw_ss())[ctMap_has_bools_def] >>
  srw_tac[][Once type_v_cases]
QED

Theorem remove_lambda_prod[local]:
  (\ (x,y). P x y) = (\xy. P (FST xy) (SND xy))
Proof
  rw [FUN_EQ_THM]
  >> pairarg_tac
  >> rw []
QED

Theorem opapp_type_sound:
  !ctMap tenvS vs ts t.
    ctMap_ok ctMap ∧
    type_op Opapp ts t ∧
    LIST_REL (type_v 0 ctMap tenvS) vs ts
    ⇒
    ?env e tenv tenvE.
      tenv_ok tenv ∧
      tenv_val_exp_ok tenvE ∧
      num_tvs tenvE = 0 ∧
      type_all_env ctMap tenvS env (tenv with v := add_tenvE tenvE tenv.v) ∧
      type_e tenv tenvE e t ∧
      do_opapp vs = SOME (env,e)
Proof
  rw [type_op_cases] >>
  fs [] >>
  rw [] >>
  MAP_EVERY (TRY o drule o SIMP_RULE (srw_ss()) [] o GEN_ALL)
            (CONJUNCTS prim_canonical_values_thm) >>
  rw [do_opapp_def]
  >- (
  rename1 `type_v _ _ _ (Closure env n e) _`
  >> qpat_x_assum `type_v _ _ _ (Closure env n e) _` mp_tac
  >> simp [Once type_v_cases]
  >> rw []
  >> qexists_tac `tenv`
  >> qexists_tac `Bind_name n 0 t2 (bind_tvar 0 tenvE)`
  >> rw []
  >> fs [tenv_ok_def, type_all_env_def, tenv_val_exp_ok_def, bind_tvar_def]
  >> simp [add_tenvE_def]
  >> irule nsAll2_nsBind
  >> simp [])
  >- (
  rename1 `type_v _ _ _ (Recclosure env funs n) _`
  >> qpat_x_assum `type_v _ _ _ (Recclosure env funs n) _` mp_tac
  >> simp [Once type_v_cases]
  >> rw []
  >> imp_res_tac type_funs_find_recfun
  >> fs []
  >> rw []
  >> imp_res_tac (SIMP_RULE (srw_ss()) [Tfn_def] type_recfun_lookup)
  >> fs []
  >> qmatch_assum_abbrev_tac `type_e _ b _ _`
  >> qexists_tac `tenv`
  >> qexists_tac `b`
  >> fs [type_all_env_def]
  >> unabbrev_all_tac
  >> rw [tenv_val_exp_ok_def, add_tenvE_def]
  >- metis_tac [type_v_freevars]
  >- (
    irule tenv_val_exp_ok_bvl_funs
    >> simp []
    >> metis_tac [])
  >- (
    irule nsAll2_nsBind
    >> simp [build_rec_env_merge, nsAppend_to_nsBindList, add_tenvE_bvl]
    >> irule nsAll2_nsBindList
    >> simp []
    >> irule type_recfun_env
    >> simp [type_all_env_def]
    >> metis_tac [])
  >- (
    simp [remove_lambda_prod]
    >> metis_tac []))
QED

Definition store_type_extension_def:
  store_type_extension tenvS1 tenvS2 =
  ?tenvS'. (tenvS2 = FUNION tenvS' tenvS1) ∧
           (!l. (FLOOKUP tenvS' l = NONE) ∨ (FLOOKUP tenvS1 l = NONE))
End

Theorem store_type_extension_weakS:
  !tenvS1 tenvS2.
    store_type_extension tenvS1 tenvS2 ⇒ weakS tenvS2 tenvS1
Proof
  srw_tac[][store_type_extension_def, weakS_def, FLOOKUP_FUNION] >>
  full_simp_tac(srw_ss())[SUBMAP_DEF, FLOOKUP_DEF, FUNION_DEF] >>
  metis_tac []
QED

Theorem store_type_extension_refl:
  !tenvS. store_type_extension tenvS tenvS
Proof
  rw [store_type_extension_def] >>
  qexists_tac `FEMPTY` >>
  rw []
QED

Theorem store_type_extension_trans:
  !s1 s2 s3.
    store_type_extension s1 s2 ∧ store_type_extension s2 s3 ⇒
    store_type_extension s1 s3
Proof
  rw [store_type_extension_def]
  >> qexists_tac `FUNION tenvS'' tenvS'`
  >> rw [FUNION_ASSOC, FLOOKUP_FUNION]
  >> CASE_TAC
  >> rw []
  >> fs [FLOOKUP_FUNION]
  >> first_x_assum (qspec_then `l` mp_tac)
  >> rw []
  >> every_case_tac
  >> fs []
QED

Theorem store_assign_type_sound:
  !ctMap tenvS store sv st l.
    type_s ctMap store tenvS ∧
    FLOOKUP tenvS l = SOME st ∧
    type_sv ctMap tenvS sv st
    ⇒
    ?store'.
      store_assign l sv store = SOME store' ∧
      type_s ctMap store' tenvS
Proof
  rw [store_assign_def, type_s_def, store_v_same_type_def]
  >- (
  first_x_assum (qspec_then `l` mp_tac)
  >> rw [store_lookup_def]
  >> fs [FLOOKUP_DEF])
  >- (
  first_x_assum (qspec_then `l` mp_tac)
  >> fs [store_lookup_def]
  >> every_case_tac
  >> fs []
  >> Cases_on `st`
  >> fs [type_sv_def])
  >- (
  first_x_assum (qspec_then `l'` mp_tac)
  >> rw [store_lookup_def])
  >- (
  fs [store_lookup_def, EL_LUPDATE]
  >> rw []
  >> fs [])
QED

Theorem store_alloc_type_sound:
  !ctMap tenvS store sv st.
    ctMap_ok ctMap ∧
    type_s ctMap store tenvS ∧
    type_sv ctMap tenvS sv st
    ⇒
    ?store' tenvS' n.
      store_type_extension tenvS tenvS' ∧
      store_alloc sv store = (store', n) ∧
      type_s ctMap store' tenvS' ∧
      FLOOKUP tenvS' n = SOME st
Proof
  rw [store_alloc_def]
  >> qexists_tac `tenvS |+ (LENGTH store, st)`
  >> rw [store_type_extension_def, FLOOKUP_UPDATE]
  >- (
  qexists_tac `FEMPTY |+ (LENGTH store, st)`
  >> fs [type_s_def]
  >> rw [FLOOKUP_UPDATE, fmap_eq_flookup, FLOOKUP_FUNION]
  >> rw []
  >> fs [store_lookup_def]
  >> CCONTR_TAC
  >> fs []
  >> `l < l` by metis_tac [option_nchotomy]
  >> fs [])
  >- (
  fs [type_s_def, store_lookup_def, FLOOKUP_UPDATE, GSYM SNOC_APPEND]
  >> rw []
  >> rw [EL_LENGTH_SNOC, EL_SNOC]
  >> irule type_sv_weakening
  >> rw [weakS_def]
  >> qexists_tac `ctMap`
  >> rw [weakCT_refl]
  >> qexists_tac `tenvS`
  >> rw []
  >> CCONTR_TAC
  >> fs [FLOOKUP_DEF]
  >> fs []
  >> res_tac
  >> fs [])
QED

(*
Theorem store_lookup_type_sound:
  !ctMap tenvS store n st.
  type_s ctMap store tenvS ∧
  FLOOKUP tenvS n = SOME st
  ⇒
  ?sv.
    store_lookup n store = SOME sv ∧
    type_sv ctMap tenvS sv st
Proof
 rw [type_s_def]
 >> metis_tac []
QED

*)

Theorem type_v_list_to_v:
  !x xs t.
    type_v n ctMap tenvS x t /\
    v_to_list x = SOME xs ==>
    type_v n ctMap tenvS (list_to_v xs) t
Proof
  recInduct v_to_list_ind \\ rw [Once type_v_cases]
  \\ fs [v_to_list_def, list_to_v_def] \\ rw []
  \\ fs [list_to_v_def]
  \\ FULL_CASE_TAC \\ fs [] \\ rw []
  \\ fs [list_to_v_def]
  \\ qpat_x_assum `type_v _ _ _ _ _` mp_tac
  \\ rw [Once type_v_cases] \\ simp [Once type_v_cases]
QED

Theorem type_v_list_to_v_APPEND:
  !xs ys t.
    ctMap_has_lists ctMap /\
    type_v 0 ctMap tenvS (list_to_v xs) (Tapp [t] Tlist_num) /\
    type_v 0 ctMap tenvS (list_to_v ys) (Tapp [t] Tlist_num)
    ==>
    type_v 0 ctMap tenvS (list_to_v (xs ++ ys)) (Tapp [t] Tlist_num)
Proof
  Induct \\ rw [list_to_v_def]
  \\ ntac 2 (pop_assum mp_tac)
  \\ rw [Once type_v_cases]
  \\ rw [Once type_v_cases]
  \\ rename1 `_ = [t1;t2]`
  \\ `LENGTH ts = LENGTH [t1;t2]` by metis_tac [LENGTH_MAP]
  \\ fs [LENGTH_EQ_NUM_compute] \\ rveq
  \\ fs [] \\ rveq
  \\ imp_res_tac ctMap_has_lists_def \\ fs [] \\ rveq
  \\ ntac 2 (pop_assum kall_tac)
  \\ qpat_x_assum `type_v _ _ _ (_ xs) _` mp_tac
  \\ EVAL_TAC \\ strip_tac
  \\ first_x_assum (qspec_then `ys` mp_tac)
  \\ EVAL_TAC \\ metis_tac [Tlist_num_def]
QED

Theorem do_eq_Boolv:
  do_eq (Boolv b) (Boolv b') = Eq_val (b = b')
Proof
  Cases_on ‘b’ >> Cases_on ‘b'’ >>
  gvs [do_eq_def,Boolv_def,ctor_same_type_def,same_type_def]
QED

Theorem prim_canonical_Boolv_thm:
  (type_v tvs ctMap tenvS v Tbool ∧ ctMap_ok ctMap ∧ ctMap_has_bools ctMap ⇒
  (∃b. v = Boolv b))
Proof
  metis_tac [ctor_canonical_values_thm]
QED

Theorem prim_canonical_Boolv_cases[local]:
  type_v tvs ctMap tenvS v (Tapp [] Tbool_num) ∧
  ctMap_ok ctMap ∧
  ctMap_has_bools ctMap ⇒
  v = Boolv T ∨ v = Boolv F
Proof
  rewrite_tac [GSYM Tbool_def] \\ strip_tac
  \\ drule_all prim_canonical_Boolv_thm
  \\ strip_tac \\ Cases_on ‘b’ \\ gvs []
QED

Theorem op_type_sound:
 !ctMap tenvS vs op ts t store (ffi : 'ffi ffi_state).
   good_ctMap ctMap ∧
   op ≠ Opapp ∧
   op ≠ PtrEq ∧
   type_s ctMap store tenvS ∧
   type_op op ts t ∧
   check_freevars 0 [] t ∧
   LIST_REL (type_v 0 ctMap tenvS) vs (REVERSE ts)
 ⇒
 ?tenvS' store' ffi' r.
   store_type_extension tenvS tenvS' ∧
   type_s ctMap store' tenvS' ∧
   do_app (store,ffi) op (REVERSE vs) = SOME ((store', ffi'), r) ∧
   case r of
   | Rval v => type_v 0 ctMap tenvS' v t
   | Rerr (Rraise v) => type_v 0 ctMap tenvS' v Texn
   | Rerr (Rabort(Rffi_error _)) => T
   | Rerr (Rabort _) => F
Proof
  rw [type_op_cases, good_ctMap_def] >> gvs[] >>
  rpt (
    MAP_EVERY (TRY o drule o SIMP_RULE (srw_ss()) [] o GEN_ALL)
      (CONJUNCTS prim_canonical_values_thm) >>
    qpat_x_assum `type_v _ _ _ _ _` mp_tac) >>
  rw [] >>
  rw [do_opapp_def] >~
  [‘Aw8ScanEq’]
  >- (
    qmatch_goalsub_rename_tac
      `do_app _ Aw8ScanEq [Litv (IntLit start_index); Litv (IntLit end_index); _; _]`
    \\ res_tac \\ gvs []
    \\ qmatch_asmsub_rename_tac `store_lookup _ store = SOME (W8array bytes)`
    \\ qexists_tac `tenvS`
    \\ Cases_on `0 ≤ start_index ∧ start_index ≤ &LENGTH bytes ∧
                 0 ≤ end_index ∧ end_index ≤ &LENGTH bytes`
    \\ simp [store_type_extension_refl,do_app_def,type_v_exn,sub_exn_v_def,
             Once type_v_cases]
  ) >~
  [‘Aw8ScanNeq’]
  >- (
    qmatch_goalsub_rename_tac
      `do_app _ Aw8ScanNeq [Litv (IntLit start_index); Litv (IntLit end_index); _; _]`
    \\ res_tac \\ gvs []
    \\ qmatch_asmsub_rename_tac `store_lookup _ store = SOME (W8array bytes)`
    \\ qexists_tac `tenvS`
    \\ Cases_on `0 ≤ start_index ∧ start_index ≤ &LENGTH bytes ∧
                 0 ≤ end_index ∧ end_index ≤ &LENGTH bytes`
    \\ simp [store_type_extension_refl,do_app_def,type_v_exn,sub_exn_v_def,
             Once type_v_cases]
  ) >~
  [‘StrScanEq’]
  >- (
    qmatch_goalsub_rename_tac
      `do_app _ StrScanEq
        [Litv (IntLit start_index); Litv (IntLit end_index); _; Litv (StrLit text)]`
    \\ qexists_tac `tenvS`
    \\ Cases_on `0 ≤ start_index ∧ start_index ≤ &strlen text ∧
                 0 ≤ end_index ∧ end_index ≤ &strlen text`
    \\ simp [store_type_extension_refl,do_app_def,type_v_exn,sub_exn_v_def,
             Once type_v_cases]
  ) >~
  [‘StrScanNeq’]
  >- (
    qmatch_goalsub_rename_tac
      `do_app _ StrScanNeq
        [Litv (IntLit start_index); Litv (IntLit end_index); _; Litv (StrLit text)]`
    \\ qexists_tac `tenvS`
    \\ Cases_on `0 ≤ start_index ∧ start_index ≤ &strlen text ∧
                 0 ≤ end_index ∧ end_index ≤ &strlen text`
    \\ simp [store_type_extension_refl,do_app_def,type_v_exn,sub_exn_v_def,
             Once type_v_cases]
  ) >~
  [`PolyCompare`]
  >- (
    qmatch_goalsub_rename_tac `do_app _ PolyCompare [left;right]` >>
    `do_compare left right ≠ Cmp_type_error` by
      metis_tac [do_compare_eq_iff,eq_same_type] >>
    Cases_on `do_compare left right` >> gvs [] >>
    qexists_tac `tenvS` >>
    simp [do_app_def,store_type_extension_refl,Once type_v_cases]) >~
  [‘Equality’]
  >- (rw [do_app_cases, PULL_EXISTS] >>
      metis_tac [Tbool_def, type_v_Boolv, store_type_extension_refl,
                 eq_result_nchotomy, eq_same_type]) >~
  [‘Arith a ty’]
  >- (rw [do_app_cases, PULL_EXISTS] >>
      Cases_on ‘ty’ using prim_type_cases >>
      gvs[supported_arith_def, t_of_def] >>
      gvs[LIST_REL_def,LENGTH_EQ_NUM_compute]
      >~ [‘do_arith Not’] >-
       (drule_all prim_canonical_Boolv_cases >> gvs [] >>
        rw [] >> gvs [Boolv_def, do_arith_def, check_type_def] >>
        qexists_tac ‘tenvS’ >>
        simp[store_type_extension_refl, Once type_v_cases] >>
        gvs [ctMap_has_bools_def]) >>
      imp_res_tac prim_canonical_values_thm >> gvs[] >>
      res_tac >> gvs[check_type_def, the_Litv_IntLit_def, the_Litv_Word8_def,
                     the_Litv_Word64_def, do_arith_def] >>
      rw[] >>
      TRY (rename1 ‘divisor = 0’ >> Cases_on ‘divisor = 0’ >> gvs[]
           >- (simp[div_exn_v_def] >> fs[ctMap_has_exns_def])) >>
      qexists_tac ‘tenvS’ >>
      simp[store_type_extension_refl, Once type_v_cases]
      >> simp[div_exn_v_def] >> fs[ctMap_has_exns_def] >>
      gvs[LENGTH_EQ_NUM_compute,CaseEq"bool"] >>
      res_tac \\ rw[check_type_def]) >~
  [‘FromTo ty1 ty2’]
  >- (rw [do_app_cases, PULL_EXISTS] >>
      Cases_on ‘ty1’ using prim_type_cases >>
      Cases_on ‘ty2’ using prim_type_cases >>
      gvs[supported_conversion_def, t_of_def] >>
      imp_res_tac prim_canonical_values_thm >> gvs[] >>
      res_tac >> gvs[check_type_def, do_conversion_def,
          the_Litv_Word8_def, the_Litv_Word64_def,
          the_Litv_IntLit_def, the_Litv_Char_def, the_Litv_Float64_def] >>
      rw[] >>
      TRY (rename1 ‘i < 0 ∨ i > 255’ >> Cases_on ‘i < 0 ∨ i > 255’ >> gvs[]
           >- (simp[chr_exn_v_def] >> fs[ctMap_has_exns_def])) >>
      qexists_tac ‘tenvS’ >>
      simp[store_type_extension_refl, Once type_v_cases] >>
      simp[chr_exn_v_def] >> fs[ctMap_has_exns_def]) >~
  [‘Test’]
  >- (rw [do_app_cases, PULL_EXISTS] >>
      rename [‘do_test test ty x y’] >>
      qsuff_tac ‘∃b. do_test test ty x y = Eq_val b’
      >- (metis_tac [Tbool_def, type_v_Boolv, store_type_extension_refl,
                     eq_result_nchotomy, eq_same_type]) >>
      Cases_on ‘ty’ \\ rpt (Cases_on ‘w’) \\ fs [t_of_def] >>
      imp_res_tac prim_canonical_values_thm >>
      imp_res_tac prim_canonical_Boolv_thm >>
      fs [] \\ res_tac >>
      Cases_on ‘test’ >>
      gvs [do_test_def,check_type_def,do_eq_def,lit_same_type_def,
           dest_Litv_def,supported_test_def,do_eq_Boolv]) >~
  [‘Opassign’]
  >- (res_tac >>
      rw [do_app_cases, PULL_EXISTS] >>
      simp [Once type_v_cases]
      >> qpat_x_assum `type_v _ _ _ (Loc _ _) _` mp_tac
      >> simp [Once type_v_cases]
      >> rw [type_num_defs]
      >> metis_tac [type_sv_def, store_type_extension_refl,
                    store_assign_type_sound]) >~
  [‘Opref’]
  >- (rw [do_app_cases, PULL_EXISTS]
      >> simp [Once type_v_cases]
      >> rename1 `type_v _ _ _ v t`
      >> `type_sv ctMap tenvS (Refv v) (Ref_t t)` by rw [type_sv_def]
      >> drule store_alloc_type_sound
      >> rpt (disch_then drule)
      >> rw []
      >> metis_tac [type_v_freevars]) >~
  [‘Opderef’]
  >- (res_tac
      >> rw [do_app_cases, PULL_EXISTS]
      >> rw []
      >> metis_tac [store_type_extension_refl]) >~
  [‘Aw8alloc’]
  >- (rw [do_app_cases, PULL_EXISTS]
      >> rename1 `type_v _ _ _ (Litv (Word8 w)) _`
      >> rename1 `type_v _ _ _ (Litv (IntLit n)) _`
      >> `type_sv ctMap tenvS (W8array (REPLICATE (Num (ABS n)) w)) W8array_t`
        by rw [type_sv_def]
      >> drule store_alloc_type_sound
      >> rpt (disch_then drule)
      >> rw []
      >> Cases_on `n < 0`
      >> simp [type_v_exn, sub_exn_v_def]
      >- metis_tac [store_type_extension_refl]
      >> simp [Once type_v_cases]
      >> metis_tac [store_type_extension_refl]) >~
  [‘Aw8sub’]
  >- (rw [do_app_cases, PULL_EXISTS] >>
      first_x_assum drule >>
      rw []
      >> Cases_on `n < 0`
      >> rw [PULL_EXISTS, type_v_exn, sub_exn_v_def]
      >- metis_tac[store_type_extension_refl]
      >- (Cases_on `Num (ABS n) ≥ LENGTH ws`
          >> rw []
          >> simp [type_v_exn]
          >> simp [Once type_v_cases]
          >> metis_tac [store_type_extension_refl])) >~
  [‘Aw8length’]
  >- ( (* W8array length *) res_tac >>
       rw [do_app_cases, PULL_EXISTS] >>
       simp [Once type_v_cases]
       >> metis_tac [store_type_extension_refl]) >~
  [‘Aw8update’]
  >- (rw [do_app_cases, PULL_EXISTS] >>
      first_x_assum drule >>
      rw [] >>
      rename1 `type_v _ _ _ (Litv (IntLit z)) _` >>
      rename1 `type_v _ _ _ (Loc _ l) _`
      >> Cases_on `z < 0`
      >> fs [type_v_exn, sub_exn_v_def]
      >- metis_tac [store_type_extension_refl]
      >> rename1 `store_lookup _ _ = SOME (W8array ws)`
      >> Cases_on `Num (ABS z) ≥ LENGTH ws`
      >> rw [type_v_exn]
      >- metis_tac [store_type_extension_refl]
      >> simp [Once type_v_cases]
      >> `type_sv ctMap tenvS (W8array (LUPDATE n (Num (ABS z)) ws)) W8array_t`
        by rw [type_sv_def]
      >> drule store_assign_type_sound
      >> rpt (disch_then drule)
      >> rw []
      >> metis_tac [store_type_extension_refl]) >~
  [‘Aw8subBit’]
  >- (rw [do_app_cases, PULL_EXISTS] >>
      first_x_assum drule >> strip_tac >> gvs [] >>
      Cases_on `0 ≤ n ∧ n < &(8 * LENGTH ws)` >> gvs [] >>
      simp [type_v_exn, sub_exn_v_def] >>
      metis_tac [Tbool_def, type_v_Boolv, store_type_extension_refl]) >~
  [‘Aw8updateBit’]
  >- (rw [do_app_cases, PULL_EXISTS] >>
      first_x_assum drule >> strip_tac >> gvs [] >>
      drule_all prim_canonical_Boolv_cases >> strip_tac >> gvs [] >>
      Cases_on `0 ≤ n ∧ n < &(8 * LENGTH ws)` >> gvs [] >>
      simp [type_v_exn, sub_exn_v_def] >>
      TRY (metis_tac [store_type_extension_refl]) >>
      qmatch_goalsub_abbrev_tac `store_assign _ (W8array ws1)` >>
      `type_sv ctMap tenvS (W8array ws1) W8array_t` by rw [type_sv_def] >>
      drule store_assign_type_sound >>
      rpt (disch_then drule) >>
      rw [] >>
      simp [Once type_v_cases] >>
      metis_tac [store_type_extension_refl]) >~
  [`CopyVecVec`] >- (
    rw [do_app_cases,PULL_EXISTS]
    >> qmatch_goalsub_rename_tac `copy_array (source_values,source_offset) copy_length NONE`
    >> qexists_tac `tenvS`
    >> Cases_on `copy_array (source_values,source_offset) copy_length NONE`
    >> simp [store_type_extension_refl,type_v_exn,sub_exn_v_def]
    >> drule_all (EVERY_copy_array |> Q.INST [`dst` |-> `NONE`]
         |> SIMP_RULE (srw_ss()) [])
    >> strip_tac
    >> simp [Once type_v_cases]
    >> fs [check_freevars_def]) >~
  [`CopyArrVec`] >- (
    res_tac
    >> gvs []
    >> rw [do_app_cases,PULL_EXISTS]
    >> qmatch_goalsub_rename_tac `copy_array (source_values,source_offset) copy_length NONE`
    >> qexists_tac `tenvS`
    >> Cases_on `copy_array (source_values,source_offset) copy_length NONE`
    >> simp [store_type_extension_refl,type_v_exn,sub_exn_v_def]
    >> drule_all (EVERY_copy_array |> Q.INST [`dst` |-> `NONE`]
         |> SIMP_RULE (srw_ss()) [])
    >> strip_tac
    >> simp [Once type_v_cases]
    >> fs [check_freevars_def]) >~
  [`CopyVecArr`] >- (
    res_tac
    >> gvs []
    >> rw [do_app_cases,PULL_EXISTS]
    >> qexists_tac `tenvS`
    >> qmatch_goalsub_rename_tac
         `copy_array (source_values,source_offset) copy_length
            (SOME (target_values,target_offset))`
    >> Cases_on `copy_array (source_values,source_offset) copy_length
         (SOME (target_values,target_offset))`
    >> simp [store_type_extension_refl,type_v_exn,sub_exn_v_def]
    >> qmatch_goalsub_rename_tac `store_assign target_location (Varray copied_values)`
    >> qmatch_asmsub_rename_tac
         `FLOOKUP tenvS target_location = SOME (Varray_t element_type)`
    >> drule_all (EVERY_copy_array
         |> Q.INST [`dst` |-> `SOME (target_values,target_offset)`]
         |> SIMP_RULE (srw_ss()) [])
    >> strip_tac
    >> `type_sv ctMap tenvS (Varray copied_values) (Varray_t element_type)` by
      simp [type_sv_def]
    >> drule_all store_assign_type_sound
    >> disch_then (qx_choose_then `copied_store` strip_assume_tac)
    >> qexists_tac `copied_store`
    >> simp [Once type_v_cases]) >~
  [`CopyArrArr`] >- (
    res_tac
    >> gvs []
    >> rw [do_app_cases,PULL_EXISTS]
    >> qexists_tac `tenvS`
    >> qmatch_goalsub_rename_tac
         `copy_array (source_values,source_offset) copy_length
            (SOME (target_values,target_offset))`
    >> Cases_on `copy_array (source_values,source_offset) copy_length
         (SOME (target_values,target_offset))`
    >> simp [store_type_extension_refl,type_v_exn,sub_exn_v_def]
    >> qmatch_goalsub_rename_tac `store_assign target_location (Varray copied_values)`
    >> qmatch_asmsub_rename_tac
         `FLOOKUP tenvS target_location = SOME (Varray_t element_type)`
    >> drule_all (EVERY_copy_array
         |> Q.INST [`dst` |-> `SOME (target_values,target_offset)`]
         |> SIMP_RULE (srw_ss()) [])
    >> strip_tac
    >> `type_sv ctMap tenvS (Varray copied_values) (Varray_t element_type)` by
      simp [type_sv_def]
    >> drule_all store_assign_type_sound
    >> disch_then (qx_choose_then `copied_store` strip_assume_tac)
    >> qexists_tac `copied_store`
    >> simp [Once type_v_cases]) >~
  [‘CopyStrStr’]
  >- ((* copy string *)
      rw [do_app_cases, PULL_EXISTS] >>
      rename1`copy_array a b c`
      \\ Cases_on`copy_array a b c` \\ simp[]
      \\ simp[type_v_exn, sub_exn_v_def]
      >- metis_tac[store_type_extension_refl]
      \\ simp[Once type_v_cases]
      >- metis_tac[store_type_extension_refl] ) >~
  [‘CopyStrAw8’]
  >- ( (* copy string/array *)
      rw [do_app_cases, PULL_EXISTS] >>
      res_tac >>
      rw [] >>
      rename1`copy_array a b c`
      \\ Cases_on`copy_array a b c` \\ simp[]
      \\ simp[type_v_exn, sub_exn_v_def]
      >- metis_tac[store_type_extension_refl]
      \\ simp[Once type_v_cases]
      >> drule store_assign_type_sound
      >> rpt (disch_then drule)
      >> rw []
      >> metis_tac [store_type_extension_refl, type_sv_def]) >~
  [‘CopyAw8Str’]
  >- ( (* copy array/string *)
      res_tac >>
      rw [do_app_cases, PULL_EXISTS] >>
      rename1`copy_array a b c`
      \\ Cases_on`copy_array a b c` \\ simp[]
      \\ simp[type_v_exn, sub_exn_v_def]
      >- metis_tac [store_type_extension_refl]
      \\ simp[Once type_v_cases]
      >- metis_tac[store_type_extension_refl] ) >~
  [‘CopyAw8Aw8’]
  >- ((* copy array/array *)
      rw [do_app_cases, PULL_EXISTS] >>
      res_tac >>
      rw [] >>
      rename1`copy_array a b c`
      \\ Cases_on`copy_array a b c` \\ simp[]
      \\ simp[type_v_exn, sub_exn_v_def]
      >- metis_tac[store_type_extension_refl]
      \\ simp[Once type_v_cases]
      >> drule store_assign_type_sound
      >> rpt (disch_then drule)
      >> rw []
      >> metis_tac [store_type_extension_refl, type_sv_def]) >~
  [‘Implode’]
  >- (rw [do_app_cases, PULL_EXISTS] >>
      MAP_EVERY (TRY o drule o SIMP_RULE (srw_ss()) [] o GEN_ALL)
                (CONJUNCTS ctor_canonical_values_thm) >>
      rw [] >>
      simp [Once type_v_cases] >>
      metis_tac [store_type_extension_refl]) >~
  [‘Explode’]
  >- ( (* string to list *)
   rw [do_app_cases, PULL_EXISTS] >>
   MAP_EVERY (TRY o drule o SIMP_RULE (srw_ss()) [] o GEN_ALL)
     (CONJUNCTS ctor_canonical_values_thm) >>
   rw [] >>
   goal_assum (first_assum o mp_then Any mp_tac) >>
   simp [store_type_extension_refl] >>
   qspec_tac (`explode s`,`s'`) >> Induct >>
   fs [list_to_v_def,ctMap_has_lists_def,mlstringTheory.explode_def] >>
   once_rewrite_tac [type_v_cases] >> simp [] >>
   simp [type_subst_def,FLOOKUP_UPDATE,FUPDATE_LIST,check_freevars_def] >>
   once_rewrite_tac [type_v_cases] >> simp []) >~
  [‘Strsub’]
  >- ( (* string lookup *)
   rename1 `Strsub` >>
   rw [do_app_cases, PULL_EXISTS] >>
   Cases_on `n < 0`
   >> rw [type_v_exn, sub_exn_v_def]
   >- metis_tac [store_type_extension_refl]
   >> Cases_on `Num (ABS n) ≥ strlen s`
   >> rw [type_v_exn]
   >- metis_tac [store_type_extension_refl]
   >> simp [Once type_v_cases, EVERY_EL]
   >> metis_tac [store_type_extension_refl]) >~
  [‘Strcat’]
  >- ( (* string concat *)
   rename1`Strcat` >>
   rw [do_app_cases, PULL_EXISTS] >>
   simp[Once type_v_cases]
   \\ imp_res_tac has_lists_v_to_list
   \\ rveq \\ fs[]
   \\ metis_tac[store_type_extension_refl] ) >~
  [‘VfromList’]
  >- ( (* list to vector *)
   rename1`VfromList` >>
   rw [do_app_cases, PULL_EXISTS] >>
    MAP_EVERY (TRY o drule o SIMP_RULE (srw_ss()) [] o GEN_ALL)
      (CONJUNCTS ctor_canonical_values_thm) >>
   rw [] >>
   rw [] >>
   simp [Once type_v_cases] >>
   fs [check_freevars_def] >>
   metis_tac [store_type_extension_refl]) >~
  [‘Vsub’]
  >- ( (* vector lookup *)
   rename1 `Vsub` >>
   rw [do_app_cases, PULL_EXISTS]
   >> Cases_on `n < 0`
   >> rw [PULL_EXISTS, type_v_exn, sub_exn_v_def]
   >- metis_tac [store_type_extension_refl]
   >> Cases_on `Num (ABS n) ≥ LENGTH vs` >>
   rw []
   >- (
     rw [type_v_exn, Once type_v_cases] >>
     metis_tac [store_type_extension_refl]) >>
   fs [EVERY_EL]
   >> `Num (ABS n) < LENGTH vs` by decide_tac
   >> metis_tac [store_type_extension_refl]) >~
  [‘Aalloc’]
  >- ( (* Array alloc *)
   rename1 `Aalloc` >>
   rw [do_app_cases, PULL_EXISTS] >>
   rename1 `Tapp [t] Tarray_num` >>
   rename1 `REPLICATE _ v` >>
   `type_sv ctMap tenvS (Varray (REPLICATE (Num (ABS n)) v)) (Varray_t t)`
     by rw [type_sv_def, EVERY_REPLICATE]
   >> drule store_alloc_type_sound
   >> rpt (disch_then drule)
   >> rw []
   >> Cases_on `n < 0`
   >> simp [type_v_exn, sub_exn_v_def]
   >- metis_tac [store_type_extension_refl]
   >> simp [Once type_v_cases]
   >> metis_tac [store_type_extension_refl, type_v_freevars]) >~
  [‘AallocEmpty’]
  >- ( (* Empty array alloc *)
   rename1 `AallocEmpty` >>
   rw [do_app_cases, PULL_EXISTS] >>
   rename1`Tapp [t1] Tarray_num` >>
   `type_sv ctMap tenvS (Varray []) (Varray_t t1)`
     by rw [type_sv_def]
   >> drule store_alloc_type_sound
   >> rpt (disch_then drule)
   >> rw []
   >> simp [Once type_v_cases]
   >> fs [check_freevars_def]
   >> metis_tac [store_type_extension_refl]) >~
  [‘Asub’]
  >- ( (* Array lookup *)
   rename1 `Asub` >>
   rw [do_app_cases, PULL_EXISTS] >>
   res_tac >>
   rw []
   >> Cases_on `n < 0`
   >> rw [PULL_EXISTS, type_v_exn, sub_exn_v_def]
   >- metis_tac [store_type_extension_refl]
   >> rename1 `store_lookup l store = SOME sv`
   >> Cases_on `Num (ABS n) ≥ LENGTH vs` >>
   rw []
   >- (
     rw [type_v_exn, Once type_v_cases] >>
     metis_tac [store_type_extension_refl]) >>
   fs [EVERY_EL]
   >> `Num (ABS n) < LENGTH vs` by decide_tac
   >> metis_tac [store_type_extension_refl]) >~
  [‘Alength’]
  >- ((* Array length *)
   rename1 `Alength` >>
   rw [do_app_cases, PULL_EXISTS] >>
   res_tac >>
   rw [] >>
   rw [Once type_v_cases] >>
   metis_tac [store_type_extension_refl]) >~
  [‘Aupdate’]
  >- ( (* Array update *)
   rename1 `Aupdate` >>
   rw [do_app_cases, PULL_EXISTS] >>
   res_tac >>
   rw [] >>
   Cases_on `n < 0`
   >> fs [type_v_exn, sub_exn_v_def]
   >- metis_tac [store_type_extension_refl]
   >> rename1 `store_lookup _ _ = SOME (Varray vs)`
   >> Cases_on `Num (ABS n) ≥ LENGTH vs`
   >> rw [type_v_exn]
   >- metis_tac [store_type_extension_refl]
   >> qmatch_assum_rename_tac `type_v _ _ _ _ (Tapp [t] Tarray_num)`
   >> `type_sv ctMap tenvS (Varray (LUPDATE x (Num (ABS n)) vs)) (Varray_t t)`
     by (
       rw [type_sv_def]
       >> irule IMP_EVERY_LUPDATE
       >> simp [])
   >> drule store_assign_type_sound
   >> rpt (disch_then drule)
   >> rw []
   >> simp [Once type_v_cases]
   >> metis_tac [store_type_extension_refl]) >~
  [‘FFI’]
  >- ( (* FFI call *)
   rename1`FFI` >>
   rw [do_app_cases, PULL_EXISTS] >>
   res_tac >>
   rw []
   >> reverse TOP_CASE_TAC
   >- metis_tac[store_type_extension_refl]
   >> simp []
   >> `type_sv ctMap tenvS (W8array l) W8array_t` by rw [type_sv_def]
   >> drule store_assign_type_sound
   >> rpt (disch_then drule)
   >> rw [] \\ rw[]
   >> simp [Once type_v_cases]
   >> metis_tac [store_type_extension_refl]) >~
  [‘ListAppend’]
  >- ( (* list append *)
   rw [do_app_cases, PULL_EXISTS] >>
   MAP_EVERY (TRY o drule o SIMP_RULE (srw_ss()) [] o GEN_ALL)
     (CONJUNCTS ctor_canonical_values_thm) >>
   pop_assum mp_tac >>
   MAP_EVERY (TRY o drule o SIMP_RULE (srw_ss()) [] o GEN_ALL)
     (CONJUNCTS ctor_canonical_values_thm) >>
   rw [] >>
   rw [] >>
   qexists_tac `tenvS` >>
   rw [store_type_extension_refl] >>
   metis_tac [type_v_list_to_v_APPEND, type_v_list_to_v]) >>
  res_tac >>
  rw [do_app_cases, PULL_EXISTS] >>
  simp [Once type_v_cases] >>
  qexists_tac `tenvS` >>
  rw [store_type_extension_refl] >>
  simp[Boolv_def, AllCaseEqs(), SF DNF_ss] >>
  gvs[ctMap_has_bools_def]
QED

Theorem build_conv_type_sound:
 !envC cn vs tvs ts ctMap tenvS ts' tn tenvC tvs' tenvE l.
 nsAll2 (type_ctor ctMap) envC tenvC ∧
 do_con_check envC (SOME cn) l ∧
 num_tvs tenvE = 0 ∧
 EVERY (check_freevars (num_tvs (bind_tvar tvs tenvE)) []) ts' ∧
 LENGTH tvs' = LENGTH ts' ∧
 LIST_REL (type_v tvs ctMap tenvS) vs
   (REVERSE (MAP (type_subst (alist_to_fmap (ZIP (tvs',ts')))) ts)) ∧
 nsLookup tenvC cn = SOME (tvs',ts,tn)
 ⇒
 ?v.
   build_conv envC (SOME cn) (REVERSE vs) = SOME v ∧
   type_v tvs ctMap tenvS v (Tapp ts' tn)
Proof
 rw []
 >> drule do_con_check_build_conv
 >> disch_then (qspec_then `REVERSE vs` mp_tac)
 >> rw []
 >> qexists_tac `v`
 >> rw []
 >> drule type_env_conv_thm
 >> rw []
 >> fs [build_conv_def]
 >> res_tac
 >> fs []
 >> rw []
 >> simp [Once type_v_cases, GSYM EVERY2_REVERSE1]
 >> simp [GSYM FUNION_alist_to_fmap]
 >> rfs [bind_tvar_def, num_tvs_def]
QED

Theorem same_ctor_and_same_tid:
   !stamp1 stamp2.
    same_ctor stamp1 stamp2 ∧
    same_type stamp1 stamp2
    ⇒
    stamp1 = stamp2
Proof
  rw [] >>
  Cases_on `stamp1` >>
  Cases_on `stamp2` >>
  fs [same_ctor_def, same_type_def]
QED

val pat_sound_tac =
 CCONTR_TAC >>
 full_simp_tac(srw_ss())[Once type_v_cases, Once type_p_cases, lit_same_type_def] >>
 srw_tac[][] >>
 imp_res_tac type_funs_Tfn >>
 imp_res_tac nsAll2_nsLookup2 >>
 fs [prim_type_nums_def, type_num_defs, ctMap_ok_def] >>
 TRY (rename1 `type_ctor _ _ v _` >> PairCases_on `v` >> Cases_on `v1`) >>
 fs [type_ctor_def] >>
 TRY (rename1 `FLOOKUP _ stamp = SOME _` >> Cases_on `stamp`) >>
 fs [] >>
 res_tac >>
 rw [] >>
 fs [] >>
 NO_TAC;

Theorem type_p_pat_bindings[local]:
  (∀tvs tenv p t tbinds.
    type_p tvs tenv p t tbinds ⇒ pat_bindings p = MAP FST tbinds) ∧
  (∀tvs tenv ps ts tbinds.
    type_ps tvs tenv ps ts tbinds ⇒ pats_bindings ps = MAP FST tbinds)
Proof
  ho_match_mp_tac type_p_ind >> rw[pat_bindings_def]
QED

Theorem reorder_bindings_sound[local]:
  LIST_REL (λ(x,v) (x',t). x = x' ∧ R v t) binds tbinds' ∧
  PERM tbinds tbinds' ∧ ALL_DISTINCT (MAP FST tbinds) ⇒
  LIST_REL (λ(x,v) (x',t). x = x' ∧ R v t)
    (reorder_bindings (MAP FST tbinds) binds) tbinds
Proof
  rw[] >>
  `∀xs ys. LIST_REL (λ(x,v) (x',t). x = x' ∧ R v t) xs ys ⇒
           MAP FST xs = MAP FST ys` by (
    Induct_on `LIST_REL` >> simp[FORALL_PROD]) >>
  first_x_assum drule >> strip_tac >>
  `ALL_DISTINCT (MAP FST binds)` by metis_tac[PERM_MAP, ALL_DISTINCT_PERM] >>
  simp[reorder_bindings_def, LIST_REL_EL_EQN, EL_MAP] >> rw[] >>
  rename1 `EL n tbinds` >> Cases_on `EL n tbinds` >>
  rename1 `EL n tbinds = (x,t)` >> simp[] >>
  `MEM (x,t) tbinds'` by metis_tac[MEM_PERM, MEM_EL] >>
  gvs[MEM_EL, LIST_REL_EL_EQN] >>
  rename1 `(x,t) = EL m tbinds'` >>
  first_x_assum drule >>
  qpat_x_assum `(x,t) = _` (assume_tac o GSYM) >>
  Cases_on `EL m binds` >> rw[] >> rename1 `EL m binds = (x,v)` >>
  `ALOOKUP binds x = SOME v` by (
    irule ALOOKUP_ALL_DISTINCT_MEM >> simp[MEM_EL] >> metis_tac[]) >>
  simp[]
QED

Theorem pat_type_sound:
  (∀(cenv : env_ctor) st p v bindings tenv ctMap tbindings t new_tbindings tenvS tvs.
   ctMap_ok ctMap ∧
   nsAll2 (type_ctor ctMap) cenv tenv.c ∧
   type_v tvs ctMap tenvS v t ∧
   type_p tvs tenv p t new_tbindings ∧
   type_s ctMap st tenvS ∧
   LIST_REL (λ(x,v) (x',t). x = x' ∧ type_v tvs ctMap tenvS v t) bindings tbindings
   ⇒
   pmatch cenv st p v bindings = No_match ∨
   (?bindings'.
     pmatch cenv st p v bindings = Match bindings' ∧
     LIST_REL (\ (x,v) (x',t). x = x' ∧ type_v tvs ctMap tenvS v t) bindings'
       (new_tbindings ++ tbindings))) ∧
  (∀(cenv : env_ctor) st ps vs bindings tenv ctMap tbindings new_tbindings ts tenvS tvs.
   ctMap_ok ctMap ∧
   nsAll2 (type_ctor ctMap) cenv tenv.c ∧
   LIST_REL (type_v tvs ctMap tenvS) vs ts ∧
   type_ps tvs tenv ps ts new_tbindings ∧
   type_s ctMap st tenvS ∧
   LIST_REL (λ(x,v) (x',t). x = x' ∧ type_v tvs ctMap tenvS v t) bindings tbindings
   ⇒
   pmatch_list cenv st ps vs bindings = No_match ∨
   (?bindings'.
     pmatch_list cenv st ps vs bindings = Match bindings' ∧
     LIST_REL (\ (x,v) (x',t). x = x' ∧ type_v tvs ctMap tenvS v t) bindings'
       (new_tbindings ++ tbindings)))
Proof
 ho_match_mp_tac pmatch_ind
 >> rw [pmatch_def]
 >> TRY (qpat_x_assum `type_p _ _ _ _ _` mp_tac
         >> simp [Once type_p_cases])
 >> rw []
 >> rw [bind_var_list_def]
 >~ [`reorder_bindings _ _`]
 >- (
   first_x_assum drule_all
   >> strip_tac
   >> first_x_assum drule_all
   >> strip_tac
   >> gvs[]
   >> imp_res_tac type_p_pat_bindings
   >> gvs[]
   >> irule LIST_REL_APPEND_suff
   >> simp[]
   >> irule reorder_bindings_sound
   >> simp[]
   >> metis_tac[])
 >~ [`¬PERM _ _`]
 >- (
   CCONTR_TAC
   >> gvs [Once type_p_cases]
   >> imp_res_tac type_p_pat_bindings
   >> metis_tac [PERM_MAP])
 >- pat_sound_tac
 >- (
   qpat_x_assum `type_v _ _ _ _ _` mp_tac
   >> simp [Once type_v_cases]
   >> rw []
   >> drule type_env_conv_thm
   >> rw []
   >> res_tac
   >> fs []
   >> drule type_ps_length
   >> rw []
   >> fs []
   >- (
     first_x_assum irule
     >> simp []
     >> fs [GSYM FUNION_alist_to_fmap]
     >> imp_res_tac same_ctor_and_same_tid >>
     fs [] >>
     metis_tac [])
   >- (fs [same_ctor_def] >> rveq >> imp_res_tac LIST_REL_LENGTH >> fs [])
   >- (
     fs [ctMap_ok_def] >>
     metis_tac []))
 >- (
   qpat_x_assum `type_v _ _ _ _ _` mp_tac
   >> simp [Once type_v_cases]
   >> rw []
   >> first_x_assum irule
   >> simp []
   >> metis_tac [])
 >- (
   simp [Once type_v_cases, Once type_p_cases]
   >> CCONTR_TAC
   >> fs []
   >> rw []
   >> metis_tac [type_ps_length, LIST_REL_LENGTH])
 >- (
   qpat_x_assum `type_v _ _ _ _ _` mp_tac
   >> simp [Once type_v_cases]
   >> rw []
   >> fs [type_s_def]
   >> res_tac
   >> fs []
   >> rw []
   >> Cases_on `v`
   >> fs [type_sv_def, type_num_defs]
   >> first_x_assum irule
   >> simp []
   >> metis_tac [type_v_weakening, weakCT_refl, weakS_refl])
 >- ((* Pas case *)
   first_x_assum drule>>
   rpt(disch_then drule)>>
   simp[PULL_EXISTS,FORALL_PROD]>>
   rpt(disch_then drule)>>
   metis_tac[APPEND_ASSOC,CONS_APPEND])
 >- (
   first_x_assum irule
   >> simp []
   >> metis_tac [])
 >- pat_sound_tac
 >- pat_sound_tac
 >- pat_sound_tac
 >- pat_sound_tac
 >- pat_sound_tac
 >- pat_sound_tac
 >- pat_sound_tac
 >- pat_sound_tac
 >- pat_sound_tac
 >- pat_sound_tac
 >- pat_sound_tac
 >- pat_sound_tac
 >- pat_sound_tac
 >- pat_sound_tac
 >- pat_sound_tac
 >- pat_sound_tac
 >- pat_sound_tac
 >- pat_sound_tac
 >- pat_sound_tac
 >- pat_sound_tac
 >- pat_sound_tac
 >- (
   qpat_x_assum `type_ps _ _ (_::_) _ _` mp_tac
   >> simp [Once type_p_cases]
   >> rw []
   >> first_x_assum drule
   >> rpt (disch_then drule)
   >> Cases_on `pmatch cenv st p v bindings` \\ fs []
   >- (CASE_TAC \\ fs [] \\ metis_tac [])
   >> rw []
   >> rw []
   >> fs []
   >> REWRITE_TAC [GSYM APPEND_ASSOC]
   >> first_x_assum irule
   >> simp []
   >> metis_tac [])
 >- pat_sound_tac
 >- pat_sound_tac
QED

Theorem type_pes_can_pmatch_all[local]:
  type_pes tvs tvs' tenv tenvE pes t1 t2 ∧
  ctMap_ok ctMap ∧
  nsAll2 (type_ctor ctMap) cenv tenv.c ∧
  type_v tvs ctMap tenvS v t1 ∧
  type_s ctMap st tenvS ⇒
  can_pmatch_all cenv st (MAP FST pes) v
Proof
  rw[type_pes_def, can_pmatch_all_EVERY, EVERY_MEM, MEM_MAP] >>
  rename1 `MEM row pes` >> PairCases_on `row` >>
  gvs[RES_FORALL] >> first_x_assum drule >> rw[] >>
  strip_tac >>
  drule (CONJUNCT1 pat_type_sound) >>
  rpt (disch_then drule) >>
  disch_then (qspecl_then [`[]`,`[]`] mp_tac) >> simp[]
QED

Theorem lookup_var_sound:
   !n tvs tenvE targs t ctMap tenvS env tenv.
    lookup_var n (bind_tvar tvs tenvE) tenv = SOME (LENGTH targs, t) ∧
    ctMap_ok ctMap ∧
    tenv_val_exp_ok tenvE ∧
    num_tvs tenvE = 0 ∧
    EVERY (check_freevars tvs []) targs ∧
    type_all_env ctMap tenvS env (tenv with v := add_tenvE tenvE tenv.v)
    ⇒
    ?v. nsLookup env.v n = SOME v ∧ type_v tvs ctMap tenvS v (deBruijn_subst 0 targs t)
Proof
 rw [lookup_var_def, type_all_env_def]
 >> `nsLookup (add_tenvE tenvE tenv.v) n = SOME (LENGTH targs, t)`
   suffices_by (
     rw []
     >> imp_res_tac nsAll2_nsLookup2
     >> fs []
     >> rw []
     >> irule (GEN_ALL type_subst)
     >> simp []
     >> drule type_v_freevars
     >> rw [])
 >> fs [lookup_varE_def]
 >> every_case_tac
 >> fs []
 >- metis_tac [nsLookup_add_tenvE2]
 >- (
   irule nsLookup_add_tenvE1 >> conj_tac
   >- metis_tac []
   >> fs [tenv_val_exp_ok_def]
   >> metis_tac [tveLookup_freevars])
 >- metis_tac [nsLookup_add_tenvE3]
QED

(* TODO: Move *)
Theorem EVERY_REPLICATE:
  EVERY (\x. type_v tvs ctMap tenv x t') vs =
  EVERY (\x. type_v tvs ctMap tenv (FST x) (SND x)) (ZIP (vs, REPLICATE (LENGTH vs) t'))
Proof
  Induct_on `vs` \\ fs[]
QED

Theorem EVERY_LIST_REL:
  EVERY (\ v. type_v n ctMap tenvS v t) vs =
  LIST_REL (type_v n ctMap tenvS) vs (REPLICATE (LENGTH vs) t)
Proof
  EQ_TAC \\ Induct_on `vs` \\ fs[] \\ rpt strip_tac \\ res_tac
QED

Theorem type_all_env_extend:
   type_all_env ctMap tenvS env1 tenv1
    /\ type_all_env ctMap tenvS env2 tenv2
    ==> type_all_env ctMap tenvS (extend_dec_env env1 env2)
        (extend_dec_tenv tenv1 tenv2)
Proof
  fs [type_all_env_def, extend_dec_env_def, extend_dec_tenv_def]
  \\ metis_tac [nsAll2_nsAppend]
QED

Theorem type_ctor_nsAll2_before_open[local]:
   nsAll2 (type_ctor ctMap) envC tenvC ∧
   nsOpen path tenvC = SOME openedT ⇒
   ∃openedE.
     nsOpen path envC = SOME openedE ∧
     nsAll2 (type_ctor ctMap) openedE openedT
Proof
  strip_tac >>
  drule nsAll2_before_nsOpen >>
  disch_then drule >>
  rw [] >>
  qexists_tac `opened1` >>
  rw [] >>
  irule nsAll2_mono >>
  qexists_tac
    `(λid. type_ctor ctMap
       (mk_id (path ++ id_to_mods id) (id_to_n id)))` >>
  conj_tac
  >- (rw [] >>
      PairCases_on `y` >>
      PairCases_on `z` >>
      fs [type_ctor_def])
  >- rw []
QED

Theorem type_v_nsAll2_before_open[local]:
   nsAll2 (λi v (tvs,t). type_v tvs ctMap tenvS v t) envV tenvV ∧
   nsOpen path tenvV = SOME openedT ⇒
   ∃openedE.
     nsOpen path envV = SOME openedE ∧
     nsAll2 (λi v (tvs,t). type_v tvs ctMap tenvS v t) openedE openedT
Proof
  strip_tac >>
  drule nsAll2_before_nsOpen >>
  disch_then drule >>
  rw [] >>
  qexists_tac `opened1` >>
  rw [] >>
  irule nsAll2_mono >>
  qexists_tac
    `(λid. (λi v (tvs,t). type_v tvs ctMap tenvS v t)
       (mk_id (path ++ id_to_mods id) (id_to_n id)))` >>
  rw []
QED

Theorem type_all_env_before_open[local]:
   type_all_env ctMap tenvS env tenv ∧
   open_tenv path tenv = SOME openedT ⇒
   ∃openedE.
     open_dec_env path env = SOME openedE ∧
     type_all_env ctMap tenvS openedE openedT
Proof
  strip_tac >>
  drule open_tenv_success_components >>
  strip_tac >>
  fs [type_all_env_def] >>
  drule type_ctor_nsAll2_before_open >>
  disch_then drule >>
  strip_tac >>
  drule type_v_nsAll2_before_open >>
  disch_then drule >>
  strip_tac >>
  qexists_tac `<|v := openedE'; c := openedE|>` >>
  simp [open_dec_env_def, type_all_env_def]
QED

Theorem nsOpen_add_tenvE[local]:
  ∀tenvE tenvV. nsOpen path (add_tenvE tenvE tenvV) = nsOpen path tenvV
Proof
  Induct >> simp [add_tenvE_def] >>
  rpt gen_tac >>
  first_x_assum (qspec_then `tenvV` mp_tac) >>
  Cases_on `path` >> Cases_on `add_tenvE tenvE tenvV` >>
  simp [namespaceTheory.nsOpen_def, namespaceTheory.nsBind_def,
        namespaceTheory.nsLookupMod_def]
QED

Theorem nsLookup_nsAppend_bind_mask[local]:
  nsLookup (nsAppend opened (nsBind name value base)) id =
  if IS_SOME (nsLookup opened (Short name)) then
    nsLookup (nsAppend opened base) id
  else nsLookup (nsBind name value (nsAppend opened base)) id
Proof
  Cases_on `id` >> Cases_on `opened` >> Cases_on `base` >>
  rw [namespaceTheory.nsLookup_def, namespaceTheory.nsAppend_def,
      namespaceTheory.nsBind_def, ALOOKUP_APPEND] >>
  rename1 `ALOOKUP entries key` >>
  Cases_on `ALOOKUP entries key` >> fs []
QED

Theorem nsLookup_add_tenvE_mask_append[local]:
  ∀tenvE base opened id.
    nsLookup
      (add_tenvE (tveMask (λn. IS_SOME (nsLookup opened (Short n))) tenvE)
        (nsAppend opened base)) id =
    nsLookup (nsAppend opened (add_tenvE tenvE base)) id
Proof
  Induct >> rw [tveMask_def, add_tenvE_def, nsLookup_nsAppend_bind_mask] >>
  Cases_on `id` >> simp [] >>
  rename1 `nsLookup (nsBind name value _) (Short key)` >>
  Cases_on `key = name` >> simp []
QED

Theorem nsLookupMod_add_tenvE_none[local]:
  nsLookupMod (add_tenvE tenvE base) path = NONE ⇔
  nsLookupMod base path = NONE
Proof
  mp_tac (Q.SPECL [`tenvE`, `base`] nsOpen_add_tenvE) >>
  Cases_on `path` >>
  simp [namespaceTheory.nsOpen_def, namespaceTheory.nsLookupMod_def]
QED

Theorem nsAll2_add_tenvE_mask_append[local]:
  nsAll2 R env
    (add_tenvE (tveMask (λn. IS_SOME (nsLookup opened (Short n))) tenvE)
      (nsAppend opened base)) ⇔
  nsAll2 R env (nsAppend opened (add_tenvE tenvE base))
Proof
  simp [namespaceTheory.nsAll2_def, namespaceTheory.nsSub_def,
        nsLookup_add_tenvE_mask_append, nsLookupMod_add_tenvE_none,
        nsLookupMod_nsAppend_none]
QED

Theorem type_all_env_open_mask[local]:
  type_all_env ctMap tenvS env (tenv with v := add_tenvE tenvE tenv.v) ∧
  open_tenv path tenv = SOME openedT ⇒
  ∃openedE.
    open_dec_env path env = SOME openedE ∧
    type_all_env ctMap tenvS (extend_dec_env openedE env)
      ((extend_dec_tenv openedT tenv) with v :=
        add_tenvE (tveMask (λn. IS_SOME (nsLookup openedT.v (Short n))) tenvE)
          (extend_dec_tenv openedT tenv).v)
Proof
  strip_tac >>
  `open_tenv path (tenv with v := add_tenvE tenvE tenv.v) = SOME openedT`
    by fs [open_tenv_def, nsOpen_add_tenvE] >>
  drule_all type_all_env_before_open >> strip_tac >>
  rename1 `open_dec_env path env = SOME runtime_open` >>
  qexists_tac `runtime_open` >> simp [] >>
  simp [type_all_env_def, extend_dec_env_def, extend_dec_tenv_def,
        nsAll2_add_tenvE_mask_append] >>
  fs [type_all_env_def] >>
  conj_tac >> irule nsAll2_nsAppend >> simp []
QED

Theorem pmatch_list_REPLICATE_Pany[local]:
  ∀n vs env.
    pmatch_list envC st (REPLICATE n Pany) vs env =
    if LENGTH vs = n then Match env else Match_type_error
Proof
  Induct >> Cases_on `vs` >> rw [pmatch_def]
QED

Theorem pmatch_ConsA_store[local]:
  pmatch envC st (Pcon (SOME cn) (REPLICATE n Pany)) v [] =
  pmatch envC [] (Pcon (SOME cn) (REPLICATE n Pany)) v []
Proof
  Cases_on `v` >> simp [pmatch_def] >>
  rename1 `Conv stamp_opt vs` >>
  Cases_on `stamp_opt` >> simp [pmatch_def] >>
  simp [pmatch_list_REPLICATE_Pany]
QED

Theorem type_v_t_of_check_type[local]:
  type_v tvs ctMap tenvS v (t_of ty) ∧ ctMap_ok ctMap ∧ ctMap_has_bools ctMap ⇒
  check_type ty v
Proof
  Cases_on `ty` using semanticPrimitivesPropsTheory.prim_type_cases >>
  PURE_REWRITE_TAC [t_of_def, check_type_def] >>
  strip_tac >>
  imp_res_tac prim_canonical_values_thm >>
  imp_res_tac ctor_canonical_values_thm >>
  gvs []
QED

Theorem shape_type_sound:
  (∀tvs tenv sa t. type_shape tvs tenv sa t ⇒
     ∀cenv ctMap tenvS st v.
       ctMap_ok ctMap ∧ ctMap_has_bools ctMap ∧ ctMap_has_lists ctMap ∧
       nsAll2 (type_ctor ctMap) cenv tenv.c ∧ type_s ctMap st tenvS ∧
       type_v tvs ctMap tenvS v t ⇒
       check_shape cenv sa v) ∧
  (∀tvs tenv sas ts. type_shapes tvs tenv sas ts ⇒
     ∀cenv ctMap tenvS st vs.
       ctMap_ok ctMap ∧ ctMap_has_bools ctMap ∧ ctMap_has_lists ctMap ∧
       nsAll2 (type_ctor ctMap) cenv tenv.c ∧ type_s ctMap st tenvS ∧
       LIST_REL (type_v tvs ctMap tenvS) vs ts ⇒
       check_shapes cenv sas vs)
Proof
  ho_match_mp_tac type_shape_ind >>
  rw [type_shape_def, check_shape_def]
  >- metis_tac [type_v_t_of_check_type]
  >- (
    drule (CONJUNCT1 pat_type_sound) >>
    rpt (disch_then drule) >>
    disch_then (qspecl_then [`[]`, `[]`] mp_tac) >>
    rw [] >>
    `pmatch cenv [] (Pcon (SOME cn) (REPLICATE n Pany)) v [] ≠
     Match_type_error`
      by metis_tac [pmatch_ConsA_store, match_result_distinct] >>
    imp_res_tac pmatch_Pcon_con_arity >> gvs [])
  >- (
    `type_v tvs ctMap tenvS v (Ttup ts)` by simp [Ttup_def] >>
    imp_res_tac prim_canonical_values_thm >>
    gvs [] >>
    qpat_x_assum `type_v _ _ _ (Conv NONE _) _` mp_tac >>
    simp [Once type_v_cases] >>
    metis_tac [])
  >- (
    `type_v tvs ctMap tenvS v (Tlist t1)` by simp [Tlist_def] >>
    drule (cj 2 ctor_canonical_values_thm) >>
    rw [] >>
    fs [EVERY_MEM] >>
    metis_tac []) >>
  simp [check_shape_def] >>
  metis_tac []
QED

Theorem exp_type_sound:
  (!(s:'ffi semanticPrimitives$state) env es r s' tenv tenvE ts tvs tenvS.
    evaluate s env es = (s', r) ∧
    tenv_ok tenv ∧
    tenv_val_exp_ok tenvE ∧
    good_ctMap ctMap ∧
    num_tvs tenvE = 0 ∧
    type_all_env ctMap tenvS env (tenv with v := add_tenvE tenvE tenv.v) ∧
    type_s ctMap s.refs tenvS ∧
    (tvs ≠ 0 ⇒ EVERY is_value es) ∧
    type_es tenv (bind_tvar tvs tenvE) es ts
    ⇒
    ∃tenvS'.
      type_s ctMap s'.refs tenvS' ∧
      store_type_extension tenvS tenvS' ∧
      s'.next_type_stamp = s.next_type_stamp ∧
      s'.next_exn_stamp = s.next_exn_stamp ∧
      case r of
         | Rval vs => LIST_REL (type_v tvs ctMap tenvS') vs ts
         | Rerr (Rraise v) => type_v 0 ctMap tenvS' v Texn
         | Rerr (Rabort Rtimeout_error) => T
         | Rerr (Rabort (Rffi_error _)) => T
         | Rerr (Rabort Rtype_error) => F) ∧
 (!(s:'ffi semanticPrimitives$state) env v pes err_v r s' tenv tenvE t1 t2 tvs tenvS.
    evaluate_match s env v pes err_v = (s', r) ∧
    tenv_ok tenv ∧
    tenv_val_exp_ok tenvE ∧
    good_ctMap ctMap ∧
    num_tvs tenvE = 0 ∧
    type_all_env ctMap tenvS env (tenv with v := add_tenvE tenvE tenv.v) ∧
    type_s ctMap s.refs tenvS ∧
    type_v tvs ctMap tenvS v t1 ∧
    type_v 0 ctMap tenvS err_v Texn ∧
    type_pes tvs tvs tenv tenvE pes t1 t2
    ⇒
    ∃tenvS'.
      type_s ctMap s'.refs tenvS' ∧
      store_type_extension tenvS tenvS' ∧
      s'.next_type_stamp = s.next_type_stamp ∧
      s'.next_exn_stamp = s.next_exn_stamp ∧
      case r of
         | Rval vs => type_v tvs ctMap tenvS' (HD vs) t2
         | Rerr (Rraise v) => type_v 0 ctMap tenvS' v Texn
         | Rerr (Rabort Rtimeout_error) => T
         | Rerr (Rabort (Rffi_error _)) => T
         | Rerr (Rabort Rtype_error) => F)
Proof
 ho_match_mp_tac evaluate_ind
 >> simp [evaluate_def, type_es_list_rel, GSYM CONJ_ASSOC, good_ctMap_def]
 >> rw []
 >~ [`type_e _ _ (Open _ _) _`] >- (
   rename1 `type_e tenv (bind_tvar tvs tenvE) (Open path e) result_ty` >>
   qpat_x_assum `type_e _ _ (Open _ _) _` mp_tac >>
   simp [Once type_e_cases] >> strip_tac >>
   rename1 `open_tenv path tenv = SOME typed_open` >>
   drule_all type_all_env_open_mask >> strip_tac >>
   fs [is_value_def, tveMask_bind_tvar] >>
   `tenv_ok (extend_dec_tenv typed_open tenv)`
     by metis_tac [extend_dec_tenv_ok, tenv_ok_open_tenv] >>
   qpat_x_assum `∀env locals ts tvs store. _`
     (qspecl_then
       [`extend_dec_tenv typed_open tenv`,
        `tveMask (λn. IS_SOME (nsLookup typed_open.v (Short n))) tenvE`,
        `[result_ty]`, `tvs`, `tenvS`] mp_tac) >>
   simp [num_tvs_tveMask, tenv_val_exp_ok_tveMask])
 >~ [`type_e _ _ (Assert _ _) _`] >- (
   rename1 `type_e _ _ (Assert e sa) result_ty` >>
   qpat_x_assum `type_e _ _ (Assert _ _) _` mp_tac >>
   simp [Once type_e_cases] >> strip_tac >>
   `tvs = 0` by fs [is_value_def] >>
   gvs [bind_tvar_def] >>
   Cases_on `evaluate s env [e]` >>
   rename1 `evaluate s env [e] = (s1, r1)` >>
   first_x_assum
     (qspecl_then [`r1`, `s1`, `tenv`, `tenvE`, `[result_ty]`, `0`, `tenvS`]
        mp_tac) >>
   simp [] >> strip_tac >>
   Cases_on `r1` >> gvs []
   >- (
     rename1 `evaluate s env [e] = (s1, Rval [result_v])` >>
     `check_shape env.c sa result_v` by (
       drule (CONJUNCT1 shape_type_sound) >>
       disch_then irule >>
       fs [type_all_env_def] >>
       metis_tac []) >>
     gvs [] >>
     metis_tac []) >>
   metis_tac [])
 >- metis_tac [store_type_extension_refl]
 >- (
   split_pair_case_tac
   >> fs []
   >> split_pair_case_tac
   >> fs []
   >> rename1 `evaluate _ _ [e1] = (s1,r1)`
   >> rename1 `evaluate _ _ (e2::es) = (s2,r2)`
   >> Cases_on `r1`
   >> fs []
   >> rw []
   >> first_x_assum drule
   >> rpt (disch_then drule)
   >> simp [PULL_EXISTS]
   >> fs [IMP_CONJ_THM]
   >> rpt (disch_then drule)
   >> rw []
   >> rename1 `store_type_extension _ new_tenvS`
   >> `type_all_env ctMap new_tenvS env (tenv with v := add_tenvE tenvE tenv.v)`
     by metis_tac [store_type_extension_weakS, type_all_env_weakening, weakCT_refl]
   >> first_x_assum drule
   >> rpt (disch_then drule)
   >> simp [PULL_EXISTS, GSYM CONJ_ASSOC]
   >> rpt (disch_then drule)
   >> rw []
   >> Cases_on `r2`
   >> fs []
   >> rw []
   >> metis_tac [store_type_extension_trans, store_type_extension_weakS,
                 weakCT_refl, type_all_env_weakening, type_v_weakening])
 >- (
   rename [`Lit`]
   >> pop_assum mp_tac
   >> simp [Once type_e_cases, Once type_v_cases]
   >> metis_tac [store_type_extension_refl])
 >- (
   rename [`Raise`]
   >> pop_assum mp_tac
   >> simp [Once type_e_cases]
   >> split_pair_case_tac
   >> fs []
   >> rename1 `evaluate _ _ [e1] = (s1,r1)`
   >> rw []
   >> fs [is_value_def]
   >> first_x_assum drule
   >> rpt (disch_then drule)
   >> simp [PULL_EXISTS]
   >> disch_then (qspec_then `0` mp_tac)
   >> simp []
   >> rfs []
   >> disch_then drule
   >> rw []
   >> Cases_on `r1`
   >> fs []
   >> rw []
   >> rw []
   >> metis_tac [])
 >- (
   rename [`Handle`]
   >> pop_assum mp_tac
   >> simp [Once type_e_cases]
   >> split_pair_case_tac
   >> fs []
   >> rename1 `evaluate _ _ [e1] = (s1,r1)`
   >> rw []
   >> fs [is_value_def]
   >> first_x_assum drule
   >> rpt (disch_then drule)
   >> simp [PULL_EXISTS]
   >> disch_then (qspec_then `0` mp_tac)
   >> simp []
   >> rfs []
   >> disch_then drule
   >> rw []
   >> Cases_on `r1`
   >> fs []
   >> rw []
   >> rw []
   >- metis_tac []
   >> reverse (Cases_on `e`)
   >> fs [type_pes_def]
   >> rw []
   >- metis_tac []
   >> rename1`type_v 0 ctMap tenvS' _ _`
   >> `type_all_env ctMap tenvS' env (tenv with v := add_tenvE tenvE tenv.v)`
     by metis_tac [type_all_env_weakening, weakCT_refl, store_type_extension_weakS]
   >> rename [`can_pmatch_all env.c s1.refs (MAP FST pes) a`]
   >> `can_pmatch_all env.c s1.refs (MAP FST pes) a` by
    (fs [can_pmatch_all_EVERY,RES_FORALL,FORALL_PROD,EVERY_MEM,MEM_MAP,PULL_EXISTS]
     >> rpt strip_tac >> res_tac
     >> fs [type_all_env_def]
     >> drule (CONJUNCT1 pat_type_sound)
     >> rpt (disch_then drule)
     >> disch_then (qspecl_then [`[]`,`[]`] assume_tac)
     >> fs [] >> fs [])
   >> fs []
   >> first_x_assum drule
   >> rpt (disch_then drule)
   >> rw []
   >> Cases_on `r`
   >> fs []
   >> rw []
   >> imp_res_tac evaluate_length
   >> fs [sing_list]
   >> fs [bind_tvar_def]
   >> metis_tac [store_type_extension_trans, type_v_freevars])
 >- (
   rename [`Con`]
   >> qpat_x_assum `type_e _ _ (Con _ _) _` mp_tac
   >> simp [Once type_e_cases]
   >> fs [is_value_def]
   >> split_pair_case_tac
   >> fs []
   >> rename1 `evaluate _ _ _ = (s1, r1)`
   >> fs [EVERY_REVERSE, ETA_THM]
   >> first_x_assum drule
   >> rpt (disch_then drule)
   >> rw [type_es_list_rel, GSYM EVERY2_REVERSE1]
   >> qmatch_assum_abbrev_tac `LIST_REL _ _ types`
   >> first_x_assum (qspec_then `REVERSE types` mp_tac)
   >> simp []
   >> rw []
   >> Cases_on `r1`
   >> fs []
   >> rw []
   >- (
     UNABBREV_ALL_TAC
     >> fs [type_all_env_def]
     >> drule build_conv_type_sound
     >> rpt (disch_then drule)
     >> simp []
     >> rpt (disch_then drule)
     >> simp []
     >> rpt (disch_then drule)
     >> rw []
     >> fs []
     >> rw []
     >> metis_tac [])
   >- metis_tac []
   >- (
     fs [build_conv_def]
     >> rw []
     >> simp [Once type_v_cases, GSYM EVERY2_REVERSE1]
     >> metis_tac [])
   >- metis_tac [])
 >- (
   CCONTR_TAC
   >> fs []
   >> pop_assum mp_tac
   >> simp [Once type_e_cases]
   >> rw []
   >> CCONTR_TAC
   >> fs []
   >> rw []
   >> fs [do_con_check_def, type_all_env_def]
   >> imp_res_tac type_env_conv_thm
   >> fs []
   >> imp_res_tac type_es_length
   >> fs [])
 >- (
   rename [`Var`]
   >> pop_assum mp_tac
   >> simp [Once type_e_cases]
   >> rw []
   >> drule lookup_var_sound
   >> rpt (disch_then drule)
   >> rw []
   >> fs [is_value_def]
   >> rw []
   >> metis_tac [store_type_extension_refl])
 >- (
   pop_assum mp_tac
   >> simp [Once type_e_cases]
   >> rw []
   >> simp [Once type_v_cases]
   >> fs [is_value_def, num_tvs_def, bind_tvar_def, type_all_env_def]
   >> metis_tac [store_type_extension_refl])
 >- (
   rename [`App`]
   >> pop_assum mp_tac
   >> simp [Once type_e_cases]
   >> split_pair_case_tac
   >> fs []
   >> rename1 `evaluate _ _ _ = (s1,r1)`
   >> rw []
   >> fs [is_value_def, type_es_list_rel]
   >> first_x_assum drule
   >> rpt (disch_then drule)
   >> simp [PULL_EXISTS]
   >> disch_then (qspecl_then [`REVERSE ts`, `0`] mp_tac)
   >> rw [LIST_REL_REVERSE_EQ]
   >> reverse (Cases_on `r1`)
   >> fs []
   >> rw []
   >- (
     rename1 `evaluate _ _ _ = (s1, Rerr err_v)`
     >> Cases_on `err_v`
     >> fs []
     >> rw []
     >> metis_tac [])
   >> Cases_on `op = Opapp`
   >> fs []
   >> rename1 `LIST_REL (type_v 0 _ _) vs _`
   >- (
     drule opapp_type_sound
     >> fs [EVERY2_REVERSE1]
     >> disch_then drule
     >> disch_then drule
     >> rw []
     >> Cases_on `s1.clock = 0`
     >> fs []
     >> rw []
     >- metis_tac []
     >> fs [type_all_env_def]
     >> first_x_assum drule
     >> rpt (disch_then drule)
     >> fs [dec_clock_def, PULL_EXISTS]
     >> rename1 `type_e tenv' tenvE' e t`
     >> rename1 `type_s _ _ tenvS'`
     >> disch_then (qspecl_then [`0`, `t`] mp_tac)
     >> simp [bind_tvar_def]
     >> rw []
     >> metis_tac [store_type_extension_trans])
   >> Cases_on ‘op = ThunkOp ForceThunk’
   >- (
     gvs []
     >> Cases_on ‘ts’ >> fs[type_op_def])
   >> Cases_on ‘op = Eval’
   >- (
     gvs []
     >> Cases_on ‘ts’ >> fs[type_op_def])
   >> Cases_on ‘op = PtrEq’
   >- (
     gvs []
     >> gvs [type_op_cases]
     >> gvs [AllCaseEqs()]
     >> metis_tac [Tbool_def, type_v_Boolv, eq_same_type])
   >> fs [bind_tvar_def]
   >> `good_ctMap ctMap` by simp [good_ctMap_def]
   >> drule op_type_sound
   >> rpt (disch_then drule)
   >> disch_then (qspec_then `s1.ffi` mp_tac)
   >> rw []
   >> rename1 `do_app _ _ _ = SOME ((store1, ffi1), r1)`
   >> Cases_on `r1`
   >> fs []
   >> rw []
   >- metis_tac [store_type_extension_trans]
   >> rename1 `do_app _ _ _ = SOME (_, Rerr err_v)`
   >> Cases_on `err_v`
   >> fs []
   >> rw []
   >> every_case_tac
   >> metis_tac [store_type_extension_trans])
 >- (
   rename [`Log`]
   >> pop_assum mp_tac
   >> simp [Once type_e_cases]
   >> rewrite_tac [METIS_PROVE [] “b ∨ c ⇔ (~b ⇒ c)”]
   >> split_pair_case_tac
   >> fs []
   >> rename1 `evaluate _ _ _ = (s1,r1)`
   >> rw []
   >> rfs [is_value_def, bind_tvar_def]
   >> first_x_assum drule
   >> rpt (disch_then drule)
   >> simp [PULL_EXISTS]
   >> disch_then (qspecl_then [`0`, `Tbool`] mp_tac)
   >> simp []
   >> rw []
   >> Cases_on `r1`
   >> fs []
   >> rw []
   >- (
     MAP_EVERY (TRY o drule o SIMP_RULE (srw_ss()) [] o GEN_ALL)
         (CONJUNCTS ctor_canonical_values_thm) >>
     rw [] >>
     Cases_on `b`
     >> fs [do_log_def]
     >> Cases_on `lop`
     >> fs []
     >> rw []
     >- (
       rename1`type_s _ _ tenvS'` >>
       `type_all_env ctMap tenvS' env (tenv with v := add_tenvE tenvE tenv.v)`
         by metis_tac [type_all_env_weakening, weakCT_refl, store_type_extension_weakS]
       >> first_x_assum drule
       >> rpt (disch_then drule)
       >> fs [PULL_EXISTS]
       >> disch_then (qspecl_then [`0`, `Tbool`] mp_tac)
       >> simp []
       >> rw []
       >> metis_tac [store_type_extension_trans])
     >- metis_tac []
     >- metis_tac []
     >- (
       rename1`type_s _ _ tenvS'` >>
       `type_all_env ctMap tenvS' env (tenv with v := add_tenvE tenvE tenv.v)`
         by metis_tac [type_all_env_weakening, weakCT_refl, store_type_extension_weakS]
       >> first_x_assum drule
       >> rpt (disch_then drule)
       >> fs [PULL_EXISTS]
       >> disch_then (qspecl_then [`0`, `Tbool`] mp_tac)
       >> simp []
       >> rw []
       >> metis_tac [store_type_extension_trans]))
   >- metis_tac [])
 >- (
   rename [`If`]
   >> pop_assum mp_tac
   >> simp [Once type_e_cases]
   >> split_pair_case_tac
   >> fs []
   >> rename1 `evaluate _ _ _ = (s1,r1)`
   >> rw []
   >> rfs [is_value_def, bind_tvar_def]
   >> first_x_assum drule
   >> rpt (disch_then drule)
   >> simp [PULL_EXISTS]
   >> disch_then (qspecl_then [`0`, `Tbool`] mp_tac)
   >> simp []
   >> rw []
   >> Cases_on `r1`
   >> fs []
   >> rw []
   >- (
     MAP_EVERY (TRY o drule o SIMP_RULE (srw_ss()) [] o GEN_ALL)
         (CONJUNCTS ctor_canonical_values_thm) >>
     rw []
     >> rename1`type_s _ _ tenvS'`
     >> Cases_on `b`
     >> fs [do_if_def, Boolv_def]
     >> rw []
     >> `type_all_env ctMap tenvS' env (tenv with v := add_tenvE tenvE tenv.v)`
       by metis_tac [type_all_env_weakening, weakCT_refl, store_type_extension_weakS]
     >> first_x_assum drule
     >> rpt (disch_then drule)
     >> fs [PULL_EXISTS]
     >> disch_then (qspecl_then [`0`] mp_tac)
     >> simp []
     >> rw []
     >> metis_tac [store_type_extension_trans])
   >- metis_tac [])
 >- (
   rename [`Mat`]
   >> pop_assum mp_tac
   >> simp [Once type_e_cases]
   >> split_pair_case_tac
   >> fs []
   >> rename1 `evaluate _ _ [e1] = (s1,r1)`
   >> rw []
   >> fs [is_value_def]
   >> first_x_assum drule
   >> rpt (disch_then drule)
   >> simp [PULL_EXISTS]
   >> disch_then (qspec_then `0` mp_tac)
   >> simp []
   >> rfs []
   >> disch_then drule
   >> rw []
   >> reverse (Cases_on `r1`)
   >> fs []
   >> rw []
   >> rw []
   >- metis_tac []
   >> fs [type_pes_def]
   >> rw []
   >> rename1`type_s _ _ tenvS'`
   >> `type_all_env ctMap tenvS' env (tenv with v := add_tenvE tenvE tenv.v)`
     by metis_tac [type_all_env_weakening, weakCT_refl, store_type_extension_weakS]
   >> rename [`can_pmatch_all env.c s1.refs (MAP FST pes) x`]
   >> `can_pmatch_all env.c s1.refs (MAP FST pes) x` by
    (fs [can_pmatch_all_EVERY,RES_FORALL,FORALL_PROD,EVERY_MEM,MEM_MAP,PULL_EXISTS]
     >> rpt strip_tac >> res_tac
     >> fs [type_all_env_def]
     >> drule (CONJUNCT1 pat_type_sound)
     >> rpt (disch_then drule)
     >> disch_then (qspecl_then [`[]`,`[]`] assume_tac)
     >> fs [] >> fs [])
   >> fs []
   >> first_x_assum drule
   >> rpt (disch_then drule)
   >> fs [type_v_exn, bind_exn_v_def]
   >> rpt (disch_then drule)
   >> rw []
   >> Cases_on `r`
   >> fs []
   >> rw []
   >> imp_res_tac evaluate_length
   >> fs [sing_list]
   >> fs [bind_tvar_def]
   >> metis_tac [store_type_extension_trans, type_v_freevars])
 >- (
   rename [`Let`]
   >> pop_assum mp_tac
   >> simp [Once type_e_cases]
   >> split_pair_case_tac
   >> fs []
   >> rename1 `evaluate _ _ _ = (s1,r1)`
   >> rw []
   >> rfs [is_value_def, bind_tvar_def]
   >> first_x_assum drule
   >> rpt (disch_then drule)
   >> simp [PULL_EXISTS]
   >> disch_then (qspecl_then [`0`] mp_tac)
   >> simp []
   >> disch_then drule
   >> rw []
   >> Cases_on `r1`
   >> fs []
   >> rw []
   >- (
     rename1 `type_e tenv (opt_bind_name n 0 t1 tenvE) e2 t2` >>
     rename1 `type_s _ _ tenvS'`
     >> qabbrev_tac `env' = nsOptBind n (HD [x]) env.v`
     >> qabbrev_tac `tenv' = opt_bind_name n 0 t1 tenvE`
     >> drule type_v_freevars
     >> rw []
     >> `tenv_val_exp_ok tenv'`
       by (Cases_on `n` >> fs [opt_bind_name_def, tenv_val_exp_ok_def, Abbr `tenv'`] >> NO_TAC)
     >> `type_all_env ctMap tenvS' env (tenv with v := add_tenvE tenvE tenv.v)`
       by metis_tac [type_all_env_weakening, weakCT_refl, store_type_extension_weakS]
     >> first_x_assum drule
     >> rpt (disch_then drule)
     >> simp [PULL_EXISTS]
     >> disch_then (qspecl_then [`0`] mp_tac)
     >> `num_tvs tenv' = 0`
       by (Cases_on `n` >> fs [opt_bind_name_def, Abbr `tenv'`] >> NO_TAC)
     >> simp []
     >> `type_all_env ctMap tenvS' (env with v := env') (tenv with v := add_tenvE tenv' tenv.v)`
       by (
         fs [type_all_env_def, Abbr `env'`, Abbr `tenv'`]
         >> Cases_on `n`
         >> fs [opt_bind_name_def, namespaceTheory.nsOptBind_def, add_tenvE_def]
         >> irule nsAll2_nsBind
         >> simp [])
     >> disch_then drule
     >> rw []
     >> metis_tac [store_type_extension_trans])
   >- metis_tac [])
 >- (
   rename [`Letrec`]
   >> fs []
   >> pop_assum mp_tac
   >> simp [Once type_e_cases]
   >> rw []
   >> fs [PULL_EXISTS, is_value_def]
   >> first_x_assum irule
   >> fs []
   >> qexists_tac `tenv`
   >> qexists_tac `bind_var_list 0 bindings (bind_tvar tvs tenvE)`
   >> simp []
   >> rfs [build_rec_env_merge, bind_tvar_def, tenv_ok_def]
   >> rw []
   >- (
     irule tenv_val_exp_ok_bvl_funs
     >> simp []
     >> metis_tac [])
   >> fs [type_all_env_def]
   >> simp [build_rec_env_merge, nsAppend_to_nsBindList, add_tenvE_bvl]
   >> irule nsAll2_nsBindList
   >> simp []
   >> irule type_recfun_env
   >> simp [type_all_env_def]
   >> fs [fst_triple]
   >> metis_tac [tenv_ok_def])
 >- (
   CCONTR_TAC
   >> fs []
   >> rw []
   >> pop_assum mp_tac
   >> simp [Once type_e_cases]
   >> rw []
   >> metis_tac [type_funs_distinct])
 >- (
   rename [`Tannot`]
   >> pop_assum mp_tac
   >> simp [Once type_e_cases]
   >> rw []
   >> rfs [is_value_def, bind_tvar_def]
   >> fs [PULL_EXISTS]
   >> first_x_assum irule
   >> rw []
   >> metis_tac [store_type_extension_refl])
 >- (
   rename [`Lannot`]
   >> pop_assum mp_tac
   >> simp [Once type_e_cases]
   >> rw []
   >> rfs [is_value_def, bind_tvar_def]
   >> fs [PULL_EXISTS]
   >> first_x_assum irule
   >> rw []
   >> metis_tac [store_type_extension_refl])
 >- metis_tac [store_type_extension_refl]
 >- (
   fs [type_pes_cons]
   >> `nsAll2 (type_ctor ctMap) env.c tenv.c` by fs [type_all_env_def]
   >> qspecl_then [`env.c`, `s.refs`, `p`, `v`, `[]`, `tenv`, `ctMap`, `[]`, `t1`,
                   `bindings`, `tenvS`, `tvs`] mp_tac (CONJUNCT1 pat_type_sound)
   >> simp []
   >> strip_tac
   >> fs []
   >- (
     first_x_assum irule
     >> simp []
     >> metis_tac [])
   >> rename1 `pmatch _ _ _ _ _ = Match binds`
   >> qabbrev_tac `env1 = env with v := nsAppend (alist_to_ns binds) env.v`
   >> imp_res_tac type_v_freevars
   >> `tenv_val_exp_ok (bind_var_list tvs bindings tenvE)`
     by metis_tac [type_p_bvl]
   >> `type_all_env ctMap tenvS env1
         (tenv with v := add_tenvE (bind_var_list tvs bindings tenvE) tenv.v)`
     by (
       fs [Abbr `env1`, type_all_env_def, nsAppend_to_nsBindList, add_tenvE_bvl]
       >> irule nsAll2_nsBindList
       >> fs [LIST_REL_EL_EQN]
       >> rpt strip_tac
       >> rfs [EL_MAP]
       >> first_x_assum drule
       >> rpt (pairarg_tac >> simp [])
       >> fs []
       >> rfs [EL_MAP])
   >> Cases_on `g`
   >> fs []
   >- (
     first_x_assum (qspecl_then [`tenv`, `bind_var_list tvs bindings tenvE`,
                                 `[t2]`, `0`, `tenvS`] mp_tac)
     >> simp [bind_tvar_def]
     >> rw []
     >> Cases_on `r`
     >> fs []
     >> metis_tac [type_v_weakening, weakCT_refl, weakS_refl])
   >> rename1 `evaluate s env1 [ge]`
   >> Cases_on `evaluate s env1 [ge]`
   >> rename1 `evaluate s env1 [ge] = (s1,guard_res)`
   >> fs []
   >> qpat_x_assum `∀tenv' tenvE' ts tvs' tenvS'. _`
        (qspecl_then [`tenv`, `bind_var_list tvs bindings tenvE`,
                      `[Tapp [] Tbool_num]`, `0`, `tenvS`] mp_tac)
   >> simp [bind_tvar_def]
   >> strip_tac
   >> rename1 `store_type_extension tenvS tenvS1`
   >> reverse (Cases_on `guard_res`)
   >- (gvs [] >> metis_tac [])
   >> gvs []
   >> rename1 `type_v 0 ctMap tenvS1 gv (Tapp [] Tbool_num)`
   >> `weakS tenvS1 tenvS` by metis_tac [store_type_extension_weakS]
   >> drule_all prim_canonical_Boolv_cases
   >> strip_tac
   >> gvs []
   >- ((* the guard is true *)
     first_x_assum (qspecl_then [`tenv`, `bind_var_list tvs bindings tenvE`,
                                 `[t2]`, `0`, `tenvS1`] mp_tac)
     >> simp [bind_tvar_def]
     >> impl_tac
     >- metis_tac [type_all_env_weakening, weakCT_refl]
     >> rw []
     >> Cases_on `r`
     >> fs []
     >> metis_tac [type_v_weakening, weakCT_refl, weakS_refl,
                   store_type_extension_trans])
   >> (* the guard is false: the remaining rows still match without type error *)
   `type_v tvs ctMap tenvS1 v t1 ∧
    type_v 0 ctMap tenvS1 err_v (Tapp [] Texn_num) ∧
    type_all_env ctMap tenvS1 env (tenv with v := add_tenvE tenvE tenv.v)`
     by metis_tac [type_v_weakening, type_all_env_weakening, weakCT_refl]
   >> `can_pmatch_all env.c s1.refs (MAP FST pes) v`
     by metis_tac [type_pes_can_pmatch_all]
   >> fs []
   >> first_x_assum drule_all
   >> metis_tac [store_type_extension_trans])
 >- (
   CCONTR_TAC
   >> fs [type_pes_def, RES_FORALL]
   >> pop_assum (qspec_then `(p,g,e)` mp_tac)
   >> simp [])
QED


val let_tac =
  rw []
  >> qmatch_assum_rename_tac `store_type_extension tenvS bindingStore`
  >> namedCases_on `r1` ["resultValues", "bindingError"]
  >> fs []
  >> rw []
  >- ( (* a value *)
    `type_all_env ctMap bindingStore env tenv`
      by metis_tac [good_ctMap_def, type_all_env_weakening, weakCT_refl, preserves_datatype_signatures_refl, store_type_extension_weakS]
    >> fs [good_ctMap_def, type_all_env_def]
    >> drule (CONJUNCT1 pat_type_sound)
    >> rpt (disch_then drule)
    >> disch_then (qspecl_then [`[]`, `[]`] mp_tac)
    >> rw []
    >- ( (* No match *)
      qexists_tac `ctMap`
      >> qexists_tac `bindingStore`
      >> rw [weakCT_refl, preserves_datatype_signatures_refl, type_v_exn, bind_exn_v_def] >>
      metis_tac [consistent_ctMap_def])
    >- ( (* match *)
      qexists_tac `ctMap`
      >> qexists_tac `bindingStore`
      >> simp [weakCT_refl, preserves_datatype_signatures_refl]
      >> simp [extend_dec_env_def, extend_dec_tenv_def]
      >> fs []
      >> conj_asm1_tac
      >- (
        irule nsAll2_alist_to_ns
        >> fs [tenv_add_tvs_def, EVERY2_MAP, LAMBDA_PROD])
      >> conj_asm1_tac
      >- metis_tac [consistent_ctMap_def]
      >> irule nsAll2_nsAppend
      >> simp []))
  >- ( (* An exception *)
    Cases_on `bindingError`
    >> fs []
    >- (
      qexists_tac `ctMap`
      >> qexists_tac `bindingStore`
      >> fs [weakCT_refl, preserves_datatype_signatures_refl, type_all_env_def, good_ctMap_def]
      >> conj_tac
      >- metis_tac [consistent_ctMap_def]
      >> irule nsAll2_mono
      >> qexists_tac `(λi v (tvs,t). type_v tvs ctMap tenvS v t)`
      >> rw []
      >> pairarg_tac
      >> fs []
      >> metis_tac [weakCT_refl, preserves_datatype_signatures_refl, type_v_weakening, store_type_extension_weakS])
    >- metis_tac [DIFF_EQ_EMPTY, weakCT_refl, preserves_datatype_signatures_refl]);

Theorem build_tdefs_build_tenv[local]:
  !tenvT (tds : type_def) (tids : type_ident list) next (ctMap : ctMap).
    EVERY (λ(_, _, ctors). ALL_DISTINCT (MAP FST ctors)) tds ∧
    LENGTH tds = LENGTH tids ⇒
    nsAll2
      (type_ctor (ctMap |++ REVERSE (type_def_to_ctMap tenvT next tds tids)))
      (build_tdefs next tds : env_ctor)
      (build_ctor_tenv tenvT tds tids)
Proof
  ho_match_mp_tac build_ctor_tenv_ind >>
  rw [build_tdefs_def, build_ctor_tenv_def, type_def_to_ctMap_def] >>
  fs [] >>
  irule nsAll2_nsAppend >>
  rw []
  >- (
    simp [REVERSE_APPEND] >>
    first_x_assum (qspecl_then [`next + 1`, `ctMap |++ MAPi (λpos (cn,ts). (TypeStamp cn next pos,tvs,MAP (type_name_subst tenvT) ts,id)) ctors`] assume_tac) >>
    irule (GEN_ALL nsAll2_mono) >>
    qexists_tac `
      type_ctor
           (ctMap |++
            MAPi
              (λpos (cn,ts).
                 (TypeStamp cn next pos,tvs,MAP (type_name_subst tenvT) ts,
                  id)) ctors |++
            REVERSE (type_def_to_ctMap tenvT (next + 1) tds tids))` >>
    rw [] >>
    rename1 `type_ctor _ _ stamp t` >>
    PairCases_on `stamp` >>
    PairCases_on `t` >>
    fs [type_ctor_def, flookup_fupdate_list, FLOOKUP_FUNION] >>
    every_case_tac >>
    fs [REVERSE_APPEND, ALOOKUP_APPEND] >>
    rw [])
  >> irule nsAll2_alist_to_ns >>
  irule EVERY2_REVERSE >>
  qmatch_goalsub_abbrev_tac `REVERSE (_ ++ REVERSE entries)` >>
  `ALL_DISTINCT (MAP FST entries)` by (
    rw [Abbr `entries`,EL_ALL_DISTINCT_EL_EQ,EL_MAP,EL_MAPi] >>
    rpt (pairarg_tac >> gvs []) >>
    eq_tac >> rw [] >> gvs []) >>
  rw [build_constrs_def,LIST_REL_EL_EQN,EL_MAP,EL_MAPi] >>
  rpt (pairarg_tac >> gvs []) >>
  rw [type_ctor_def,flookup_fupdate_list,REVERSE_APPEND,ALOOKUP_APPEND] >>
  qmatch_asmsub_rename_tac `EL position ctors = (name,types)` >>
  qspecl_then [`entries`,`position`] mp_tac ALOOKUP_ALL_DISTINCT_EL >>
  simp [Abbr `entries`,EL_MAPi] >> strip_tac >>
  simp [alookup_distinct_reverse] >>
  CASE_TAC >> simp [] >>
  drule ALOOKUP_MEM >> strip_tac >>
  drule mem_type_def_to_ctMap >> simp []
QED

Theorem type_sound_invariant_union[local]:
  type_sound_invariant st env ctMap tenvS (tids1 ∪ tids2) tenv
   ⇒
   type_sound_invariant st env ctMap tenvS tids1 tenv
Proof
  rw [type_sound_invariant_def, consistent_ctMap_def] >>
  metis_tac []
QED

Theorem check_ctor_tenv_dups[local]:
  !tenvT tds. check_ctor_tenv tenvT tds ⇒ EVERY check_dup_ctors tds
Proof
  ho_match_mp_tac check_ctor_tenv_ind >>
  rw [check_ctor_tenv_def]
QED

Theorem dopen_type_sound_invariant[local]:
   type_sound_invariant st env ctMap tenvS {} tenv ∧
   open_tenv path tenv = SOME openedT ⇒
   ∃openedE.
     open_dec_env path env = SOME openedE ∧
     type_all_env ctMap tenvS openedE openedT ∧
     type_sound_invariant st (extend_dec_env openedE env)
       ctMap tenvS {} (extend_dec_tenv openedT tenv)
Proof
  strip_tac >>
  `type_all_env ctMap tenvS env tenv`
    by fs [type_sound_invariant_def] >>
  drule type_all_env_before_open >>
  disch_then drule >>
  rw [] >>
  qexists_tac `openedE` >>
  rw [] >>
  fs [type_sound_invariant_def] >>
  metis_tac [extend_dec_tenv_ok, type_all_env_extend,
             tenv_ok_open_tenv]
QED

Theorem type_e_con_check:
 (!tenv tenvE e t.
   type_e tenv tenvE e t ⇒
   ∀envc.
   nsAll2 (type_ctor ctMap) envc tenv.c ⇒
   check_exp_constructors envc e) ∧
 (!tenv tenvE es ts.
   type_es tenv tenvE es ts ⇒
   ∀envc.
   nsAll2 (type_ctor ctMap) envc tenv.c ⇒
   EVERY (check_exp_constructors envc) es) ∧
 (!tenv tenvE funs env.
   type_funs tenv tenvE funs env ⇒
   ∀envc.
   nsAll2 (type_ctor ctMap) envc tenv.c ⇒
   EVERY (λ(f,n,e). check_exp_constructors envc e) funs)
Proof
  ho_match_mp_tac type_e_strongind >>
  rw [check_exp_constructors_def] >> fs []
  >- (
    fs [FORALL_PROD, RES_FORALL,EVERY_MEM,OPTION_ALL_FORALL]>>
    metis_tac[])
  >- (
    imp_res_tac nsAll2_nsLookup2>>
    fs[do_con_check_def]>>
    TOP_CASE_TAC>>rw[]>>
    fs[type_ctor_def]>>
    drule type_es_length>>simp[])
  >- simp[do_con_check_def]
  >- (
    fs [FORALL_PROD, RES_FORALL,EVERY_MEM,OPTION_ALL_FORALL]>>
    metis_tac[])
  >> drule open_tenv_success_components >> strip_tac
  >> drule_all type_ctor_nsAll2_before_open >> strip_tac
  >> simp []
  >> qpat_x_assum `∀envc. _` irule
  >> simp [extend_dec_tenv_def]
  >> irule nsAll2_nsAppend >> simp []
QED

Theorem datatype_allocation_type_sound:
  ALL_DISTINCT type_identities /\
  DISJOINT (set type_identities) (set (Tlist_num :: Tbool_num :: prim_type_nums)) /\
  LENGTH type_identities = LENGTH tds /\
  tenvT = alist_to_ns
    (MAP2 (\(tvs,tn,ctors) ti. (tn,(tvs,Tapp (MAP Tvar tvs) ti)))
      tds type_identities) /\
  check_ctor_tenv (nsAppend tenvT tenv.t) tds /\
  type_sound_invariant (st:'ffi semanticPrimitives$state) env ctMap tenvS
    (set type_identities) tenv
  ==>
  let allocated = FEMPTY |++ REVERSE
        (type_def_to_ctMap (nsAppend tenvT tenv.t) st.next_type_stamp tds type_identities);
      ctMap' = FUNION allocated ctMap;
      env' = <|v := nsEmpty; c := build_tdefs st.next_type_stamp tds|>;
      tenv' = <|v := nsEmpty;
        c := build_ctor_tenv (nsAppend tenvT tenv.t) tds type_identities; t := tenvT|>
  in
    weakCT ctMap' ctMap /\
    FRANGE ((SND o SND) o_f ctMap') DIFF FRANGE ((SND o SND) o_f ctMap)
      SUBSET set type_identities /\
    preserves_datatype_signatures (set type_identities) ctMap ctMap' /\
    (!ti. MEM ti type_identities ==>
      datatype_signature ctMap' ti = datatype_signature allocated ti) /\
    type_all_env ctMap' tenvS env' tenv' /\
    type_sound_invariant (st with next_type_stamp := st.next_type_stamp + LENGTH tds)
      (extend_dec_env env' env) ctMap' tenvS {} (extend_dec_tenv tenv' tenv)
Proof
  strip_tac >>
  `type_d F tenv (Dtype NoLocs tds) (set type_identities)
    <|v := nsEmpty;
      c := build_ctor_tenv (nsAppend tenvT tenv.t) tds type_identities; t := tenvT|>`
    by (
      simp [Once type_d_cases] >>
      qexists_tac `type_identities` >> gvs []) >>
  rveq >>
  drule type_d_tenv_ok >>
  fs [type_sound_invariant_def] >>
  strip_tac >>
  simp [] >>
  qmatch_assum_abbrev_tac `check_ctor_tenv new_tabbrev _` >>
  `!cn1 cn2 tid pos1 pos2.
    FLOOKUP ctMap (TypeStamp cn1 tid pos1) <> NONE ==>
    ALOOKUP (type_def_to_ctMap new_tabbrev st.next_type_stamp tds type_identities)
      (TypeStamp cn2 tid pos2) = NONE` by (
    fs [consistent_ctMap_def] >>
    rw [ALOOKUP_NONE] >>
    `tid < st.next_type_stamp` by metis_tac [FDOM_FLOOKUP, option_nchotomy] >>
    CCONTR_TAC >>
    fs [MEM_MAP] >>
    rename1 `TypeStamp cn2 tid pos2 = FST entry` >>
    PairCases_on `entry` >>
    imp_res_tac mem_type_def_to_ctMap >>
    rfs [] >> rw [] >> decide_tac) >>
  conj_asm1_tac
  >- (
    irule disjoint_env_weakCT >>
    fs [DISJOINT_DEF, EXTENSION, consistent_ctMap_def, FDOM_FUPDATE_LIST, MEM_MAP] >>
    rw [] >> CCONTR_TAC >> fs [FDOM_FUPDATE_LIST] >> rw [] >>
    rename1 `FST entry IN FDOM ctMap` >>
    PairCases_on `entry` >>
    drule mem_type_def_to_ctMap >> rw [] >>
    CCONTR_TAC >> fs [] >> res_tac >> decide_tac) >>
  conj_asm1_tac
  >- (
    rw [SUBSET_DEF, FRANGE_FLOOKUP, FLOOKUP_o_f] >>
    qmatch_asmsub_rename_tac `FLOOKUP (FUNION _ ctMap) stamp` >>
    Cases_on `ALOOKUP (type_def_to_ctMap new_tabbrev st.next_type_stamp tds type_identities) stamp` >>
    gvs [FLOOKUP_FUNION, flookup_fupdate_list] >>
    drule type_def_to_ctMap_mem >> simp []) >>
  conj_asm1_tac
  >- (
    irule type_def_to_ctMap_preserves >>
    fs [weakCT_def]) >>
  conj_tac
  >- (
    rw [] >>
    irule type_def_to_ctMap_new_signature >>
    fs [consistent_ctMap_def]) >>
  conj_asm1_tac
  >- (
    fs [type_all_env_def, GSYM fupdate_list_funion] >>
    irule build_tdefs_build_tenv >> simp [] >>
    drule check_ctor_tenv_dups >>
    simp [check_dup_ctors_thm, EVERY_MEM, FORALL_PROD]) >>
  conj_asm1_tac
  >- (
    fs [good_ctMap_def] >>
    rw []
    >- (
      irule ctMap_ok_merge_imp >> simp [] >>
      conj_tac
      >- (
        irule ctMap_ok_type_defs >> simp [] >>
        fs [tenv_ok_def, extend_dec_tenv_def, Abbr `new_tabbrev`]) >>
      fs [consistent_ctMap_def, DISJOINT_DEF, EXTENSION,
          flookup_fupdate_list, FRANGE_FLOOKUP, FLOOKUP_o_f] >>
      CCONTR_TAC >> fs [] >>
      qmatch_asmsub_rename_tac
        `ALOOKUP (type_def_to_ctMap new_tabbrev _ _ _) new_stamp` >>
      namedCases_on `ALOOKUP (type_def_to_ctMap new_tabbrev st.next_type_stamp tds type_identities) new_stamp`
        ["", "new_entry"] >> gvs [] >>
      drule type_def_to_ctMap_mem >> simp [] >>
      CCONTR_TAC >>
      qpat_x_assum `!x. ~MEM x type_identities \/ _`
        (qspec_then `SND (SND new_entry)` mp_tac) >>
      simp [] >> metis_tac [])
    >- (
      fs [ctMap_has_bools_def] >>
      `!cn pos. ALOOKUP
        (type_def_to_ctMap new_tabbrev st.next_type_stamp tds type_identities)
        (TypeStamp cn bool_type_num pos) = NONE` by (
        rpt gen_tac >>
        qpat_x_assum `!cn1 cn2 tid pos1 pos2. FLOOKUP _ (TypeStamp cn1 tid pos1) <> NONE ==> _`
          (qspecl_then [`«True»`, `cn`, `bool_type_num`, `1`, `pos`] mp_tac) >> simp []) >>
      simp [FLOOKUP_FUNION, flookup_fupdate_list] >>
      qpat_x_assum `∀cn pos. _ ⇒ FLOOKUP ctMap (TypeStamp cn bool_type_num pos) = NONE` ACCEPT_TAC)
    >- (
      fs [ctMap_has_exns_def, weakCT_def] >>
      imp_res_tac FLOOKUP_SUBMAP >> simp [])
    >- (
      fs [ctMap_has_lists_def] >>
      `!cn pos. ALOOKUP
        (type_def_to_ctMap new_tabbrev st.next_type_stamp tds type_identities)
        (TypeStamp cn list_type_num pos) = NONE` by (
        rpt gen_tac >>
        qpat_x_assum `!cn1 cn2 tid pos1 pos2. FLOOKUP _ (TypeStamp cn1 tid pos1) <> NONE ==> _`
          (qspecl_then [`«[]»`, `cn`, `list_type_num`, `0`, `pos`] mp_tac) >> simp []) >>
      simp [FLOOKUP_FUNION, flookup_fupdate_list] >>
      qpat_x_assum `∀cn pos. _ ⇒ FLOOKUP ctMap (TypeStamp cn list_type_num pos) = NONE` ACCEPT_TAC)) >>
  conj_tac
  >- (
    fs [consistent_ctMap_def] >>
    rw [FDOM_FUPDATE_LIST, MEM_MAP]
    >- (
      rename1 `TypeStamp _ _ _ = FST entry` >>
      PairCases_on `entry` >> fs [] >>
      drule mem_type_def_to_ctMap >> simp [] >> strip_tac >> gvs [])
    >- (
      res_tac >> decide_tac)
    >- (
      rename1 `ExnStamp _ = FST entry` >>
      PairCases_on `entry` >> fs [] >>
      drule mem_type_def_to_ctMap >> simp [] >> strip_tac >> gvs [])
    >> res_tac >> decide_tac) >>
  conj_tac
  >- (
    qmatch_goalsub_abbrev_tac `type_all_env extendedMap _ _ _` >>
    `type_all_env extendedMap tenvS env tenv`
      by metis_tac [type_all_env_weakening, weakS_refl] >>
    fs [type_all_env_def, extend_dec_tenv_def, extend_dec_env_def] >>
    rw [] >> irule nsAll2_nsAppend >> simp []) >>
  metis_tac [type_s_weakening, good_ctMap_def]
QED

(* Allocate exactly the declared signatures, then retarget the static
   abbreviation environment without changing value/constructor typing. *)
Theorem datatype_allocation_type_sound_retarget:
  ALL_DISTINCT type_identities /\
  DISJOINT (set type_identities) (set (Tlist_num :: Tbool_num :: prim_type_nums)) /\
  LENGTH type_identities = LENGTH tds /\
  tenvT = alist_to_ns
    (MAP2 (\(tvs,tn,ctors) ti. (tn,(tvs,Tapp (MAP Tvar tvs) ti)))
      tds type_identities) /\
  check_ctor_tenv (nsAppend tenvT tenv.t) tds /\
  type_sound_invariant (st:'ffi semanticPrimitives$state) env ctMap tenvS {} tenv /\
  DISJOINT (set type_identities) (FRANGE ((SND o SND) o_f ctMap)) /\
  tenv_ok target_tenv /\
  target_tenv.c = nsAppend
    (build_ctor_tenv (nsAppend tenvT tenv.t) tds type_identities) tenv.c /\
  target_tenv.v = tenv.v
  ==>
  let allocated = FEMPTY |++ REVERSE
        (type_def_to_ctMap (nsAppend tenvT tenv.t) st.next_type_stamp tds type_identities);
      ctMap' = FUNION allocated ctMap;
      env' = <|v := nsEmpty; c := build_tdefs st.next_type_stamp tds|>;
      tenv' = <|v := nsEmpty;
        c := build_ctor_tenv (nsAppend tenvT tenv.t) tds type_identities; t := tenvT|>
  in
    weakCT ctMap' ctMap /\
    FRANGE ((SND o SND) o_f ctMap') DIFF FRANGE ((SND o SND) o_f ctMap)
      SUBSET set type_identities /\
    preserves_datatype_signatures (set type_identities) ctMap ctMap' /\
    (!ti. MEM ti type_identities ==>
      datatype_signature ctMap' ti = datatype_signature allocated ti) /\
    type_all_env ctMap' tenvS env' tenv' /\
    type_sound_invariant (st with next_type_stamp := st.next_type_stamp + LENGTH tds)
      (extend_dec_env env' env) ctMap' tenvS {} target_tenv
Proof
  strip_tac >>
  drule_all type_sound_invariant_reserve >> strip_tac >>
  drule_all datatype_allocation_type_sound >>
  simp [extend_dec_tenv_def] >> strip_tac >> simp [] >>
  qpat_x_assum `type_sound_invariant (_ with next_type_stamp := _) _ _ _ _ _`
    (mp_then (Pos hd) match_mp_tac type_sound_invariant_retarget) >> simp []
QED

Theorem type_all_env_module:
  type_all_env ctMap tenvS body_env body_tenv ==>
  type_all_env ctMap tenvS
    <|v := nsLift mn body_env.v; c := nsLift mn body_env.c|>
    (tenvLift mn body_tenv)
Proof
  rw [type_all_env_def, tenvLift_def, nsAll2_nsLift] >>
  irule nsAll2_mono >> qexists_tac `type_ctor ctMap` >>
  simp [FORALL_PROD, type_ctor_def]
QED

Theorem decs_type_sound_no_check:
  ∀(st:'ffi semanticPrimitives$state) env ds st' r ctMap tenvS tenv tids tenv'.
   evaluate_decs st env ds = (st',r) ∧
   type_ds F tenv ds tids tenv' ∧
   type_sound_invariant st env ctMap tenvS tids tenv
   ⇒
   ∃ctMap' tenvS'.
     weakCT ctMap' ctMap ∧
     preserves_datatype_signatures tids ctMap ctMap' ∧
     FRANGE ((SND o SND) o_f ctMap') DIFF FRANGE ((SND o SND) o_f ctMap) ⊆ tids ∧
     store_type_extension tenvS tenvS' ∧
     case r of
     | Rval env' =>
       type_all_env ctMap' tenvS' env' tenv' ∧
       type_sound_invariant st' (extend_dec_env env' env)
         ctMap' tenvS' {} (extend_dec_tenv tenv' tenv)
     | Rerr (Rraise err_v) =>
       type_v 0 ctMap' tenvS' err_v Texn ∧
       type_sound_invariant st' env ctMap' tenvS' {} tenv
     | Rerr (Rabort Rtype_error) => F
     | Rerr (Rabort Rtimeout_error) => T
     | Rerr (Rabort(Rffi_error _)) => T
Proof
  ho_match_mp_tac evaluate_decs_ind >>
  rw [evaluate_decs_def] >> rw []
  >- suspend "Nil"
  >- suspend "Cons"
  >- suspend "Let"
  >- suspend "LetInvalid"
  >- suspend "Letrec"
  >- suspend "LetrecInvalid"
  >- suspend "Datatype"
  >- suspend "DatatypeInvalid"
  >- suspend "Abbrev"
  >- suspend "Denv"
  >- suspend "Exception"
  >- suspend "Open"
  >- suspend "Module"
  >- suspend "Local"
QED

Resume decs_type_sound_no_check[Nil]:
  simp [extend_dec_env_def, extend_dec_tenv_def, type_all_env_def]
  >> metis_tac [store_type_extension_refl, weakCT_refl, preserves_datatype_signatures_refl, DIFF_EQ_EMPTY]
QED

Resume decs_type_sound_no_check[Cons]:
  qpat_x_assum `type_ds _ _ (_::_::_) _ _` mp_tac >>
  simp [Once type_d_cases] >>
  rw [] >>
  split_pair_case_tac
  >> fs []
  >> rename1 `evaluate_decs _ _ _ = (st1, r1)`
  >> Cases_on `r1`
  >> fs []
  >- (
    split_pair_case_tac
    >> gvs []
    >> rename1 `evaluate_decs _ (extend_dec_env env1 _) _ = (st2, r2)`
    >> first_x_assum drule
    >> drule type_sound_invariant_union
    >> strip_tac
    >> disch_then drule
    >> rw []
    >> rename1 `weakCT firstMap ctMap`
    >> rename1 `store_type_extension tenvS firstStore`
    >> first_x_assum drule
    >> disch_then (qspecl_then [`firstMap`, `firstStore`] mp_tac)
    >> impl_keep_tac
    >- (
      fs [type_sound_invariant_def, consistent_ctMap_def,
          EXTENSION, SUBSET_DEF, DISJOINT_DEF]
      >> metis_tac [])
    >> rw []
    >> simp [combine_dec_result_def]
    >> rename[`weakCT ctMap1 ctMap`,`weakCT ctMap0 ctMap1`]
    >> qexists_tac `ctMap0`
    >> rename[`store_type_extension tenvS tenvS0`,`store_type_extension tenvS0 tenvS1`]
    >> qexists_tac `tenvS1`
    >> rw []
    >- metis_tac [weakCT_trans]
    >- metis_tac [preserves_datatype_signatures_trans]
    >- (
      fs [SUBSET_DEF, EXTENSION]
      >- metis_tac [])
    >- metis_tac [store_type_extension_trans]
    >> namedCases_on `r2` ["returnedEnv", "declarationError"]
    >> fs []
    >- (
      fs [type_sound_invariant_def, good_ctMap_def, extend_dec_env_def]
      >> fs [extend_dec_tenv_def, extend_dec_env_def]
      >> `type_all_env ctMap0 tenvS1 env1 tenv1`
        by metis_tac [type_all_env_weakening, store_type_extension_weakS]
      >> fs [type_all_env_def]
      >> metis_tac [nsAll2_nsAppend])
    >> (
      Cases_on `declarationError`
      >> fs [type_sound_invariant_def]
      >- metis_tac [type_all_env_weakening, weakCT_trans,
                    store_type_extension_weakS, store_type_extension_trans]))
  >> (
    gvs []
    >> first_x_assum drule
    >> drule type_sound_invariant_union
    >> strip_tac
    >> disch_then drule
    >> rw []
    >> rename1 `weakCT firstMap ctMap`
    >> rename1 `store_type_extension tenvS firstStore`
    >> qexistsl_tac [`firstMap`, `firstStore`]
    >> rw[]
    >> fs [type_sound_invariant_def, consistent_ctMap_def,
           DISJOINT_DEF, EXTENSION, SUBSET_DEF]
    >> metis_tac [preserves_datatype_signatures_mono, SUBSET_UNION])
QED

Resume decs_type_sound_no_check[Let]:
  split_pair_case_tac
  >> fs []
  >> rename1 `evaluate _ _ _ = (st1, r1)`
  >> FREEZE_THEN drule (hd (CONJUNCTS exp_type_sound))
  >> fs [type_sound_invariant_def]
  >> disch_then drule
  >> disch_then (qspec_then `Empty` mp_tac)
  >> simp [tenv_val_exp_ok_def, add_tenvE_def]
  >> rpt (disch_then drule)
  >> simp [type_es_list_rel, PULL_EXISTS]
  >> drule type_d_tenv_ok
  >> fs [Once type_d_cases]
  >> DISCH_TAC
  >- (disch_then drule >> simp [bind_tvar_def] >> let_tac) >>
  disch_then (qspec_then `0` mp_tac) >>
  simp [bind_tvar_def] >> disch_then drule >> let_tac
QED

Resume decs_type_sound_no_check[LetInvalid]:
  fs [Once type_d_cases]
  >> fs [type_sound_invariant_def,type_all_env_def]
  >> metis_tac[type_e_con_check]
QED

Resume decs_type_sound_no_check[Letrec]:
  drule type_d_tenv_ok
  >> fs [Once type_d_cases]
  >> rw []
  >> qexistsl_tac [`ctMap`, `tenvS`]
  >> simp [weakCT_refl, preserves_datatype_signatures_refl, store_type_extension_refl, build_rec_env_merge]
  >> fs [type_sound_invariant_def]
  >> fs [extend_dec_env_def, extend_dec_tenv_def]
  >> reverse conj_asm1_tac
  >- (
    fs [type_all_env_def]
    >> irule nsAll2_nsAppend
    >> simp [])
  >> `type_all_env ctMap tenvS env (tenv with v := add_tenvE Empty tenv.v)`
    by rw [add_tenvE_def]
  >> drule type_recfun_env
  >> rpt (disch_then drule)
  >> simp [tenv_val_exp_ok_def]
  >> disch_then drule
  >> strip_tac
  >> fs [type_all_env_def, fst_triple]
  >> irule nsAll2_alist_to_ns
  >> rfs [EVERY2_MAP, tenv_add_tvs_def]
QED

Resume decs_type_sound_no_check[LetrecInvalid]:
  fs [Once type_d_cases]
  >- metis_tac [type_funs_distinct]
  >> fs [type_sound_invariant_def,type_all_env_def]
  >> metis_tac[type_e_con_check,NOT_EVERY]
QED

Resume decs_type_sound_no_check[Datatype]:
  fs [Once type_d_cases] >> rveq >>
  rename1 `ALL_DISTINCT identities` >>
  qmatch_assum_abbrev_tac `check_ctor_tenv (nsAppend type_abbrev tenv.t) tds` >>
  mp_tac (Q.INST [`type_identities` |-> `identities`, `tenvT` |-> `type_abbrev`]
    datatype_allocation_type_sound) >>
  impl_tac
  >- (unabbrev_all_tac >> simp []) >>
  simp [] >> strip_tac >>
  qexists_tac `FUNION (FEMPTY |++ REVERSE
    (type_def_to_ctMap (nsAppend type_abbrev tenv.t) st.next_type_stamp tds identities)) ctMap` >>
  qexists_tac `tenvS` >> simp [store_type_extension_refl]
QED

Resume decs_type_sound_no_check[DatatypeInvalid]:
  fs [Once type_d_cases] >>
  rw [] >>
  drule check_ctor_tenv_dups >>
  rw []
QED

Resume decs_type_sound_no_check[Abbrev]:
  drule type_d_tenv_ok
  >> fs [Once type_d_cases]
  >> rw [extend_dec_env_def, extend_dec_tenv_def]
  >> qexistsl_tac [`ctMap`, `tenvS`]
  >> rw [weakCT_refl, preserves_datatype_signatures_refl, store_type_extension_refl]
  >> fs [type_sound_invariant_def, type_all_env_def]
QED

Resume decs_type_sound_no_check[Denv]:
  fs [Once type_d_cases]
QED

Resume decs_type_sound_no_check[Exception]:
  drule type_d_tenv_ok
  >> fs [Once type_d_cases]
  >> rpt strip_tac
  >> fs [type_sound_invariant_def]
  >> qexistsl_tac
    [`FUNION (FEMPTY |+ (ExnStamp st.next_exn_stamp,([],MAP (type_name_subst tenv.t) ts, Texn_num))) ctMap`,
     `tenvS`]
  >> simp [store_type_extension_refl]
  >> rfs []
  >> conj_asm1_tac
  >- (
    irule disjoint_env_weakCT
    >> simp []
    >> CCONTR_TAC
    >> fs [consistent_ctMap_def, RES_FORALL]
    >> res_tac
    >> fs []) >>
  conj_tac
  >- simp [FUNION_FUPDATE_1, preserves_datatype_signatures_exn] >>
  conj_asm1_tac
  >- (
    rw [o_f_FUPDATE, o_f_FUNION] >>
    rw [EXTENSION, IN_FRANGE, FUNION_DEF] >>
    CCONTR_TAC >>
    fs [consistent_ctMap_def, good_ctMap_def, ctMap_has_exns_def, FLOOKUP_DEF] >>
    rw []
    >- (
      pop_assum (qspec_then `bind_stamp` mp_tac) >>
      rw []) >>
    pop_assum (qspec_then `k` mp_tac) >>
    rw [] >>
    res_tac >>
    fs [])
  >> conj_asm1_tac
  >- (
    fs [type_all_env_def]
    >> simp [type_ctor_def, FLOOKUP_FUNION, namespaceTheory.id_to_n_def, FLOOKUP_UPDATE])
  >> conj_asm1_tac
  >- (
    fs [good_ctMap_def, ctMap_ok_def] >>
    rw []
    >- (
      irule fevery_funion >>
      rw [FEVERY_FUPDATE, FEVERY_FEMPTY] >>
      simp [EVERY_MAP] >>
      fs [EVERY_MEM] >>
      rw [MEM_MAP] >>
      metis_tac [check_freevars_type_name_subst, tenv_ok_def])
    >- (
      Cases_on `ex = st.next_exn_stamp` >>
      gvs [FLOOKUP_FUNION, FLOOKUP_UPDATE] >> metis_tac [])
    >- (
      fs [FLOOKUP_FUNION, FLOOKUP_UPDATE] >>
      every_case_tac >> fs [] >> metis_tac [])
    >- (
      fs [FUNION_FUPDATE_1, FLOOKUP_UPDATE] >> metis_tac [])
    >- (
      fs [FLOOKUP_FUNION, FLOOKUP_UPDATE] >>
      every_case_tac >>
      fs [same_type_refl] >>
      rw []
      >- (
        Cases_on `stamp1` >>
        fs [] >>
        res_tac >>
        fs [prim_type_nums_def, same_type_def])
      >> (
        Cases_on `stamp2` >>
        fs [] >>
        res_tac >>
        fs [prim_type_nums_def, same_type_def]))
    >- (
      simp [ctMap_has_bools_def, FLOOKUP_FUNION, FLOOKUP_UPDATE] >>
      qpat_x_assum `ctMap_has_bools ctMap`
        (ACCEPT_TAC o SIMP_RULE (srw_ss()) [ctMap_has_bools_def]))
    >- (
      simp [ctMap_has_exns_def, FLOOKUP_FUNION, FLOOKUP_UPDATE] >>
      rw [] >>
      fs [consistent_ctMap_def, ctMap_has_exns_def] >>
      fs [FLOOKUP_DEF, bind_stamp_def, chr_stamp_def, div_stamp_def, subscript_stamp_def] >>
      res_tac >>
      fs [])
    >- (
      simp [ctMap_has_lists_def, FLOOKUP_FUNION, FLOOKUP_UPDATE] >>
      qpat_x_assum `ctMap_has_lists ctMap`
        (ACCEPT_TAC o SIMP_RULE (srw_ss()) [ctMap_has_lists_def])))
  >> conj_tac
  >- (
    fs [consistent_ctMap_def] >>
    rw [] >>
    rw []
    >- metis_tac [] >>
    res_tac >>
    decide_tac)
  >> conj_tac
  >- (
    qmatch_assum_abbrev_tac `weakCT ctMap' _`
    >> `type_all_env ctMap' tenvS env tenv`
      by metis_tac [type_all_env_weakening, weakS_refl]
    >> fs [type_all_env_def, extend_dec_tenv_def, extend_dec_env_def]
    >> irule nsAll2_nsBind
    >> simp [])
  >- metis_tac [type_s_weakening, good_ctMap_def]
QED

Resume decs_type_sound_no_check[Open]:
  fs [Once type_d_cases] >>
  rveq >>
  imp_res_tac dopen_type_sound_invariant >>
  fs [] >>
  rveq >>
  qexistsl_tac [`ctMap`, `tenvS`] >>
  simp [weakCT_refl, preserves_datatype_signatures_refl, store_type_extension_refl]
QED

Resume decs_type_sound_no_check[Module]:
  qpat_x_assum `type_d _ _ (Dmod _ _) _ _` mp_tac >>
  rw [Once type_d_cases] >>
  split_pair_case_tac >>
  fs [] >>
  rename [`evaluate_decs _ _ _ = (st1, r1)`] >>
  Cases_on `r1` >>
  fs [] >>
  rw []
  >- (
    first_x_assum drule >>
    disch_then drule >>
    rw [] >>
    rename [`weakCT ctMap1 _`] >>
    qexists_tac `ctMap1` >>
    rw [] >>
    rename [`store_type_extension _ tenvS1`] >>
    qexists_tac `tenvS1` >>
    rw []
    >- (
      fs [type_all_env_def, tenvLift_def] >>
      irule nsAll2_mono >>
      qexists_tac `type_ctor ctMap1` >>
      rw [] >>
      rename [`type_ctor _ _ arg1 arg2`] >>
      PairCases_on `arg1` >>
      PairCases_on `arg2` >>
      fs [type_ctor_def])
    >> (
      fs [type_sound_invariant_def] >>
      rw []
      >- (
        irule extend_dec_tenv_ok >>
        fs [tenvLift_def, tenv_ok_def, tenv_val_ok_def,
            tenv_ctor_ok_def, tenv_abbrev_ok_def,
            extend_dec_tenv_def] >>
        metis_tac [nsAll_nsAppend_left])
      >> (
        `type_all_env ctMap1 tenvS1 env tenv`
        by metis_tac [type_all_env_weakening, store_type_extension_weakS] >>
        fs [type_all_env_def, extend_dec_env_def, extend_dec_tenv_def] >>
        rw [] >>
        irule nsAll2_nsAppend >>
        rw [tenvLift_def] >>
        irule nsAll2_mono >>
        qexists_tac `type_ctor ctMap1` >>
        rw [] >>
        rename [`type_ctor _ _ arg1 arg2`] >>
        PairCases_on `arg1` >>
        PairCases_on `arg2` >>
        fs [type_ctor_def])))
  >> (
    first_x_assum drule >>
    disch_then drule >>
    rw [])
QED

Resume decs_type_sound_no_check[Local]:
  qpat_x_assum `type_d _ _ (Dlocal _ _) _ _` mp_tac
  >> rw [Once type_d_cases]
  >> Cases_on `evaluate_decs st env ds`
  >> fs []
  >> rename1 `evaluate_decs st _ _ = (st1, r1)`
  >> first_x_assum drule
  >> first_assum (assume_tac o MATCH_MP type_sound_invariant_union)
  >> disch_then drule
  >> Cases_on `r1` >> fs []
  >- (
    rw []
    >> rename1 `evaluate_decs _ (extend_dec_env env1 _) _ = (st2, r2)`
    >> rename1 `weakCT firstMap ctMap`
    >> rename1 `store_type_extension tenvS firstStore`
    >> first_x_assum drule
    >> disch_then (mp_tac o Q.SPECL [`firstMap`, `firstStore`])
    >> impl_keep_tac
    >- (
      fs [type_sound_invariant_def, consistent_ctMap_def,
        boolTheory.FORALL_AND_THM, DISJOINT_DEF, SUBSET_DEF, EXTENSION]
      >> metis_tac []
    )
    >> rpt (ho_match_mp_tac boolTheory.MONO_EXISTS \\ GEN_TAC)
    >> rw []
    >- metis_tac [weakCT_trans]
    >- metis_tac [preserves_datatype_signatures_trans]
    >- (
      fs [SUBSET_DEF, EXTENSION]
      >- metis_tac [])
    >- metis_tac [store_type_extension_trans]
    >- (
      CASE_TAC \\ fs []
      >- (
        fs [type_sound_invariant_def]
        \\ fs (BODY_CONJUNCTS type_d_tenv_ok_helper @ [extend_dec_tenv_ok])
        \\ conj_tac
        >- metis_tac [type_d_tenv_ok_helper, extend_dec_tenv_ok]
        >> match_mp_tac type_all_env_extend
        >> fs []
        >> metis_tac [type_all_env_weakening, weakCT_trans, store_type_extension_weakS]
      )
      >> CASE_TAC >> fs []
      >> fs [type_sound_invariant_def]
      >> metis_tac [type_all_env_weakening, weakCT_trans, store_type_extension_weakS]
    )
  )
  >> (
    gvs []
    >> rpt (ho_match_mp_tac boolTheory.MONO_EXISTS \\ GEN_TAC)
    >> rw []
    >> metis_tac [SUBSET_TRANS, SUBSET_UNION, preserves_datatype_signatures_mono]
  )
QED

Finalise decs_type_sound_no_check;

Theorem decs_type_sound:
  ∀(st:'ffi semanticPrimitives$state) env ds extra_checks st' r ctMap tenvS tenv tids tenv'.
   evaluate_decs st env ds = (st',r) ∧
   type_ds extra_checks tenv ds tids tenv' ∧
   type_sound_invariant st env ctMap tenvS tids tenv
   ⇒
   ∃ctMap' tenvS'.
     weakCT ctMap' ctMap ∧
     preserves_datatype_signatures tids ctMap ctMap' ∧
     FRANGE ((SND o SND) o_f ctMap') DIFF FRANGE ((SND o SND) o_f ctMap) ⊆ tids ∧
     store_type_extension tenvS tenvS' ∧
     case r of
     | Rval env' =>
       type_all_env ctMap' tenvS' env' tenv' ∧
       type_sound_invariant st' (extend_dec_env env' env)
         ctMap' tenvS' {} (extend_dec_tenv tenv' tenv)
     | Rerr (Rraise err_v) =>
       type_v 0 ctMap' tenvS' err_v Texn ∧
       type_sound_invariant st' env ctMap' tenvS' {} tenv
     | Rerr (Rabort Rtype_error) => F
     | Rerr (Rabort (Rffi_error _)) => T
     | Rerr (Rabort Rtimeout_error) => T
Proof
  rw [] >>
  imp_res_tac type_d_check_uniq >>
  imp_res_tac decs_type_sound_no_check >>
  rename1 `weakCT resultMap ctMap` >>
  rename1 `store_type_extension tenvS resultStore` >>
  qexistsl_tac [`resultMap`, `resultStore`] >>
  Cases_on `r` >>
  fs []
QED

Theorem semantics_type_sound:
  ∀(st:'ffi semanticPrimitives$state) env tops r checks ctMap tenvS tenv new_tenv tids.
   semantics_prog st env tops r ∧
   type_ds checks tenv tops tids new_tenv ∧
   type_sound_invariant st env ctMap tenvS tids tenv ⇒
   r ≠ Fail
Proof
 rw []
 >> CCONTR_TAC
 >> fs [semantics_prog_def, semantics_determ_def]
 >> Cases_on `evaluate_prog_with_clock
                (st with <| ptr_eq_oracle := po; eval_oracle := eo |>) env k tops`
 >> fs []
 >> rw []
 >> fs [evaluate_prog_with_clock_def]
 >> pairarg_tac
 >> fs []
 >> rw []
 >> drule decs_type_sound
 >> disch_then drule
 >> simp []
 >> fs [type_sound_invariant_def]
 >> fs [consistent_ctMap_def]
 >> metis_tac []
QED
