(*
  Correctness proof for data_space
*)
Theory data_spaceProof
Ancestors
  data_space dataSem dataProps
Libs
  preamble

val _ = temp_delsimps ["NORMEQ_CONV"]

val _ = temp_bring_to_front_overload"get_vars"{Name="get_vars",Thy="dataSem"};
val _ = temp_bring_to_front_overload"cut_env"{Name="cut_env",Thy="dataSem"};
val _ = temp_bring_to_front_overload"evaluate"{Name="evaluate",Thy="dataSem"};
val _ = temp_bring_to_front_overload"lookup"{Name="lookup",Thy="sptree"};
val _ = temp_bring_to_front_overload"insert"{Name="insert",Thy="sptree"};
val _ = temp_bring_to_front_overload"wf"{Name="wf",Thy="sptree"};

Theorem IMP_sptree_eq[local]:
  wf x /\ wf y /\ (!a. lookup a x = lookup a y) ==> (x = y)
Proof
  METIS_TAC [spt_eq_thm]
QED

Theorem mk_wf_inter[local]:
  !t1 t2. inter t1 t2 = mk_wf (inter t1 t2)
Proof
  full_simp_tac(srw_ss())[]
QED

Theorem get_vars_IMP_LENGTH:
   !xs s l. get_vars xs s = SOME l ==> (LENGTH l = LENGTH xs)
Proof
  Induct \\ fs [get_vars_def] \\ rw [] \\ every_case_tac \\ fs []
  \\ rw [] \\ fs [] \\ res_tac \\ fs []
QED

Theorem locals_ok_trans[local]:
  locals_ok l1 l2 ∧ locals_ok l2 l3 ⇒ locals_ok l1 l3
Proof
  rw [locals_ok_def]
QED

Theorem cut_env_inter[local]:
  cut_env n1 l = SOME e1 ∧ cut_env n2 e1 = SOME e2 ⇒
  cut_env (inter n1 n2) l = SOME e2
Proof
  rw [cut_env_def] \\ gvs [SUBSET_DEF, domain_inter]
  \\ rw [lookup_inter_alt, domain_inter] \\ gvs []
QED

Theorem do_app_space_bump[local]:
  ∀op vs s v s1 e k.
  ¬op_requires_names op ∧ do_app op vs s = Rval (v,s1) ⇒
  do_app op vs (s with <| locals := e; space := k + op_space_req op (LENGTH vs) |>) =
  Rval (v, s1 with <| locals := e; space := k |>)
Proof
  rw [do_app_def, dataLangTheory.op_requires_names_def]
  \\ gvs [do_space_def, consume_space_def, AllCaseEqs()]
  \\ ‘∀t. do_app_aux op vs t = Rval (v,s1) ⇒
          do_app_aux op vs (t with <|locals := e; space := k|>) =
          Rval (v, s1 with <|locals := e; space := k|>)’ by
    (rw []
     \\ ‘t with <|locals := e; space := k|> = (t with locals := e) with space := k’
       by simp [state_component_equality]
     \\ simp [do_app_aux_with_space, do_app_aux_with_locals])
  \\ first_x_assum drule \\ simp []
QED

Theorem evaluate_compile[local]:
  !c s res s2 vars l.
     res <> SOME (Rerr(Rabort Rtype_error)) /\ (evaluate (c,s) = (res,s2)) /\
     locals_ok s.locals l ==>
     ?w. (evaluate (compile c, s with locals := l) =
            (res,if res = NONE \/ (?k vs. res = SOME (Rerr (Rraise (ExitTo k vs))))
                 then s2 with locals := w else s2)) /\
         locals_ok s2.locals w
Proof
  SIMP_TAC std_ss [compile_def]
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
  \\ suspend "Call"
QED

Resume evaluate_compile[Skip]:
  simp [space_def, pMakeSpace_def] \\ drule_all evaluate_locals \\ simp []
QED

Resume evaluate_compile[Move]:
  simp [space_def, pMakeSpace_def] \\ drule_all evaluate_locals \\ simp []
QED

Resume evaluate_compile[Assign]:
  simp [space_def, pMakeSpace_def] \\ drule_all evaluate_locals \\ simp []
QED

Resume evaluate_compile[Tick]:
  simp [space_def, pMakeSpace_def] \\ drule_all evaluate_locals \\ simp []
QED

Resume evaluate_compile[MakeSpace]:
  simp [space_def, pMakeSpace_def, Seq_Skip] \\ drule_all evaluate_locals \\ simp []
QED

Resume evaluate_compile[Raise]:
  simp [space_def, pMakeSpace_def] \\ drule_all evaluate_locals \\ simp []
QED

Resume evaluate_compile[Return]:
  simp [space_def, pMakeSpace_def] \\ drule_all evaluate_locals \\ simp []
QED

Resume evaluate_compile[Seq]:
  qpat_x_assum ‘evaluate (Seq _ _,_) = _’ mp_tac
  \\ simp [evaluate_def]
  \\ Cases_on ‘evaluate (c1,s)’ \\ rename1 ‘evaluate (c1,s) = (r1,t1)’
  \\ Cases_on ‘r1 = SOME (Rerr (Rabort Rtype_error))’ >- simp []
  \\ strip_tac
  \\ sg ‘∃w. evaluate (Seq (pMakeSpace (space c1)) (pMakeSpace (space c2)), s with locals := l) =
          (res,if res = NONE ∨ ∃k vs. res = SOME (Rerr (Rraise (ExitTo k vs)))
               then s2 with locals := w else s2) ∧ locals_ok s2.locals w’
  >- (
    simp [evaluate_def]
    \\ qpat_x_assum ‘∀res s2 l. _ ∧ (r1,t1) = _ ∧ _ ⇒ _’ (qspecl_then [‘r1’,‘t1’,‘l’] mp_tac)
    \\ simp [] \\ strip_tac \\ simp []
    \\ Cases_on ‘r1’ \\ gvs []
    \\ metis_tac [locals_ok_refl])
  \\ Cases_on ‘space c2’
  >- (
    qpat_x_assum ‘evaluate (Seq _ _,_) = _’ mp_tac
    \\ Cases_on ‘c1’ \\ simp [space_def, pMakeSpace_def]
    >~ [‘evaluate (Seq Skip _,_)’] >- (simp [evaluate_def] \\ metis_tac [])
    >~ [‘evaluate (Seq (Seq (MakeSpace _ _) Skip) _,_)’] >- (
      ONCE_REWRITE_TAC [evaluate_def] \\ simp [Seq_Skip] \\ metis_tac [])
    \\ rpt strip_tac \\ qexists_tac ‘w’ \\ simp [])
  \\ PairCases_on ‘y’
  \\ qpat_x_assum ‘evaluate (Seq _ _,_) = _’ mp_tac
  \\ Cases_on ‘c1’ \\ simp [space_def, pMakeSpace_def]
  >~ [‘evaluate (Seq Skip _,_)’] >- (simp [evaluate_def] \\ metis_tac [])
  >~ [‘evaluate (Seq (Seq (MakeSpace _ _) Skip) _,_)’] >- (
    simp [evaluate_def, Seq_Skip]
    \\ Cases_on ‘cut_env s' l’ \\ simp []
    \\ rename1 ‘cut_env s' l = SOME e1’
    \\ Cases_on ‘cut_env y1 e1’ \\ simp [add_space_def]
    \\ rename1 ‘cut_env y1 e1 = SOME e2’
    \\ drule_all cut_env_inter \\ simp []
    \\ rpt strip_tac \\ qexists_tac ‘w’ \\ simp [])
  >~ [‘evaluate (Seq (MakeSpace _ (insert _ () (delete _ _))) (Seq (Move _ _) _),_)’] >- (
    simp [evaluate_def]
    \\ Cases_on ‘get_var n0 l’ \\ simp []
    \\ rename1 ‘get_var n0 l = SOME x’
    \\ simp [set_var_def]
    \\ Cases_on ‘cut_env y1 (insert n x l)’ \\ simp []
    \\ rename1 ‘cut_env y1 (insert n x l) = SOME e2’
    \\ sg ‘∃e3. cut_env (insert n0 () (delete n y1)) l = SOME e3 ∧ lookup n0 e3 = SOME x ∧
           locals_ok e2 (insert n x e3)’
    >- (
      gvs [cut_env_def, SUBSET_DEF, get_var_def, locals_ok_def, lookup_inter_alt,
           lookup_insert, domain_lookup, lookup_delete]
      \\ rw [] \\ gvs []
      \\ metis_tac [])
    \\ gvs []
    \\ simp [get_var_def, add_space_def]
    \\ strip_tac
    \\ qspecl_then [‘y2’, ‘s with <|locals := e2; space := y0|>’] mp_tac evaluate_locals
    \\ simp [] \\ disch_then (qspec_then ‘insert n x e3’ mp_tac) \\ simp []
    \\ strip_tac
    \\ Cases_on ‘res = NONE ∨ ∃k vs. res = SOME (Rerr (Rraise (ExitTo k vs)))’
    \\ gvs []
    \\ metis_tac [locals_ok_trans])
  >~ [‘Seq (Assign _ _ _ nm) _’] >- (
    Cases_on ‘nm’ \\ simp [pMakeSpace_def]
    >- (
      rename1 ‘Assign dest op args NONE’
      \\ simp [evaluate_def, cut_state_opt_def]
      \\ Cases_on ‘op_requires_names op’ \\ simp []
      \\ Cases_on ‘get_vars args l’ \\ simp []
      \\ rename1 ‘get_vars args l = SOME vs’
      \\ Cases_on ‘do_app op vs (s with locals := l)’ \\ simp []
      >- (
        rename1 ‘Rval vr’ \\ PairCases_on ‘vr’ \\ simp [set_var_def]
        \\ drule do_app_const \\ strip_tac \\ simp []
        \\ Cases_on ‘cut_env y1 (insert dest vr0 l)’ \\ simp []
        \\ rename1 ‘cut_env y1 (insert dest vr0 l) = SOME e2’
        \\ sg ‘∃e3. cut_env (list_insert args (delete dest y1)) l = SOME e3 ∧
                   get_vars args e3 = SOME vs ∧ locals_ok e2 (insert dest vr0 e3)’
        >- (
          qpat_x_assum ‘cut_env y1 _ = _’ mp_tac
          \\ simp [cut_env_def] \\ strip_tac \\ gvs []
          \\ ‘∀a. MEM a args ⇒ a ∈ domain vr1.locals’ by
            (rpt strip_tac \\ drule_all get_vars_IMP_domain \\ simp [])
          \\ rpt conj_tac
          >~ [‘get_vars _ (inter _ _) = SOME _’] >- (
            ‘get_vars args (inter vr1.locals (list_insert args (delete dest y1))) =
             get_vars args vr1.locals’ by
              (irule EVERY_get_vars \\ simp [EVERY_MEM, lookup_inter_alt, domain_list_insert])
            \\ simp [])
          >~ [‘locals_ok (inter _ _) _’] >- (
            simp [locals_ok_def, lookup_inter_alt, lookup_insert, domain_list_insert]
            \\ rw [] \\ gvs [])
          \\ gvs [SUBSET_DEF, domain_list_insert] \\ metis_tac [])
        \\ imp_res_tac get_vars_IMP_LENGTH
        \\ drule_all do_app_space_bump
        \\ disch_then (qspecl_then [‘e3’,‘y0’] mp_tac)
        \\ simp [add_space_def]
        \\ rpt strip_tac
        \\ qspecl_then [‘y2’, ‘vr1 with <|locals := e2; space := y0|>’] mp_tac evaluate_locals
        \\ simp [] \\ disch_then (qspec_then ‘insert dest vr0 e3’ mp_tac) \\ simp []
        \\ strip_tac
        \\ Cases_on ‘res = NONE ∨ ∃k vs. res = SOME (Rerr (Rraise (ExitTo k vs)))’
        \\ gvs []
        \\ metis_tac [locals_ok_trans])
      \\ strip_tac \\ imp_res_tac do_app_err \\ gvs [dataLangTheory.op_requires_names_def])
    \\ metis_tac [])
  \\ rpt strip_tac \\ qexists_tac ‘w’ \\ simp []
QED

Resume evaluate_compile[If]:
  qpat_x_assum ‘evaluate _ = _’ mp_tac
  \\ simp [evaluate_def, space_def, pMakeSpace_def]
  \\ Cases_on `get_var n s.locals` \\ fs[]
  \\ IMP_RES_TAC locals_ok_get_var \\ fs[]
  \\ SRW_TAC [] [] \\ fs[]
QED

Resume evaluate_compile[Force]:
  simp [space_def, pMakeSpace_def] \\ drule_all evaluate_locals \\ simp []
QED

Resume evaluate_compile[Call]:
  simp [space_def, pMakeSpace_def] \\ drule_all evaluate_locals \\ simp []
QED

Resume evaluate_compile[Join]:
  fs [evaluate_def,space_def,pMakeSpace_def]
  \\ Cases_on `cut_env names0 s.locals` \\ gvs []
  \\ rename1 `cut_env names0 s.locals = SOME env0`
  \\ drule_all locals_ok_cut_env \\ strip_tac \\ gvs []
  \\ Cases_on `evaluate (c1,s with locals := env0)`
  \\ rename1 `evaluate (c1,_) = (res1,s1)`
  \\ `res1 <> SOME (Rerr (Rabort Rtype_error))` by (strip_tac \\ gvs [])
  \\ first_x_assum (qspecl_then [`res1`,`s1`,`env0`] mp_tac)
  \\ simp [locals_ok_refl] \\ strip_tac \\ simp []
  \\ Cases_on `res1` \\ gvs []
  >- (
    Cases_on `cut_env names2 s1.locals` \\ gvs []
    \\ drule_all locals_ok_cut_env \\ strip_tac \\ gvs []
    \\ rename1 `cut_env names2 w = SOME env2`
    \\ simp [state_component_equality,locals_ok_refl])
  \\ rename1 `evaluate (c1,_) = (SOME res3,s1)`
  \\ reverse (Cases_on `?k vs. res3 = Rerr (Rraise (ExitTo k vs))`)
  >- (every_case_tac \\ gvs [] \\ metis_tac [])
  \\ gvs []
  \\ Cases_on `k <> 0`
  >- (gvs [] \\ metis_tac [])
  \\ gvs []
  \\ Cases_on `cut_env names1 s1.locals` \\ gvs []
  \\ rename1 `cut_env names1 s1.locals = SOME env1`
  \\ drule_all locals_ok_cut_env \\ strip_tac \\ gvs []
  \\ Cases_on `evaluate (c2,s1 with locals := env1)`
  \\ rename1 `evaluate (c2,_) = (res2,s3)`
  \\ `res2 <> SOME (Rerr (Rabort Rtype_error))` by (strip_tac \\ gvs [])
  \\ first_x_assum (qspecl_then [`res2`,`s3`,`env1`] mp_tac)
  \\ simp [locals_ok_refl] \\ strip_tac
  \\ Cases_on `res2` \\ gvs []
  >- (
    Cases_on `cut_env names2 s3.locals` \\ gvs []
    \\ drule_all locals_ok_cut_env \\ strip_tac \\ gvs []
    \\ simp [state_component_equality,locals_ok_refl])
  \\ IF_CASES_TAC \\ gvs [state_component_equality]
  \\ metis_tac []
QED

Resume evaluate_compile[Exit]:
  gvs [evaluate_def,space_def,pMakeSpace_def]
  \\ simp [state_component_equality]
QED

Finalise evaluate_compile;


Theorem compile_correct:
   !c s.
      FST (evaluate (c,s)) <> NONE /\
      FST (evaluate (c,s)) <> SOME (Rerr(Rabort Rtype_error)) /\
      (!k vs. FST (evaluate (c,s)) <> SOME (Rerr(Rraise (ExitTo k vs)))) ==>
      evaluate (compile c, s) = evaluate (c,s)
Proof
  REPEAT STRIP_TAC \\ Cases_on `evaluate (c,s)` \\ fs[]
  \\ MP_TAC (Q.SPECL [`c`,`s`] evaluate_compile)
  \\ fs[] \\ REPEAT STRIP_TAC
  \\ POP_ASSUM (MP_TAC o Q.SPECL [`s.locals`])
  \\ fs[locals_ok_refl]
  \\ REPEAT STRIP_TAC \\ fs[with_same_locals]
QED

Theorem get_code_labels_pMakeSpace[local]:
  (!y y0 y1 y2.
     (x = INL y ==> get_code_labels y = l) /\
     (x = INR (y0,y1,y2) ==> get_code_labels y2 = l)) ==>
  get_code_labels (pMakeSpace x) = l
Proof
  Cases_on `x` \\ fs [data_spaceTheory.pMakeSpace_def]
  \\ rename1 `INR y` \\ PairCases_on `y` \\ fs [data_spaceTheory.pMakeSpace_def]
QED

Theorem get_code_labels_space:
   ∀x y y0 y1 y2.
   (space x = INL y ⇒ get_code_labels y = get_code_labels x) ∧
   (space x = INR (y0,y1,y2) ⇒ get_code_labels y2 = get_code_labels x)
Proof
  recInduct data_spaceTheory.space_ind
  \\ rpt conj_tac \\ rpt gen_tac \\ rpt disch_tac
  >~ [`If`]
  >- (
    fs [data_spaceTheory.space_def] \\ rw []
    \\ imp_res_tac get_code_labels_pMakeSpace \\ simp [])
  >~ [`Join`]
  >- (
    fs [data_spaceTheory.space_def] \\ rw []
    \\ imp_res_tac get_code_labels_pMakeSpace \\ simp [])
  \\ rw[data_spaceTheory.space_def] \\ simp[]
  \\ fs[CaseEq"sum",CaseEq"dataLang$prog"] \\ rveq \\ fs[data_spaceTheory.space_def]
  \\ fs[data_spaceTheory.pMakeSpace_def]
  \\ every_case_tac \\ fs[data_spaceTheory.pMakeSpace_def,CaseEq"option",data_spaceTheory.space_def]
  \\ rveq \\ fs[]
  \\ every_case_tac \\ fs[data_spaceTheory.pMakeSpace_def,CaseEq"option",data_spaceTheory.space_def]
QED

Theorem get_code_labels_compile[simp]:
   ∀x. get_code_labels (data_space$compile x) = get_code_labels x
Proof
  rw[data_spaceTheory.compile_def]
  \\ Cases_on`space x`
  \\ simp[data_spaceTheory.pMakeSpace_def]
  \\ TRY (PairCases_on`y`)
  \\ simp[data_spaceTheory.pMakeSpace_def]
  \\ imp_res_tac get_code_labels_space
QED

