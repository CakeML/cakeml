(*
  Prove top-level correctness theorem for complete compiler, i.e. the
  combination of parsing, type inference, compiler backend.
*)
Theory compilerProof
Ancestors
  compiler semantics targetSem evaluateProps typeSound
  typeSoundInvariants pegSound pegComplete infer inferSound
  inferComplete inferProps envRel lab_to_targetProof backendProof
Libs
  preamble

val _ = diminish_srw_ss ["ABBREV"]

(* prelude is a variable name below, not source_eval_init$prelude *)
val _ = hide "prelude";

Definition config_ok_def:
  config_ok (cc:compiler$config) mc ⇔
    env_rel prim_tenv cc.inferencer_config ∧
    inf_set_tids_ienv prim_type_ids cc.inferencer_config ∧ (* TODO: ok? *)
    ¬cc.input_is_sexp ∧
    ¬cc.exclude_prelude ∧
    ¬cc.skip_type_inference ∧
    ¬cc.only_print_types ∧
    ¬cc.only_print_sexp ∧
    backend_config_ok cc.asm_config cc.backend_config ∧
    mc_conf_ok mc ∧ mc_init_ok cc.asm_config cc.backend_config mc
End

Definition initial_condition_def:
  initial_condition (st:'ffi semantics$state) (cc:compiler$config) mc ⇔
    (st.sem_st,st.sem_env) = THE (prim_sem_env st.sem_st.ffi) ∧
    (?ctMap.
      type_sound_invariant st.sem_st st.sem_env ctMap FEMPTY {} st.tenv ∧
      FRANGE ((SND o SND) o_f ctMap) ⊆ st.type_ids (* TODO: is this OK? *)) ∧
    env_rel st.tenv cc.inferencer_config ∧
    (* TODO: are these consistent (with the rest)? necessary? *)
    st.type_ids = count start_type_id ∧
    set_tids_tenv (count start_type_id) st.tenv ∧
    inf_set_tids_ienv (count start_type_id) cc.inferencer_config ∧
    (* -- *)
    ¬cc.input_is_sexp ∧
    ¬cc.exclude_prelude ∧
    ¬cc.skip_type_inference ∧
    ¬cc.only_print_types ∧
    ¬cc.only_print_sexp ∧
    backend_config_ok cc.asm_config cc.backend_config ∧
    mc_conf_ok mc ∧ mc_init_ok cc.asm_config cc.backend_config mc
End

Theorem parse_prog_correct:
  (parse_prog s = Failure y1 y2 ⇒ parse s = NONE) ∧
  (parse_prog s = Success x1 a x2 ⇒ parse s = SOME a)
Proof
  metis_tac[parserProofTheory.parse_prog_correct0]
QED

Theorem infertype_prog_correct:
   env_rel st.tenv ienv ∧
   st.type_ids = count start_type_id ∧
   inf_set_tids_ienv (count start_type_id) ienv ∧
   set_tids_tenv (count start_type_id) st.tenv
   ⇒
   ∃c' x. infertype_prog ienv p = if can_type_prog st p then M_success c' else M_failure x
Proof
  strip_tac
  \\ simp[inferTheory.infertype_prog_def,
          ml_monadBaseTheory.run_def,ml_monadBaseTheory.st_ex_bind_def]
  \\ qmatch_goalsub_abbrev_tac`infer_ds ienv p st0`
  \\ Cases_on`infer_ds ienv p st0`
  \\ simp[can_type_prog_def,Abbr`st0`]
  \\ BasicProvers.TOP_CASE_TAC
  >- (
    drule(CONJUNCT2 infer_d_sound)
    \\ disch_then drule
    \\ simp[inferTheory.init_infer_state_def]
    \\ strip_tac
    \\ CASE_TAC \\ fs[]
    \\ pop_assum mp_tac \\ fs[]
    \\ goal_assum(first_assum o mp_then Any mp_tac)
    \\ simp[set_ids_def, IN_DISJOINT])
  \\ CASE_TAC \\ fs[]
  \\ drule (GEN_ALL infer_ds_complete)
  \\ disch_then drule
  \\ qmatch_asmsub_abbrev_tac`infer_ds _ _ st1`
  \\ disch_then(qspec_then`st1`mp_tac)
  \\ fs[Abbr`st1`, inferTheory.init_infer_state_def]
  \\ rfs[DISJOINT_SYM]
QED

Theorem compile_tap_compile:
  ∀asm_conf conf p res td.
    backend_passes$compile_tap asm_conf conf p = (res,td) ⇒
    backend$compile asm_conf conf p = res
Proof
  metis_tac [backend_passesTheory.compile_alt,FST]
QED

Definition read_limits_def:
  read_limits cc mc ms = backendProof$read_limits cc.asm_config cc.backend_config mc ms
End

Definition is_safe_for_space_def:
  is_safe_for_space (:'a) ffi po cc = backendProof$is_safe_for_space (:'a) ffi po cc.asm_config cc.backend_config
End

Theorem compile_correct_gen_determ[local]:
   ∀(st:'ffi semantics$state) (cc:compiler$config) prelude input
     (mc:(α,β,γ) machine_config) data_sp cbspace.
    initial_condition st cc mc ⇒
    case FST (compiler$compile cc prelude (implode input)) of
    | M_failure (ParseError e) => semantics st prelude input = CannotParse
    | M_failure (TypeError e) => semantics st prelude input = IllTyped
    | M_failure AssembleError => T (* see theorem about to_lab to avoid AssembleError *)
    | M_failure (ConfigError e) => T (* configuration string is malformed *)
    | M_success (code,data,c) =>
      ∃behaviours source_decs.
        (semantics st prelude input = Execute behaviours) ∧
        parse (lexer_fun input) = SOME source_decs ∧
        ∀ms.
          installed code cbspace data data_sp c.lab_conf.ffi_names
            (heap_regs cc.backend_config.stack_conf.reg_names) mc c.lab_conf.shmem_extra ms
            ⇒
            ∃po. machine_sem mc st.sem_st.ffi ms ⊆
              extend_with_resource_limit'
                (is_safe_for_space (:α) st.sem_st.ffi po cc
                   (prelude ++ source_decs) (read_limits cc mc ms))
                (semantics_determ (st.sem_st with ptr_eq_oracle := po)
                   st.sem_env (prelude ++ source_decs))
Proof
  rpt strip_tac
  \\ simp[compilerTheory.compile_def,read_limits_def,is_safe_for_space_def]
  \\ qpat_abbrev_tac `tt = if _ then _ else _`
  \\ BasicProvers.CASE_TAC
  \\ fs[initial_condition_def,Abbr`tt`]
  \\ fs[parse_cml_input_def,lexer_implTheory.lexer_impl_thm]
  \\ BasicProvers.CASE_TAC
  \\ fs[initial_condition_def]
  \\ imp_res_tac parse_prog_correct
  \\ simp[semantics_def]
  \\ drule (GEN_ALL infertype_prog_correct)
  \\ simp[]
  \\ rename [‘infertype_prog cc.inferencer_config (_ ++ x45)’]
  \\ disch_then(qspec_then`prelude++x45`mp_tac)
  \\ qhdtm_assum`type_sound_invariant`
       (strip_assume_tac o
        SIMP_RULE std_ss [typeSoundInvariantsTheory.type_sound_invariant_def])
  \\ rfs[]
  \\ strip_tac \\ simp[]
  \\ IF_CASES_TAC \\ fs[]
  \\ simp[semantics_def]
  \\ rpt (BasicProvers.CASE_TAC \\ simp[])
  \\ fs[]
  \\ drule compile_tap_compile
  \\ rpt strip_tac
  \\ (backendProofTheory.compile_correct'
      |> SIMP_RULE std_ss [LET_THM,UNCURRY]
      |> Q.INST [‘ev’|->‘NONE’]
      |> REWRITE_RULE [add_eval_state_def]
      |> GEN_ALL
      |> drule)
  \\ simp[]
  \\ disch_then(qspec_then`st.sem_st.ffi`mp_tac o CONV_RULE (RESORT_FORALL_CONV (sort_vars["ffi"])))
  \\ qpat_x_assum`_ = THE _`(assume_tac o SYM)
  \\ simp [AC CONJ_COMM CONJ_ASSOC]
  \\ disch_then (match_mp_tac o MP_CANON)
  \\ simp [RIGHT_EXISTS_AND_THM]
  \\ fs[can_type_prog_def,opt_eval_config_wf_def]
  \\ reverse conj_tac >- metis_tac[]
  \\ strip_tac
  \\ drule semantics_type_sound
  \\ disch_then drule \\ simp[]
  \\ simp[typeSoundInvariantsTheory.type_sound_invariant_def]
  \\ asm_exists_tac \\ rw[]
  \\ fs[typeSoundInvariantsTheory.consistent_ctMap_def]
  \\ qexists_tac`FEMPTY` \\ fs[]
  \\ reverse conj_tac >- metis_tac[]
  \\ fs[IN_DISJOINT]
  \\ CCONTR_TAC \\ fs[SUBSET_DEF] \\ rfs[]
  \\ metis_tac[]
QED

Theorem extend_with_resource_limit'_semantics_prog[local]:
  extend_with_resource_limit' (b po)
    (semantics_determ (s with ptr_eq_oracle := po) env prog) ⊆
  extend_with_resource_limit' (∀po. b po) (semantics_prog s env prog)
Proof
  Cases_on `∀po. b po`
  >- (
    `b po` by fs [] \\
    simp [semanticsPropsTheory.extend_with_resource_limit'_def,
          semanticsPropsTheory.semantics_determ_SUBSET_semantics_prog])
  \\ `extend_with_resource_limit' (∀po. b po) (semantics_prog s env prog) =
      extend_with_resource_limit (semantics_prog s env prog)`
    by asm_rewrite_tac [semanticsPropsTheory.extend_with_resource_limit'_def]
  \\ pop_assum SUBST1_TAC
  \\ irule SUBSET_TRANS
  \\ irule_at Any semanticsPropsTheory.extend_with_resource_limit'_SUBSET
  \\ irule extend_with_resource_limit_MONO
  \\ simp [semanticsPropsTheory.semantics_determ_SUBSET_semantics_prog]
QED

Theorem compile_correct_gen:
   ∀(st:'ffi semantics$state) (cc:compiler$config) prelude input
     (mc:(α,β,γ) machine_config) data_sp cbspace.
    initial_condition st cc mc ⇒
    case FST (compiler$compile cc prelude (implode input)) of
    | M_failure (ParseError e) => semantics st prelude input = CannotParse
    | M_failure (TypeError e) => semantics st prelude input = IllTyped
    | M_failure AssembleError => T (* see theorem about to_lab to avoid AssembleError *)
    | M_failure (ConfigError e) => T (* configuration string is malformed *)
    | M_success (code,data,c) =>
      ∃behaviours source_decs.
        (semantics st prelude input = Execute behaviours) ∧
        parse (lexer_fun input) = SOME source_decs ∧
        ∀ms.
          installed code cbspace data data_sp c.lab_conf.ffi_names
            (heap_regs cc.backend_config.stack_conf.reg_names) mc c.lab_conf.shmem_extra ms
            ⇒
            machine_sem mc st.sem_st.ffi ms ⊆
              extend_with_resource_limit'
                (∀po. is_safe_for_space (:α) st.sem_st.ffi po cc
                        (prelude ++ source_decs) (read_limits cc mc ms))
                (semantics_prog st.sem_st st.sem_env (prelude ++ source_decs))
Proof
  rpt strip_tac
  \\ drule compile_correct_gen_determ
  \\ disch_then (qspecl_then [`prelude`,`input`,`data_sp`,`cbspace`] mp_tac)
  \\ Cases_on `FST (compiler$compile cc prelude (implode input))` \\ simp []
  \\ PairCases_on `a` \\ rw [] \\ simp []
  \\ rw [] \\ first_x_assum drule \\ strip_tac
  \\ irule SUBSET_TRANS \\ first_x_assum $ irule_at Any
  \\ simp [extend_with_resource_limit'_semantics_prog]
QED

Theorem compile_correct_lemma:
  ∀(ffi:'ffi ffi_state) prelude input (cc:compiler$config)
    (mc:(α,β,γ) machine_config) data_sp cbspace.
    config_ok cc mc ⇒
    case FST (compiler$compile cc prelude (implode input)) of
    | M_failure (ParseError e) => semantics_init ffi prelude input = CannotParse
    | M_failure (TypeError e) => semantics_init ffi prelude input = IllTyped
    | M_failure AssembleError => T (* see theorem about to_lab to avoid AssembleError *)
    | M_failure (ConfigError e) => T (* configuration string is malformed *)
    | M_success (code,data,c) =>
      ∃behaviours source_decs.
        (semantics_init ffi prelude input = Execute behaviours) ∧
        parse (lexer_fun input) = SOME source_decs ∧
        ∀ms.
          installed code cbspace data data_sp c.lab_conf.ffi_names (heap_regs cc.backend_config.stack_conf.reg_names) mc c.lab_conf.shmem_extra ms ⇒
            machine_sem mc ffi ms ⊆
              extend_with_resource_limit'
                (∀po. is_safe_for_space (:α) ffi po cc
                        (prelude ++ source_decs) (read_limits cc mc ms))
                (semantics_prog (FST (THE (prim_sem_env ffi)))
                   (SND (THE (prim_sem_env ffi))) (prelude ++ source_decs))
Proof
  rw[semantics_init_def]
  \\ qmatch_goalsub_abbrev_tac`semantics$semantics st`
  \\ `(FST(THE(prim_sem_env ffi))).ffi = ffi` by simp[primSemEnvTheory.prim_sem_env_eq]
  \\ Q.ISPEC_THEN`st`mp_tac compile_correct_gen
  \\ fs[Abbr`st`]
  \\ disch_then match_mp_tac
  \\ fs[initial_condition_def,config_ok_def]
  \\ Cases_on`THE (prim_sem_env ffi)` \\ fs[]
  \\ reverse conj_tac >- (
    conj_asm1_tac >- (
      EVAL_TAC
      \\ rewrite_tac[SUBSET_DEF]
      \\ EVAL_TAC
      \\ strip_tac
      \\ strip_tac \\ rveq \\ EVAL_TAC )
    \\ conj_tac
    >- (
      EVAL_TAC
      \\ rpt conj_tac \\ Cases \\ EVAL_TAC \\ rewrite_tac[]
      \\ gen_tac
      \\ pairarg_tac
      \\ rveq
      \\ EVAL_TAC
      \\ rewrite_tac[bool_case_eq, SOME_11, PAIR_EQ]
      \\ rewrite_tac[CONV_RULE (LAND_CONV SYM_CONV) bool_case_eq, SOME_11, PAIR_EQ]
      \\ strip_tac \\ rveq \\ EVAL_TAC
      >- rw[]
      \\ fs[] )
    \\ fs[])
  \\ match_mp_tac primSemEnvTheory.prim_type_sound_invariants
  \\ simp[]
QED

Theorem compile_correct_safe_for_space:
  ∀(ffi:'ffi ffi_state) prelude input (cc:compiler$config)
    (mc:(α,β,γ) machine_config) data_sp cbspace code data c c'.
    config_ok cc mc ⇒
    compiler$compile cc prelude (implode input) = (M_success (code,data,c), c') ⇒
      ∃behaviours source_decs.
        (semantics_init ffi prelude input = Execute behaviours) ∧
        parse (lexer_fun input) = SOME source_decs ∧
        ∀ms.
          (∀po. is_safe_for_space (:α) ffi po cc (prelude ++ source_decs)
            (read_limits cc mc ms)) ∧
          installed code cbspace data data_sp c.lab_conf.ffi_names
            (heap_regs cc.backend_config.stack_conf.reg_names) mc c.lab_conf.shmem_extra ms ⇒
          machine_sem mc ffi ms ⊆
            semantics_prog (FST (THE (prim_sem_env ffi)))
              (SND (THE (prim_sem_env ffi))) (prelude ++ source_decs)
Proof
  rw [] \\ mp_tac (SPEC_ALL compile_correct_lemma) \\ fs []
  \\ strip_tac \\ fs [] \\ rw []
  \\ first_x_assum drule
  \\ fs [semanticsPropsTheory.extend_with_resource_limit'_def]
QED

Theorem compile_correct:
  ∀(ffi:'ffi ffi_state) prelude input (cc:compiler$config) mc data_sp cbspace.
    config_ok cc mc ⇒
    case FST (compiler$compile cc prelude (implode input)) of
    | M_failure (ParseError e) => semantics_init ffi prelude input = CannotParse
    | M_failure (TypeError e) => semantics_init ffi prelude input = IllTyped
    | M_failure AssembleError => T (* see theorem about to_lab to avoid AssembleError *)
    | M_failure (ConfigError e) => T (* configuration string is malformed *)
    | M_success (code,data,c) =>
      ∃behaviours.
        (semantics_init ffi prelude input = Execute behaviours) ∧
        ∀ms.
          installed code cbspace data data_sp c.lab_conf.ffi_names
            (heap_regs cc.backend_config.stack_conf.reg_names) mc c.lab_conf.shmem_extra ms ⇒
          machine_sem mc ffi ms ⊆
            extend_with_resource_limit behaviours
          (* see the compile_correct_safe_for_space version above
             for the one without the ⊆ and extend_with_resource_limit *)
Proof
  rw [] \\ mp_tac (SPEC_ALL compile_correct_lemma)
  \\ fs [] \\ TOP_CASE_TAC \\ fs []
  \\ rename [‘(M_success a,_)’]
  \\ PairCases_on `a` \\ fs [] \\ strip_tac \\ fs []
  \\ rw [] \\ first_x_assum drule \\ rw []
  \\ match_mp_tac SUBSET_TRANS
  \\ asm_exists_tac \\ fs [semanticsPropsTheory.extend_with_resource_limit'_SUBSET]
  \\ fs [semanticsTheory.semantics_init_def,semanticsTheory.semantics_def]
  \\ every_case_tac \\ fs []
  \\ fs [FUN_EQ_THM,semanticsTheory.semantics_prog_def]
  \\ rw [semanticsPropsTheory.extend_with_resource_limit'_def,
          semanticsPropsTheory.extend_with_resource_limit_def,SUBSET_DEF,IN_DEF]
  \\ metis_tac []
QED

val _ = compile_correct |> check_thm;

Theorem type_config_ok:
   env_rel prim_tenv infer$init_config ∧
   inf_set_tids_ienv prim_type_ids infer$init_config
Proof
  rw [env_rel_def, inf_set_tids_ienv_def, ienv_ok_def, ienv_val_ok_def,
      tenv_ok_def, tenv_ctor_ok_def, tenv_abbrev_ok_def, env_rel_sound_def,
      env_rel_complete_def, init_config_def, primTypesTheory.prim_tenv_def,
      typeSystemTheory.lookup_var_def] >>
  simp [env_rel_mods_def] >>
  simp [primTypesTheory.prim_type_ids_def, inf_set_tids_subset_def] >>
  rpt (
    irule namespacePropsTheory.nsAll_nsBind >>
    rw [unconvert_t_def, inf_set_tids_def,typeSystemTheory.check_freevars_def]) >>
  rw [typeSystemTheory.prim_type_nums_def] >>
  rename1 `nsLookupMod nsEmpty module_path = NONE` >>
  Cases_on `module_path` >>
  simp [namespaceTheory.nsLookupMod_def]
QED
