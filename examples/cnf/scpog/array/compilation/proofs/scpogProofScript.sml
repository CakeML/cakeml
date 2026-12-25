(*
  Compose the semantics theorem and the compiler correctness
  theorem with the compiler evaluation theorem to produce end-to-end
  correctness theorem that reaches final machine code.
*)
Theory scpogProof
Ancestors
  semanticsProps backendProof x64_configProof TextIOProof
  cnf dimacs scpog scpog_check scpog_arrayFullProg scpogCompile
Libs
  preamble

(* The compiler configuration of cake_scpog: the default one with a heap that
   is allocated with malloc *)
Theorem x64_malloc_config_ok:
  backend_config_ok x64_config x64_malloc_config
Proof
  mp_tac x64_backend_config_ok>>
  simp[backend_config_ok_def,x64_malloc_config_def,
    data_to_wordTheory.conf_ok_def,data_to_wordTheory.shift_length_def,
    data_to_wordTheory.max_heap_limit_def]>>
  strip_tac>>
  EVAL_TAC
QED

Theorem is_x64_machine_config_malloc_IMP:
  is_x64_machine_config mc ⇒
  mc_conf_ok mc ∧ mc_init_ok x64_config x64_malloc_config mc
Proof
  strip_tac>>
  drule is_x64_machine_config_IMP>>
  simp[mc_init_ok_def,x64_malloc_config_def]
QED

val cake_scpog_terminate = UNDISCH_ALL check_unsat_semantics
  |> SIMP_RULE bool_ss [RIGHT_EXISTS_AND_THM]
  |> HO_MATCH_MP ml_progTheory.sem_satisfies_IMP_Terminate
  |> SRULE [scpog_array_compiled];

Theorem cake_scpog_compiled_thm =
  MATCH_MP compile_correct (cj 1 scpog_array_compiled)
  |> SIMP_RULE(srw_ss())[LET_THM,ml_progTheory.init_state_env_thm,GSYM AND_IMP_INTRO]
  |> C MATCH_MP (cj 1 cake_scpog_terminate)
  |> C MATCH_MP x64_malloc_config_ok
  |> Q.GEN ‘mc’ |> ISPEC (x64_init_ok |> concl |> rand |> rand) |> UNDISCH_ALL
  |> MATCH_MP (cj 2 cake_scpog_terminate)
  |> REWRITE_RULE [targetPropsTheory.machine_sem_sing] |> DISCH_ALL
  |> CONJ (UNDISCH is_x64_machine_config_malloc_IMP)
  |> SRULE [SF CONJ_ss] |> CONJUNCT2 |> DISCH_ALL
  |> REWRITE_RULE [AND_IMP_INTRO, GSYM CONJ_ASSOC]
  |> check_thm

(* Prettifying the standard parts of all the theorems *)
Definition installed_x64_def:
  installed_x64 ((code, data, cfg) :
      (word8 list # num list # backend$config))
    mc ms
  <=>
    ?cbspace data_sp.
      is_x64_machine_config mc /\
      installed
        code cbspace
        data data_sp
        cfg.lab_conf.ffi_names
        (heap_regs x64_malloc_config.stack_conf.reg_names) mc
        cfg.lab_conf.shmem_extra ms
End

Definition cake_scpog_code_def:
  cake_scpog_code = (code, data, info)
End

(* A standard run of cake_scpog satisfying all the default assumptions *)
Definition cake_scpog_run_def:
  cake_scpog_run cl fs mc ms ⇔
  wfcl cl ∧ wfFS fs ∧ STD_streams fs ∧ hasFreeFD fs ∧
  installed_x64 cake_scpog_code mc ms
End

Theorem machine_code_sound:
  cake_scpog_run cl fs mc ms ⇒
  ∃io.
  machine_sem mc (basis_ffi ext cl fs) ms ⊆
    extend_with_resource_limit {Terminate Success io} ∧
  ∃out err.
    extract_fs ext (cl,fs) io =
      SOME (add_stdout (add_stderr fs err) out) ∧
  if LENGTH cl = 3 then
    (out ≠ «» ⇒
      ∃nv D fml.
        get_pcnf fs (EL 1 cl) = SOME (nv,D,fml) ∧
        (out = «s VERIFIED UNSAT\n» ∧ unsatisfiable_cnf (set fml) ∨
         out = «s VERIFIED CPOG REPRESENTATION\n» ∧
         ∃stps r scp.
           get_scpog fs (EL 2 cl) = SOME stps ∧
           circuit_of stps = (SOME r, scp) ∧
           models (data_vars nv D) (sat_scp F r scp) =
             models (data_vars nv D) {w | satisfies_cnf w (set fml)} ∧
           vars_scp F r scp ⊆ data_vars nv D ∧
           wf_scp nv (data_vars nv D) r scp ∧
           decomposable_scp F r scp ∧
           deterministic_scp F r scp))
  else out = «»
Proof
  strip_tac>>
  fs[installed_x64_def,cake_scpog_code_def,cake_scpog_run_def]>>
  drule_all cake_scpog_compiled_thm>>
  disch_then (qspec_then `ext` strip_assume_tac)>>
  goal_assum drule>>
  qpat_x_assum `result = _` SUBST_ALL_TAC>>
  qexists_tac`out`>>qexists_tac`err`>>
  gvs[check_unsat_sem_def,check_unsat_2_sem_def]
QED
