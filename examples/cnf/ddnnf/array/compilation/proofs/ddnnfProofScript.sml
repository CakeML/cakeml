(*
  Compose the semantics theorem and the compiler correctness
  theorem with the compiler evaluation theorem to produce end-to-end
  correctness theorem that reaches final machine code.
*)
Theory ddnnfProof
Ancestors
  semanticsProps backendProof x64_configProof TextIOProof
  cnf dimacs ddnnf ddnnf_parsing ddnnf_arrayFullProg ddnnfCompile
Libs
  preamble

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

val cake_ddnnf_terminate = UNDISCH_ALL check_ddnnf_semantics
  |> SIMP_RULE bool_ss [RIGHT_EXISTS_AND_THM]
  |> HO_MATCH_MP ml_progTheory.sem_satisfies_IMP_Terminate
  |> SRULE [ddnnf_array_compiled];

Theorem cake_ddnnf_compiled_thm =
  MATCH_MP compile_correct (cj 1 ddnnf_array_compiled)
  |> SIMP_RULE(srw_ss())[LET_THM,ml_progTheory.init_state_env_thm,GSYM AND_IMP_INTRO]
  |> C MATCH_MP (cj 1 cake_ddnnf_terminate)
  |> C MATCH_MP x64_malloc_config_ok
  |> Q.GEN ‘mc’ |> ISPEC (x64_init_ok |> concl |> rand |> rand) |> UNDISCH_ALL
  |> MATCH_MP (cj 2 cake_ddnnf_terminate)
  |> REWRITE_RULE [targetPropsTheory.machine_sem_sing] |> DISCH_ALL
  |> CONJ (UNDISCH is_x64_machine_config_malloc_IMP)
  |> SRULE [SF CONJ_ss] |> CONJUNCT2 |> DISCH_ALL
  |> REWRITE_RULE [AND_IMP_INTRO, GSYM CONJ_ASSOC]
  |> check_thm

(* The code is in memory, on a machine in a valid initial state *)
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

Definition cake_ddnnf_code_def:
  cake_ddnnf_code = (code, data, info)
End

(* A standard run of cake_ddnnf satisfying all the default assumptions, and
  that two more files can be opened *)
Definition cake_ddnnf_run_def:
  cake_ddnnf_run cl fs mc ms ⇔
  wfcl cl ∧ wfFS fs ∧ STD_streams fs ∧ two_free_fds fs ∧
  installed_x64 cake_ddnnf_code mc ms
End

(* What is printed on the standard output of a run is right for the command
  line and the files that it names. full_sem, forward_sem and backward_sem say
  what that means for each kind of run. *)
Theorem machine_code_sound:
  cake_ddnnf_run cl fs mc ms ⇒
  ∃io.
  machine_sem mc (basis_ffi ext cl fs) ms ⊆
    extend_with_resource_limit {Terminate Success io} ∧
  ∃out err.
    extract_fs ext (cl,fs) io =
      SOME (add_stdout (add_stderr fs err) out) ∧
  case split_flags Full (TL cl) of
    (SOME Full, [f; c; p]) => (out ≠ «» ⇒ full_sem fs f c out)
  | (SOME Forward, [f; c; p]) => (out ≠ «» ⇒ forward_sem fs f c out)
  | (SOME Backward, [f; c]) => (out ≠ «» ⇒ backward_sem fs f c out)
  | _ => out = «»
Proof
  strip_tac>>
  fs[installed_x64_def,cake_ddnnf_code_def,cake_ddnnf_run_def]>>
  drule_all cake_ddnnf_compiled_thm>>
  disch_then (qspec_then `ext` strip_assume_tac)>>
  goal_assum drule>>
  qpat_x_assum `result = _` SUBST_ALL_TAC>>
  qexists_tac`out`>>qexists_tac`err`>>
  fs[check_ddnnf_sem_def]
QED
