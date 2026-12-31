(*
  Compose the semantics theorem and the compiler correctness
  theorem with the compiler evaluation theorem to produce end-to-end
  correctness theorem that reaches final machine code.
*)
Theory ddnnfProof
Ancestors
  semanticsProps backendProof x64_configProof TextIOProof
  cnf dimacs ddnnf ddnnf_parsing ddnnf_arrayFullProg ddnnfCompile checker_configProof
Libs
  preamble

val cake_ddnnf_terminate = UNDISCH_ALL check_ddnnf_semantics
  |> SIMP_RULE bool_ss [RIGHT_EXISTS_AND_THM]
  |> HO_MATCH_MP ml_progTheory.sem_satisfies_IMP_Terminate
  |> SRULE [ddnnf_array_compiled];

Theorem cake_ddnnf_compiled_thm =
  MATCH_MP compile_correct (cj 1 ddnnf_array_compiled)
  |> SIMP_RULE(srw_ss())[LET_THM,ml_progTheory.init_state_env_thm,GSYM AND_IMP_INTRO]
  |> C MATCH_MP (cj 1 cake_ddnnf_terminate)
  |> C MATCH_MP x64_checker_config_ok
  |> Q.GEN ‘mc’ |> ISPEC (x64_init_ok |> concl |> rand |> rand) |> UNDISCH_ALL
  |> MATCH_MP (cj 2 cake_ddnnf_terminate)
  |> REWRITE_RULE [targetPropsTheory.machine_sem_sing] |> DISCH_ALL
  |> CONJ (UNDISCH is_x64_machine_config_checker_IMP)
  |> SRULE [SF CONJ_ss] |> CONJUNCT2 |> DISCH_ALL
  |> REWRITE_RULE [AND_IMP_INTRO, GSYM CONJ_ASSOC]
  |> check_thm

Definition cake_ddnnf_code_def:
  cake_ddnnf_code = (code, data, info)
End

(* A standard run of cake_ddnnf satisfying all the default assumptions *)
Definition cake_ddnnf_run_def:
  cake_ddnnf_run cl fs mc ms ⇔
  wfcl cl ∧ wfFS fs ∧ STD_streams fs ∧ two_free_fds fs ∧
  installed_x64 cake_ddnnf_code mc ms
End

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
