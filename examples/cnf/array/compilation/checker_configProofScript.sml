(*
  The compiler configurations of the CNF and pseudo-Boolean proof checkers
  satisfy the assumptions of the compiler correctness theorem
*)
Theory checker_configProof
Ancestors
  backendProof x64_configProof arm8_configProof checker_config
Libs
  preamble

Theorem x64_checker_config_ok:
  backend_config_ok x64_config x64_checker_config
Proof
  mp_tac x64_backend_config_ok>>
  simp[backend_config_ok_def,x64_checker_config_def,
    data_to_wordTheory.conf_ok_def,data_to_wordTheory.shift_length_def,
    data_to_wordTheory.max_heap_limit_def]>>
  strip_tac>>
  EVAL_TAC
QED

Theorem is_x64_machine_config_checker_IMP:
  is_x64_machine_config mc ⇒
  mc_conf_ok mc ∧ mc_init_ok x64_config x64_checker_config mc
Proof
  strip_tac>>
  drule is_x64_machine_config_IMP>>
  simp[mc_init_ok_def,x64_checker_config_def]
QED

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
        (heap_regs x64_checker_config.stack_conf.reg_names) mc
        cfg.lab_conf.shmem_extra ms
End

Theorem arm8_checker_config_ok:
  backend_config_ok arm8_config arm8_checker_config
Proof
  mp_tac arm8_backend_config_ok>>
  simp[backend_config_ok_def,arm8_checker_config_def,
    data_to_wordTheory.conf_ok_def,data_to_wordTheory.shift_length_def,
    data_to_wordTheory.max_heap_limit_def]>>
  strip_tac>>
  EVAL_TAC
QED
