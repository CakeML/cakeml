(*
  Compiles the scpog example for ARM8 by evaluation inside the logic of HOL
*)
Theory scpogCompileARM8
Ancestors
  scpog_arrayFullProg arm8_config
Libs
  preamble eval_cake_compile_arm8Lib

(* The heap is allocated with malloc and resized at run time *)
Definition arm8_malloc_config_def:
  arm8_malloc_config =
    arm8_backend_config with data_conf updated_by (λc. c with malloc_heap := T)
End

Theorem scpog_array_compiled =
  eval_cake_compile_arm8_with_conf "" arm8_malloc_config_def check_unsat_prog_def
    "cake_scpog_arm8.S";
