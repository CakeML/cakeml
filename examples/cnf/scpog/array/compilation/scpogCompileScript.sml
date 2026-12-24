(*
  Compiles the scpog example by evaluation inside the logic of HOL
*)
Theory scpogCompile
Ancestors
  scpog_arrayFullProg x64_config
Libs
  preamble eval_cake_compile_x64Lib

(* The heap is allocated with malloc and resized at run time *)
Definition x64_malloc_config_def:
  x64_malloc_config =
    x64_backend_config with data_conf updated_by (λc. c with malloc_heap := T)
End

Theorem scpog_array_compiled =
  eval_cake_compile_x64_with_conf "" x64_malloc_config_def check_unsat_prog_def
    "cake_scpog.S";
