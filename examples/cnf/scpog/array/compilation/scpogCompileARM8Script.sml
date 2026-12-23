(*
  Compiles the scpog example for ARM8 by evaluation inside the logic of HOL
*)
Theory scpogCompileARM8
Ancestors
  scpog_arrayFullProg
Libs
  preamble eval_cake_compile_arm8Lib

Theorem scpog_array_compiled =
  eval_cake_compile_arm8 "" check_unsat_prog_def "cake_scpog_arm8.S";
