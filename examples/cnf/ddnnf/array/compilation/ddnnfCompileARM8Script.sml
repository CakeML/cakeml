(*
  Compiles cake_ddnnf for ARM8 by evaluation inside the logic of HOL
*)
Theory ddnnfCompileARM8
Ancestors
  ddnnf_arrayFullProg checker_config
Libs
  preamble eval_cake_compile_arm8Lib

Theorem ddnnf_array_compiled =
  eval_cake_compile_arm8_with_conf "" arm8_checker_config_def check_ddnnf_prog_def
    "cake_ddnnf_arm8.S";
