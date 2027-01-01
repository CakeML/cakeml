(*
  Compiles cake_ddnnf by evaluation inside the logic of HOL
*)
Theory ddnnfCompile
Ancestors
  ddnnf_arrayFullProg checker_config
Libs
  preamble eval_cake_compile_x64Lib

Theorem ddnnf_array_compiled =
  eval_cake_compile_x64_with_conf "" x64_checker_config_def check_ddnnf_prog_def
    "cake_ddnnf.S";
