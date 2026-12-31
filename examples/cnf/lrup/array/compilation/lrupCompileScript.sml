(*
  Compiles the lrup example by evaluation inside the logic of HOL
*)
Theory lrupCompile
Ancestors
  lrup_arrayFullProg checker_config
Libs
  preamble eval_cake_compile_x64Lib

Theorem lrup_array_compiled =
  eval_cake_compile_x64_with_conf "" x64_checker_config_def check_unsat_prog_def
    "cake_lrup.S";
