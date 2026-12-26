(*
  Compiles cake_ddnnf by evaluation inside the logic of HOL
*)
Theory ddnnfCompile
Ancestors
  ddnnf_arrayFullProg x64_config
Libs
  preamble eval_cake_compile_x64Lib

(* The heap is allocated with malloc and resized at run time. The largest
  number of arguments is 16, in check_steps; with max_app at least that,
  every call is a full application. *)
Definition x64_malloc_config_def:
  x64_malloc_config =
    x64_backend_config with
      <| data_conf updated_by (λc. c with malloc_heap := T);
         clos_conf updated_by (λc. c with max_app := 20) |>
End

Theorem ddnnf_array_compiled =
  eval_cake_compile_x64_with_conf "" x64_malloc_config_def check_ddnnf_prog_def
    "cake_ddnnf.S";
