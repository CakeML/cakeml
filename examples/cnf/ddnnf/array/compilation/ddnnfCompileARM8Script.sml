(*
  Compiles cake_ddnnf for ARM8 by evaluation inside the logic of HOL
*)
Theory ddnnfCompileARM8
Ancestors
  ddnnf_arrayFullProg arm8_config
Libs
  preamble eval_cake_compile_arm8Lib

(* The heap is allocated with malloc and resized at run time. The largest
  number of arguments is 16, in check_steps; with max_app at least that,
  every call is a full application. *)
Definition arm8_malloc_config_def:
  arm8_malloc_config =
    arm8_backend_config with
      <| data_conf updated_by (λc. c with malloc_heap := T);
         clos_conf updated_by (λc. c with max_app := 20) |>
End

Theorem ddnnf_array_compiled =
  eval_cake_compile_arm8_with_conf "" arm8_malloc_config_def check_ddnnf_prog_def
    "cake_ddnnf_arm8.S";
