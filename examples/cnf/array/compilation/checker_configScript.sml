(*
  The compiler configurations of the CNF and pseudo-Boolean proof checkers:
  the default x64 and arm8 configurations with a heap that is allocated with
  malloc and resized at run time, and with clos_conf.max_app raised to 20
*)
Theory checker_config
Ancestors
  x64_config arm8_config
Libs
  preamble

Definition x64_checker_config_def:
  x64_checker_config =
    x64_backend_config with
      <| data_conf updated_by (λc. c with malloc_heap := T);
         clos_conf updated_by (λc. c with max_app := 20) |>
End

Definition arm8_checker_config_def:
  arm8_checker_config =
    arm8_backend_config with
      <| data_conf updated_by (λc. c with malloc_heap := T);
         clos_conf updated_by (λc. c with max_app := 20) |>
End
