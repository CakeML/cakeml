(*
  Evaluate the fused compiler into x64 machine code.
*)
Theory x64Bootstrap
Ancestors
  compiler_x64Prog
Libs
  preamble eval_cake_compile_x64Lib

fun holbuild_extra_outputs (_ : string list) = ();
val () = holbuild_extra_outputs ["cake.S", "config_enc_str.txt"];

Definition init_conf_def:
  init_conf =
    x64_config$x64_backend_config with
    <| source_conf := prim_src_config;
       clos_conf   := clos_to_bvl$default_config
                        with known_conf := SOME
                         <| inline_max_body_size := 8; inline_factor := 0;
                            initial_inline_factor := 0; val_approx_spt := LN |>;
       bvl_conf    := bvl_to_bvi$default_config with
                        <| inline_size_limit := 3; exp_cut := 200 |>;
       data_conf   :=
        (x64_config$x64_backend_config.data_conf with
           malloc_heap := T);
       word_to_word_conf :=
        (x64_config$x64_backend_config.word_to_word_conf with
           reg_alg := 0) |>
End

val init_conf_eq =
  init_conf_def |> SRULE [x64_configTheory.x64_backend_config_def,
                          backendTheory.prim_src_config_eq];

Theorem compiler_compiled =
  eval_cake_compile_x64_general
    { prefix               = ""
    , conf_def             = init_conf_eq
    , prog_def             = compiler_x64_prog_def
    , main_return          = false
    , output_filename      = "cake.S"
    , output_conf_filename = SOME "config_enc_str.txt" };

