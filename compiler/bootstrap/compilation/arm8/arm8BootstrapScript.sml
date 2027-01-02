(*
  Evaluation of the fused compiler into arm8 machine code.
*)
Theory arm8Bootstrap
Ancestors
  compiler_arm8Prog
Libs
  preamble eval_cake_compile_arm8Lib

Definition init_conf_def:
  init_conf =
    arm8_config$arm8_backend_config with
    <| source_conf := prim_src_config;
       clos_conf   := clos_to_bvl$default_config
                        with known_conf := SOME
                         <| inline_max_body_size := 8; inline_factor := 0;
                            initial_inline_factor := 0; val_approx_spt := LN |>;
       bvl_conf    := bvl_to_bvi$default_config with
                        <| inline_size_limit := 3; exp_cut := 200 |>;
       data_conf   :=
        (arm8_config$arm8_backend_config.data_conf with
           malloc_heap := T);
       word_to_word_conf :=
        (arm8_config$arm8_backend_config.word_to_word_conf with
           reg_alg := 0) |>
End

val init_conf_eq =
  init_conf_def |> SRULE [arm8_configTheory.arm8_backend_config_def,
                         backendTheory.prim_src_config_eq];

Theorem compiler_compiled =
  eval_cake_compile_arm8_general
    { prefix               = ""
    , conf_def             = init_conf_eq
    , prog_def             = compiler_arm8_prog_def
    , main_return          = false
    , output_filename      = "cake.S"
    , output_conf_filename = SOME "config_enc_str.txt" };
