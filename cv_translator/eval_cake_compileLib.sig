
signature eval_cake_compileLib =
sig

  include Abbrev

  type arch_thms =
    { default_config_def       : thm
    , to_livesets_def          : thm
    , compile_cake_def         : thm
    , compile_cake_imp         : thm
    , compile_cake_explore_def : thm
    , cv_export_def            : thm }

  type comp_input =
    { prefix               : string
    , conf_def             : thm
    , prog_def             : thm
    , main_return          : bool
    , output_filename      : string
    , output_conf_filename : string option }

  type explore_input =
    { conf_def        : thm
    , prog_def        : thm
    , langs           : string list
    , passes          : string list
    , funs            : string list
    , output_filename : string }

  val eval_cake_compile :
    arch_thms -> string -> thm -> string -> thm

  val eval_cake_compile_with_conf :
    arch_thms -> string -> thm -> thm -> string -> thm

  val eval_cake_compile_general :
    arch_thms -> comp_input -> thm

  val eval_cake_explore :
    arch_thms -> explore_input -> unit

end
