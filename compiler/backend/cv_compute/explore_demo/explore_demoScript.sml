(*
  Demo of the compiler explorer run inside the logic: compiles a small
  program (on top of the basis library) and writes selected intermediate
  forms to text files.
*)
Theory explore_demo
Ancestors
  basisProg_cv x64_config
Libs
  preamble basis eval_cake_compile_x64Lib

Definition demo_prog_def:
  demo_prog = basis ++ ^(parse_topdecs ‘
    fun fib n = if n < 2 then n else fib (n - 1) + fib (n - 2);
    fun sum_list xs = List.foldl (fn x => fn acc => x + acc) 0 xs;
    val _ = print (Int.toString (fib 20 + sum_list [1, 2, 3]) ^ "\n");’)
End

(* Every intermediate form of fib, from closLang down to labLang. Without
   the funs filter, the output would include every function of the basis
   library at each of the compiler's passes. *)
val _ = eval_cake_explore_x64
  { conf_def        = x64_configTheory.x64_backend_config_def,
    prog_def        = demo_prog_def,
    langs           = [],
    passes          = [],
    funs            = ["fib"],
    output_filename = "fib_explore.txt" };

(* Only sum_list, and only in the bvi and word languages, after the
   passes whose names contain "inline" or "word_alloc". *)
val _ = eval_cake_explore_x64
  { conf_def        = x64_configTheory.x64_backend_config_def,
    prog_def        = demo_prog_def,
    langs           = ["bvi", "word"],
    passes          = ["inline", "word_alloc"],
    funs            = ["sum_list"],
    output_filename = "sum_list_explore.txt" };
