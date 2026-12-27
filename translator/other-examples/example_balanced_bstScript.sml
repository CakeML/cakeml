(*
  This is a simple example of applying the translator to
  a balanced binary tree from HOL.
*)
Theory example_balanced_bst
Ancestors
  comparison balanced_map
Libs
  ml_translatorLib ml_progLib

val _ = register_type ``:('k,'v) balanced_map``;

val _ = cml_trans lookup_def;
val _ = cml_trans singleton_def;
val _ = cml_trans ratio_def;
val _ = cml_trans size_def;
val _ = cml_trans delta_def;
val _ = cml_trans balanceL_def;
val _ = cml_trans balanceR_def;
val _ = cml_trans insert_def;
val _ = cml_trans num_cmp_def;

(* Code to print the source, unverified *)
(* taken from the tutorial
fun get_current_prog() =
let
  val state = get_ml_prog_state()
  val state_thm =
    state |> ml_progLib.remove_snocs
          |> ml_progLib.clean_state
          |> get_thm
  val current_prog =
    state_thm
    |> concl
    |> strip_comb |> #2
    |> el 3
in current_prog end

astPP.enable_astPP();
get_current_prog();
*)

