(*
  Demonstration of using ml_sptreeLib to translate the sptree functions.
*)
Theory ml_sptree_demo
Ancestors
  std_prelude sptree
Libs
  ml_translatorLib ml_sptreeLib

val _ = translation_extends "std_prelude";

(* num subtraction is to generate side conditions, not run-time checks *)
val _ = use_sub_check false;

(* translates all sptree functions; use translate_sptree_funs for a selection,
   e.g. translate_sptree_funs ["lookup","insert"] *)
val _ = ml_sptreeLib.translate_sptree ();
