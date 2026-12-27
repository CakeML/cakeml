(*
  This is a simple example of applying the translator to a
  functional version of quick sort.
*)
Theory example_qsort
Ancestors
  ninetyOne arithmetic list sorting regexpMatch
Libs
  ml_translatorLib

(* qsort *)

val res = cml_trans APPEND;
val res = cml_trans PART_DEF;
val res = cml_trans PARTITION_DEF;
val res = cml_trans QSORT_DEF;

