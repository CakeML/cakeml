(*
  Demonstration of using ml_sptreeLib to translate the sptree functions.
*)
Theory ml_sptree_demo
Ancestors
  std_prelude sptree finite_map misc
Libs
  ml_translatorLib ml_sptreeLib

val _ = translation_extends "std_prelude";

(* num subtraction is to generate preconditions, not run-time checks *)
val _ = use_sub_check false;

(* translates all sptree functions; use translate_sptree_funs for a selection,
   e.g. translate_sptree_funs ["lookup","insert"] *)
val _ = ml_sptreeLib.translate_sptree ();

(* finite maps with key type :num or :int are implemented using sptrees *)
val _ = ml_sptreeLib.add_num_fmap ();
val _ = ml_sptreeLib.add_int_fmap ();

Definition count_def:
  count (m : num |-> num) k =
    case FLOOKUP m k of
    | NONE => fmap_update m k 1
    | SOME n => fmap_update m k (n + 1)
End

val _ = cml_trans count_def;

Definition move_def:
  move (m : int |-> 'a) k d =
    case FLOOKUP m k of
    | NONE => m
    | SOME x => fmap_update (m \\ k) (k + d) x
End

val _ = cml_trans move_def;

(* they also support equality tests, also as a part of other types *)

Definition same_def:
  same (m1 : num |-> num) (m2 : num |-> num) (n1 : int |-> 'a) n2 ⇔
    m1 = m2 ∧ n1 = n2
End

val _ = cml_trans same_def;

Datatype:
  table = <| names : num |-> num ; offsets : int |-> (num # bool) |>
End

Definition same_table_def:
  same_table (t1:table) t2 ⇔ t1 = t2
End

val _ = cml_trans same_table_def;
