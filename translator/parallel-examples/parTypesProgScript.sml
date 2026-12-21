(*
  The translations in this directory all extend this theory, which translates
  the types that they use.
*)
Theory parTypesProg
Ancestors
  list ml_translator std_prelude
Libs
  ml_translatorLib

val _ = translation_extends "std_prelude";

Datatype:
  tree = Leaf | Node tree 'a tree
End

Datatype:
  expr = Num num | Add expr expr | Sum (expr list)
End

Datatype:
  unregistered = Unregistered num
End

val _ = register_type ``:'a tree``;
val _ = register_type ``:expr``;

Definition size_of_def:
  size_of Leaf = 0 ∧
  size_of (Node l x r) = size_of l + 1 + size_of r : num
End

val r = translate size_of_def;
