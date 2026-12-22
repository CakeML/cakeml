(*
  Abstract translation of functions over expressions. This theory can be built
  in parallel with parTreeProg.
*)
Theory parExprProg
Ancestors
  list ml_translator parTypesProg
Libs
  ml_translatorLib

val _ = abs_translation_extends ["parTypesProg"];

(* parTreeProg has a different function with this name *)
Definition aux_def:
  aux [] acc = acc ∧
  aux (n::ns) acc = aux ns (n + acc:num)
End

Definition eval_def:
  eval (Num n) = n ∧
  eval (Add x y) = eval x + eval y ∧
  eval (Sum xs) = aux (evals xs) 0 ∧
  evals [] = [] ∧
  evals (x::xs) = eval x :: evals xs
End

(* a value, i.e. not a function *)
Definition some_expr_def:
  some_expr = Add (Num 5) (Sum [Num 1; Num 2])
End

Definition eval_rev_def:
  eval_rev xs = aux (REV (evals xs) []) (eval some_expr)
End

val r = cml_abs_trans aux_def;
val r = cml_abs_trans eval_def;
val r = cml_abs_trans some_expr_def;
(* a function that is also translated in parTreeProg *)
val r = cml_abs_trans listTheory.REV_DEF;
val r = cml_abs_trans eval_rev_def;

(* Strict abstract mode does not allow translation of new types, updates of
   the program or concretisation. *)

Definition unwrap_def:
  unwrap (Unregistered n) = n
End

fun should_fail name f x =
  case total f x of
    NONE => print ("Failed as expected: " ^ name ^ "\n")
  | SOME _ => failwith ("should have failed: " ^ name);

val _ = should_fail "unregistered type" cml_abs_trans unwrap_def;
val _ = should_fail "abs_register_type" abs_register_type ``:unregistered``;
val _ = should_fail "abs_register_exn_type" abs_register_exn_type ``:unregistered``;
val _ = should_fail "register_type" register_type ``:unregistered``;
val _ = should_fail "cml_trans" cml_trans unwrap_def;
val _ = should_fail "concretise" concretise [``eval``];
val _ = should_fail "ml_prog_update" ml_prog_update (ml_progLib.open_module "M");
