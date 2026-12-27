(*
  Abstract translation of functions over trees. This theory can be built in
  parallel with parExprProg.
*)
Theory parTreeProg
Ancestors
  list ml_translator parTypesProg
Libs
  ml_translatorLib

val _ = abs_translation_extends ["parTypesProg"];

(* parExprProg has a different function with this name *)
Definition aux_def:
  aux Leaf acc = acc ∧
  aux (Node l x r) acc = aux l (x :: aux r acc)
End

Definition flatten_def:
  flatten t = aux t []
End

Definition insert_def:
  insert le x Leaf = Node Leaf x Leaf ∧
  insert le x (Node l y r) =
    if le x y then Node (insert le x l) y r else Node l y (insert le x r)
End

Definition build_def:
  build le [] = Leaf ∧
  build le (x::xs) = insert le x (build le xs)
End

Definition tree_sort_def:
  tree_sort le xs = flatten (build le xs)
End

(* uses equality on a type variable *)
Definition occurs_def:
  occurs x Leaf = F ∧
  occurs x (Node l y r) = (x = y ∨ occurs x l ∨ occurs x r)
End

Definition occurs_num_def:
  occurs_num (n:num) t = (occurs n t ∧ size_of t < 1000)
End

(* has a precondition *)
Definition root_def:
  root (Node l x r) = x
End

Definition root_or_def:
  root_or d t = if size_of t = 0 then d else root t
End

(* mutual recursion *)
Definition even_odd_depth_def:
  even_depth Leaf = T ∧
  even_depth (Node l x r) = odd_depth l ∧
  odd_depth Leaf = F ∧
  odd_depth (Node l x r) = even_depth l
End

(* recursive, and calls another abstract translation under a let *)
Definition flatten_all_def:
  flatten_all [] = ([], 0n) ∧
  flatten_all (t::ts) =
    let (xs, n) = flatten_all ts in (flatten t ++ xs, n + 1)
End

(* a function that is also translated in parExprProg *)
val r = cml_abs_trans listTheory.REV_DEF;

Definition rev_flatten_def:
  rev_flatten t = REV (flatten t) []
End

val r = cml_abs_trans aux_def;
val r = cml_abs_trans flatten_def;
val r = cml_abs_trans insert_def;
val r = cml_abs_trans build_def;
val r = cml_abs_trans tree_sort_def;
val r = cml_abs_trans flatten_all_def;
val r = cml_abs_trans occurs_def;
val r = cml_abs_trans occurs_num_def;
val r = cml_abs_trans_pre "root_pre" root_def;
val r = cml_abs_trans_pre "root_or_pre" root_or_def;
val r = cml_abs_trans even_odd_depth_def;
val r = cml_abs_trans rev_flatten_def;

Theorem root_or_pre[local]:
  root_or_pre d t
Proof
  Cases_on ‘t’
  \\ simp [fetch "-" "root_or_pre_def", fetch "-" "root_pre_def", size_of_def]
QED

val _ = update_precondition root_or_pre;
