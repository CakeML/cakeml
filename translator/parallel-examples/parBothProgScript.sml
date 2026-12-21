(*
  An abstract translation that extends two independent abstract translations.
*)
Theory parBothProg
Ancestors
  list ml_translator parTypesProg parTreeProg parExprProg
Libs
  ml_translatorLib

val _ = abs_translation_extends ["parTreeProg", "parExprProg"];

Definition sorted_evals_def:
  sorted_evals xs = tree_sort (λx y. x ≤ y) (evals xs)
End

val r = abs_translate sorted_evals_def;

(* There are two functions called aux. It is not possible to refer to the one in
   parTreeProg, because the one in parExprProg hides it. *)

Definition use_hidden_aux_def:
  use_hidden_aux t = parTreeProg$aux t [1:num]
End

val _ = case total abs_translate use_hidden_aux_def of
          NONE => ()
        | SOME _ => failwith "should have failed: use of hidden aux";
