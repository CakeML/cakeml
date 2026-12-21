(*
  Turns the abstract translations in this directory into one CakeML program.
*)
Theory parMergedProg
Ancestors
  list ml_translator parTypesProg parBothProg
Libs
  ml_translatorLib ml_progLib

(* this also loads the theories that parBothProg extends *)
val _ = translation_extends "parBothProg";

val _ = ml_prog_update (open_module "Merged");

(* concretise a few functions, and what they need, before the rest *)
val _ = concretise [``rev_flatten``, ``eval``];
val _ = concretise_all ();

(* new functions can refer to the concretised ones *)
Definition test_merged_def:
  test_merged xs t =
    (sorted_evals (some_expr::xs), occurs_num 3 t, root_or 2 t, even_depth t)
End

val r = translate test_merged_def;

val _ = ml_prog_update (close_module NONE);

(* no assumptions are left in the certificate theorems, except for EqualityType
   assumptions and preconditions *)
val _ = let
  fun is_ok tm = can (match_term ``EqualityType a``) tm orelse
                 can (match_term ``PRECONDITION b``) tm
  fun check name = let
    val th = fetch "-" (name ^ "_v_thm") |> UNDISCH_ALL
    in if all is_ok (hyp th) then ()
       else failwith ("unexpected assumption in " ^ name ^ "_v_thm") end
  in app check ["aux", "flatten", "flatten_all", "insert", "build", "tree_sort",
                "occurs", "occurs_num", "root", "root_or", "even_depth",
                "odd_depth", "rev", "rev_flatten", "eval", "evals", "some_expr",
                "eval_rev", "sorted_evals", "test_merged"] end;

(* The two functions called aux are both in the program, but there is only one
   copy of rev. *)
val _ = let
  val decs = get_prog (get_ml_prog_state ()) |> listSyntax.dest_list |> fst
  val inner = last decs |> rand |> listSyntax.dest_list |> fst
  fun count name = let
    val name_tm = mlstringSyntax.mk_mlstring name
    in length (filter (fn d => can (find_term (aconv (astSyntax.mk_Pvar name_tm))) d
                               orelse
                               astSyntax.is_Dletrec d andalso
                               can (find_term (fn tm => pairSyntax.is_pair tm andalso
                                                        aconv (rand (rator tm)) name_tm)) d)
                      inner) end
  fun check (name,n) =
    if count name = n then () else
      failwith ("expected " ^ int_to_string n ^ " declaration(s) of " ^ name ^
                ", but there are " ^ int_to_string (count name))
  in app check [("aux",2),("rev",1),("eval",1),("tree_sort",1),("size_of",0)] end;

Theorem parMerged_Decls =
  get_Decls_thm (get_ml_prog_state ());
