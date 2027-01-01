(*
  Tests for ml_sptreeLib: finite maps that have :num or :int as the key type,
  e.g. turning them into sorted association lists.
*)
Theory ml_sptree_test
Ancestors
  std_prelude sptree finite_map comparison mlint misc ml_sptree
Libs
  preamble ml_translatorLib ml_sptreeLib

val _ = translation_extends "std_prelude";

val _ = add_num_fmap ();
val _ = add_int_fmap ();

(*----------------------------------------------------------------------*
   Translation of fmap_to_sorted_alist
 *----------------------------------------------------------------------*)

(* directly, for any type of values *)

Definition num_bindings_def:
  num_bindings (m : num |-> 'a) = fmap_to_sorted_alist num_cmp m
End

val num_bindings_v_thm = cml_trans num_bindings_def;

Definition int_bindings_def:
  int_bindings (m : int |-> 'a) = fmap_to_sorted_alist int_cmp m
End

val int_bindings_v_thm = cml_trans int_bindings_def;

(* there must be no preconditions, and no assumptions about the type of values *)
val _ = if null (hyp num_bindings_v_thm @ hyp int_bindings_v_thm) then () else
          failwith "unexpected assumptions in v_thm";

(* on a map that is constructed by the translated code *)

Definition num_build_def:
  num_build [] = (FEMPTY : num |-> 'a) ∧
  num_build ((k,v)::rest) = fmap_update (num_build rest) k v
End

val _ = cml_trans num_build_def;

Definition num_sort_def:
  num_sort (xs : (num # 'a) list) = fmap_to_sorted_alist num_cmp (num_build xs)
End

val _ = cml_trans num_sort_def;

Definition int_build_def:
  int_build [] = (FEMPTY : int |-> 'a) ∧
  int_build ((k,v)::rest) = fmap_update (int_build rest) k v
End

val _ = cml_trans int_build_def;

Definition int_sort_def:
  int_sort (xs : (int # 'a) list) = fmap_to_sorted_alist int_cmp (int_build xs)
End

val _ = cml_trans int_sort_def;

(* in combination with the other operations, and with both key types *)

Definition sum_nums_def:
  sum_nums [] = 0:num ∧
  sum_nums ((k,v)::rest) = k + v + sum_nums rest
End

val _ = cml_trans sum_nums_def;

Definition mixed_def:
  mixed (m : num |-> num) (n : int |-> (num |-> num)) k =
    case fmap_to_sorted_alist int_cmp (n \\ k) of
    | [] => sum_nums (fmap_to_sorted_alist num_cmp m)
    | ((i,m1)::rest) =>
        sum_nums (fmap_to_sorted_alist num_cmp (FUNION m1 m)) + LENGTH rest
End

val _ = cml_trans LENGTH;
val _ = cml_trans mixed_def;

(* intersection, and conversion to sptree *)

Definition num_inter_def:
  num_inter (m : num |-> 'a) (n : num |-> 'b) = fmap_to_spt (FINTER m n)
End

val _ = cml_trans num_inter_def;

Definition int_inter_def:
  int_inter (m : int |-> 'a) (n : int |-> 'b) =
    fmap_to_sorted_alist int_cmp (FINTER m n)
End

val _ = cml_trans int_inter_def;

(* values that do not support equality tests *)

Definition apply_all_def:
  apply_all [] x = [] ∧
  apply_all ((k:int,f:num -> num)::rest) x = f x :: apply_all rest x
End

val _ = cml_trans apply_all_def;

Definition apply_map_def:
  apply_map (m : int |-> (num -> num)) x =
    apply_all (fmap_to_sorted_alist int_cmp m) x
End

val _ = cml_trans apply_map_def;

(*----------------------------------------------------------------------*
   Datatypes that contain finite maps
 *----------------------------------------------------------------------*)

Datatype:
  test_config = <| set : num |-> unit ; map : num |-> bool list ; n : num |>
End

val _ = register_type “:test_config”;

(* there must be an IsTypeRep theorem for maps with key type :num ... *)
Theorem IsTypeRep_num_fmap_test = fetch_v_fun “:num |-> 'a” |> snd |> hd;

(* ... which must not be used for maps with key type :int *)
val _ = if null (snd (fetch_v_fun “:int |-> 'a”)) then () else
          failwith "unexpected IsTypeRep theorem";

Theorem IsTypeRep_test_config:
  IsTypeRep ML_SPTREE_TEST_TEST_CONFIG_v ML_SPTREE_TEST_TEST_CONFIG_TYPE
Proof
  irule (fetch_v_fun “:test_config” |> snd |> hd)
  \\ rpt $ irule_at Any IsTypeRep_num_fmap_test
  \\ rpt $ irule_at Any (fetch_v_fun “:'a list” |> snd |> hd)
  \\ simp [ml_translatorTheory.IsTypeRep_NUM_BOOL]
QED

(* pattern matching on constructors that have finite maps as arguments *)

val _ = patternMatchesSyntax.temp_enable_pmatch();

Datatype:
  test_prog = Skip | Call (num option) (num + num) (num |-> unit)
End

Definition dest_call_def:
  dest_call p =
    pmatch p of
    | Call NONE (INL n) live => SOME (n,live)
    | _ => NONE
End

val _ = cml_trans dest_call_def;

(*----------------------------------------------------------------------*
   Evaluation of the functions that implement fmap_to_sorted_alist
 *----------------------------------------------------------------------*)

fun check_eval tm = let
  val th = EVAL tm
  in if aconv (rhs (concl th)) T then () else
       (print_thm th; failwith "check_eval: unexpected result") end;

(* the first argument lists the expected bindings, and the second the order in
   which they are inserted *)

Definition num_ok_def:
  num_ok expected (keys : num list) ⇔
    num_fmap_to_alist
      (FOLDL (λt k. num_fmap_update t k (k + 1)) num_fmap_empty keys) =
    MAP (λk. (k,k + 1)) expected
End

val _ = check_eval “num_ok [] []”;
val _ = check_eval “num_ok [0] [0]”;
val _ = check_eval “num_ok [0;1;2;3;4;5;6;7;8] [5;3;8;0;1;7;2;6;4]”;
val _ = check_eval “num_ok [3;4] [4;3;4;3]”;
val _ = check_eval “num_ok [7;1000;1000000;4294967296] [1000000;7;4294967296;1000]”;

Definition int_ok_def:
  int_ok expected (keys : int list) ⇔
    int_fmap_to_alist
      (FOLDL (λt k. int_fmap_update t k (k + 1)) int_fmap_empty keys) =
    MAP (λk. (k,k + 1)) expected
End

val _ = check_eval “int_ok [] []”;
val _ = check_eval “int_ok [0] [0]”;
val _ = check_eval “int_ok [-1] [-1]”;
val _ = check_eval “int_ok [-3;-2;-1;0;1;2;3] [2;-1;0;3;-3;1;-2]”;
val _ = check_eval “int_ok [-9;-4;-2] [-4;-2;-9]”;
val _ = check_eval “int_ok [-5;5] [5;-5;5;-5]”;
val _ = check_eval
  “int_ok [-4294967296;-1000;7;1000000] [1000000;-1000;-4294967296;7]”;

(* deleted keys are not in the list *)
val _ = check_eval
  “num_fmap_to_alist (num_fmap_delete (num_fmap_update (num_fmap_update
     num_fmap_empty 6 T) 2 F) 6) = [(2,F)]”;
val _ = check_eval
  “int_fmap_to_alist (int_fmap_delete (int_fmap_update (int_fmap_update
     int_fmap_empty (-6) T) (-2) F) (-6)) = [(-2,F)]”;

(*----------------------------------------------------------------------*
   Translation of constants that are finite maps
 *----------------------------------------------------------------------*)

Definition num_const_def:
  num_const = FEMPTY |+ (3n,5n) |+ (0,1) |+ (7,2)
End

val _ = translate_num_fmap_const num_const_def;

(* the generated code consists of constructors only *)
val _ = let
  val prog = get_ml_prog_state () |> ml_progLib.get_prog
  val dec = prog |> listSyntax.dest_list |> fst |> last
  in if can (find_term (can (match_term “App _ _”))) dec
     then failwith "translate_num_fmap_const: function call in top-level val"
     else () end;

Definition num_const_lookup_def:
  num_const_lookup k = FLOOKUP num_const k
End

val num_const_lookup_v_thm = cml_trans num_const_lookup_def;

(*----------------------------------------------------------------------*
   The result of fmap_to_sorted_alist on some concrete finite maps
 *----------------------------------------------------------------------*)

Theorem num_sort_test:
  num_sort [(5,T); (0,F); (3,T); (5,F)] = [(0,F); (3,T); (5,T)]
Proof
  rewrite_tac [num_sort_def]
  \\ irule fmap_to_sorted_alist_unique
  \\ simp [TotOrd_num_cmp, num_cmp_def, num_build_def, FLOOKUP_UPDATE]
  \\ rw [AllCaseEqs()] \\ eq_tac \\ rw [] \\ simp []
QED

Theorem int_sort_test:
  int_sort [(5,T); (-7,F); (0,F); (-2,T); (5,F)] =
    [(-7,F); (-2,T); (0,F); (5,T)]
Proof
  rewrite_tac [int_sort_def]
  \\ irule fmap_to_sorted_alist_unique
  \\ simp [TotOrd_int_cmp, int_cmp_def, int_build_def, FLOOKUP_UPDATE]
  \\ rw [AllCaseEqs()] \\ eq_tac \\ rw [] \\ simp []
QED
