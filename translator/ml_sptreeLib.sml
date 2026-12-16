(*
  Functions for translating the functions of sptreeTheory. Functions that do
  arithmetic on keys are translated via their versions in ml_sptreeTheory.
*)
structure ml_sptreeLib :> ml_sptreeLib =
struct

open HolKernel boolLib bossLib ml_translatorLib;
open arithmeticTheory sptreeTheory ml_sptreeTheory;

val index_in_bounds_def = semanticPrimitivesTheory.index_in_bounds_def;

(* The translator picks the names of the side-condition and induction
   constants, so these are found via the hypotheses of its result. *)

fun head_const tm = fst (strip_comb tm);

fun fetch_def c = DB.fetch (current_theory ()) (fst (dest_const c) ^ "_def");

val is_precondition =
  same_const (prim_mk_const {Thy = "ml_translator", Name = "PRECONDITION"})
  o head_const;

fun side_def_of th =
  hyp th |> first is_precondition |> rand |> head_const |> fetch_def;

fun ind_def_of th =
  hyp th |> first (not o is_precondition) |> head_const |> fetch_def;

fun dest_side_def side_def = let
  val lhs_tm = side_def |> SPEC_ALL |> concl |> lhs
  in (lhs_tm, snd (strip_comb lhs_tm)) end;

(* lookup, insert, delete: the key is the first argument and decreases *)

fun prove_index_ind ind_def =
  prove(ind_def |> concl |> lhs,
    rewrite_tac [ind_def]
    \\ gen_tac \\ strip_tac
    \\ ho_match_mp_tac COMPLETE_INDUCTION \\ rpt strip_tac
    \\ last_x_assum irule
    \\ rw [] \\ first_x_assum irule \\ simp [DIV_LT_X]);

fun prove_smallnum_side bound side_def = let
  val (side_tm,args) = dest_side_def side_def
  val key_bound = numSyntax.mk_less (hd args, bound)
  in prove(list_mk_forall (args, mk_imp (key_bound, side_tm)),
    ho_match_mp_tac COMPLETE_INDUCTION \\ rpt strip_tac
    \\ rw [Once side_def]
    \\ fs [index_in_bounds_def, mlintTheory.smallnum_div_def,
           mlintTheory.smallnum_sub_def]
    \\ first_x_assum irule
    \\ simp [DIV_LT_X]) end;

fun prove_index_side smallnum_side side_def = let
  val (side_tm,args) = dest_side_def side_def
  in prove(list_mk_forall (args, mk_eq (side_tm, T)),
    ho_match_mp_tac COMPLETE_INDUCTION \\ rpt strip_tac
    \\ rw [Once side_def, smallnum_side]
    \\ simp [DIV_LT_X]) end;

(* eq must have the form: f k .. = if k < bound then f_smallnum k .. else .. *)
fun translate_index smallnum_def eq = let
  val bound = eq |> SPEC_ALL |> concl |> rhs |> dest_cond |> #1 |> rand
  val smallnum_side =
    translate smallnum_def |> side_def_of |> prove_smallnum_side bound
  val th = translate_no_ind eq
  val _ = ind_def_of th |> prove_index_ind |> update_precondition
  val _ = side_def_of th |> prove_index_side smallnum_side
          |> update_precondition
  in () end;

(* foldi *)

fun prove_foldi_inc_side side_def = let
  val (side_tm,args) = dest_side_def side_def
  val (i,inc,t) = (el 2 args, el 3 args, el 5 args)
  val i_plus_1 = numSyntax.mk_plus (i, numSyntax.term_of_int 1)
  val inc_bound = numSyntax.mk_leq (inc, i_plus_1)
  in prove(list_mk_forall (t :: butlast args, mk_imp (inc_bound, side_tm)),
    Induct
    \\ rw [Once side_def, index_in_bounds_def,
           mlintTheory.smallnum_add_def]) end;

fun translate_foldi () = let
  val foldi_inc_side =
    translate foldi_inc_def |> side_def_of |> prove_foldi_inc_side
  val side_def = translate foldi_eq |> side_def_of
  val (side_tm,args) = dest_side_def side_def
  val _ = prove(list_mk_forall (args, mk_eq (side_tm, T)),
                rw [side_def, foldi_inc_side, lrnext_le])
          |> update_precondition
  in () end;

(* supported functions: constant, theorems to translate, how to translate *)

fun const_of def =
  def |> SPEC_ALL |> CONJUNCTS |> hd |> SPEC_ALL |> concl |> lhs |> head_const;

fun plain def = (const_of def, [def], fn () => ignore (translate def));

fun index smallnum_def eq =
  (const_of eq, [smallnum_def, eq], fn () => translate_index smallnum_def eq);

val supported =
  [index lookup_smallnum_def lookup_eq,
   index insert_smallnum_def insert_eq,
   index delete_smallnum_def delete_eq,
   (const_of foldi_eq, [foldi_inc_def, foldi_eq], translate_foldi)] @
  map plain
   [mk_BN_def, mk_BS_def, lrnext_def, toAList_def,
    fromAList_def, fromList_def, list_to_num_set_def, list_insert_def,
    alist_insert_def, union_def, inter_def, inter_eq_def, difference_def,
    map_def, mapi0_def, mapi_def, filter_v_def, mk_wf_def, size_def,
    toListA_def, toList_def, spt_fold_def, spt_left_def, spt_right_def,
    spt_center_def, subspt_eq, spts_to_alist_add_pause_def,
    spts_to_alist_aux_def, spts_to_alist_def, toSortedAList_def];

(* list functions that the above depend on *)
val list_funs = map plain
  [listTheory.FOLDL, listTheory.REV_DEF, listTheory.REVERSE_REV];

fun find_fun tm =
  List.find (fn (c,_,_) => same_const c tm) (supported @ list_funs);

(* runs f x such that num subtraction gets no run-time checks *)
fun without_sub_check f x =
  if sub_generates_precondition () then f x else
    (use_sub_check false;
     Portable.finally (fn () => use_sub_check true) f x);

fun is_translated c = can lookup_v_thm c;

fun const_name c = fst (dest_const c);

fun translate_consts requested = let
  val done = ref ([]:term list)
  fun mem_const c = exists (same_const c)
  (* An existing translation of a function that was not requested is reused if
     all of defs have translations, i.e. if, say, insert was translated
     together with insert_smallnum. *)
  fun can_reuse c defs =
    not (mem_const c requested) andalso is_translated c andalso
    all (is_translated o const_of) defs
  fun translate_const tm =
    case find_fun tm of
      NONE => ()
    | SOME (c,defs,trans) =>
        if mem_const c (!done) orelse can_reuse c defs then () else let
          val consts = find_terms is_const (list_mk_conj (map concl defs))
          val _ = app translate_const (filter (not o same_const c) consts)
          val _ = if not (is_translated c) then () else
                    HOL_WARNING "ml_sptreeLib" "translate_sptree"
                      ("shadowing previous translation of " ^ const_name c)
          val _ = trans ()
          in done := c :: !done end
  in without_sub_check (app translate_const) requested end;

fun translate_sptree_funs names = let
  fun const_for name =
    case List.find (fn (c,_,_) => const_name c = name) supported of
      SOME (c,_,_) => c
    | NONE => failwith ("ml_sptreeLib: unsupported function: " ^ name)
  in translate_consts (map const_for names) end;

fun translate_sptree () = translate_consts (map #1 supported);

end
