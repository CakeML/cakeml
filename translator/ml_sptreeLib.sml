(*
  Functions for translating the functions of sptreeTheory. Functions that do
  arithmetic on keys are translated via their versions in ml_sptreeTheory.
  Also teaches the translator to implement finite maps that have :num or :int
  as the key type using the translations of the sptree functions.
*)
structure ml_sptreeLib :> ml_sptreeLib =
struct

open HolKernel boolLib bossLib ml_translatorLib;
open arithmeticTheory sptreeTheory ml_sptreeTheory;

val index_in_bounds_def = semanticPrimitivesTheory.index_in_bounds_def;

fun head_const tm = fst (strip_comb tm);

fun dest_pre_def pre_def = let
  val lhs_tm = pre_def |> SPEC_ALL |> concl |> lhs
  in (lhs_tm, snd (strip_comb lhs_tm)) end;

(* lookup, insert, delete: the key is the first argument and decreases *)

fun prove_smallnum_pre bound pre_def = let
  val (pre_tm,args) = dest_pre_def pre_def
  val key_bound = numSyntax.mk_less (hd args, bound)
  in prove(list_mk_forall (args, mk_imp (key_bound, pre_tm)),
    ho_match_mp_tac COMPLETE_INDUCTION \\ rpt strip_tac
    \\ rw [Once pre_def]
    \\ fs [index_in_bounds_def, mlintTheory.smallnum_div_def,
           mlintTheory.smallnum_sub_def]
    \\ first_x_assum irule
    \\ simp [DIV_LT_X]) end;

fun prove_index_pre smallnum_pre pre_def = let
  val (pre_tm,args) = dest_pre_def pre_def
  in prove(list_mk_forall (args, mk_eq (pre_tm, T)),
    ho_match_mp_tac COMPLETE_INDUCTION \\ rpt strip_tac
    \\ rw [Once pre_def, smallnum_pre]
    \\ simp [DIV_LT_X]) end;

(* the precondition of a function f is named f_pre *)
fun pre_name def =
  (def |> SPEC_ALL |> CONJUNCTS |> hd |> SPEC_ALL |> concl |> lhs
       |> head_const |> dest_const |> fst) ^ "_pre";

(* eq must have the form: f k .. = if k < bound then f_smallnum k .. else .. *)
fun translate_index smallnum_def eq = let
  val bound = eq |> SPEC_ALL |> concl |> rhs |> dest_cond |> #1 |> rand
  val smallnum_pre =
    cml_trans_pre (pre_name smallnum_def) smallnum_def
    |> prove_smallnum_pre bound
  val _ = cml_trans_pre (pre_name eq) eq |> prove_index_pre smallnum_pre
          |> update_precondition
  in () end;

(* foldi *)

fun prove_foldi_inc_pre pre_def = let
  val (pre_tm,args) = dest_pre_def pre_def
  val (i,inc,t) = (el 2 args, el 3 args, el 5 args)
  val i_plus_1 = numSyntax.mk_plus (i, numSyntax.term_of_int 1)
  val inc_bound = numSyntax.mk_leq (inc, i_plus_1)
  in prove(list_mk_forall (t :: butlast args, mk_imp (inc_bound, pre_tm)),
    Induct
    \\ rw [Once pre_def, index_in_bounds_def,
           mlintTheory.smallnum_add_def]) end;

fun translate_foldi () = let
  val foldi_inc_pre =
    cml_trans_pre "foldi_inc_pre" foldi_inc_def |> prove_foldi_inc_pre
  val pre_def = cml_trans_pre "foldi_pre" foldi_eq
  val (pre_tm,args) = dest_pre_def pre_def
  val _ = prove(list_mk_forall (args, mk_eq (pre_tm, T)),
                rw [pre_def, foldi_inc_pre, lrnext_le])
          |> update_precondition
  in () end;

(* spts_to_alist_aux: its induction theorem uses isEmpty, i.e. it does not match
   spts_to_alist_aux_eq, so the precondition is proved by induction on the list *)

fun translate_spts_to_alist_aux () = let
  val pre_def = cml_trans_pre "spts_to_alist_aux_pre" spts_to_alist_aux_eq
  val (pre_tm,args) = dest_pre_def pre_def
  val xs = el 2 args
  val args = xs :: filter (not o aconv xs) args
  val _ = prove(list_mk_forall (args, mk_eq (pre_tm, T)),
                Induct \\ rw [Once pre_def])
          |> update_precondition
  in () end;

(* supported functions: constant, theorems to translate, how to translate *)

fun const_of def =
  def |> SPEC_ALL |> CONJUNCTS |> hd |> SPEC_ALL |> concl |> lhs |> head_const;

fun plain def = (const_of def, [def], fn () => ignore (cml_trans def));

fun index smallnum_def eq =
  (const_of eq, [smallnum_def, eq], fn () => translate_index smallnum_def eq);

val supported =
  [index lookup_smallnum_def lookup_eq,
   index insert_smallnum_def insert_eq,
   index delete_smallnum_def delete_eq,
   (const_of foldi_eq, [foldi_inc_def, foldi_eq], translate_foldi),
   (const_of spts_to_alist_aux_eq, [spts_to_alist_aux_eq],
    translate_spts_to_alist_aux)] @
  map plain
   [mk_BN_def, mk_BS_def, lrnext_def, toAList_def,
    fromAList_def, fromList_def, list_to_num_set_def, list_insert_def,
    alist_insert_def, union_def, inter_def, inter_eq_def, difference_def,
    map_def, mapi0_def, mapi_def, filter_v_def, mk_wf_def, size_def,
    toListA_def, toList_def, spt_fold_def, spt_left_def, spt_right_def,
    spt_center_def, subspt_eq, is_LN_def,
    spts_to_alist_add_pause_def, spts_to_alist_def, toSortedAList_def];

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

(* translates the functions in requested, and makes sure that the functions in
   needed, and those that they depend on, have translations *)
fun translate_consts requested needed = let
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
  in without_sub_check (app translate_const) (requested @ needed) end;

fun const_for name =
  case List.find (fn (c,_,_) => const_name c = name) supported of
    SOME (c,_,_) => c
  | NONE => failwith ("ml_sptreeLib: unsupported function: " ^ name);

fun translate_sptree_funs names = translate_consts (map const_for names) [];

fun translate_sptree () = translate_consts (map #1 supported) [];

(* proves EqualityType a ==> EqualityType inv, where inv is for type ty with type
   variable 'a, using the registered lemmas about the constants in inv;
   EqualityType_rule is not used, since it loops on goals with assumptions *)
fun prove_EqualityType ty = let
  val inv = get_type_inv ty
  val mk_EqualityType = ml_translatorSyntax.mk_EqualityType
  fun is_relevant th = let
    val inv1 = th |> concl |> strip_imp |> snd
                  |> ml_translatorSyntax.dest_EqualityType
    in can (find_term (same_const (head_const inv1))) inv end
    handle HOL_ERR _ => false
  in prove(mk_imp (mk_EqualityType (get_type_inv alpha), mk_EqualityType inv),
           metis_tac (filter is_relevant (eq_lemmas ()))) end;

(* finite maps; aux_defs are the functions that defs depend on, in addition to
   the sptree functions; ops_thm is a conjunction of implications, one for each
   of the definitions, from the certificate of the defined function to the
   certificate of the corresponding operation on finite maps, starting with
   FEMPTY; eq_thm gives EqualityType for finite maps from EqualityType for
   rep_ty *)

fun add_fmap rep_ty aux_defs defs ops_thm eq_thm = let
  val _ = translate_consts [] (map const_for
            ["lookup","insert","delete","union","difference","inter",
             "toSortedAList"])
  val _ = app (ignore o cml_trans) aux_defs
  val fmap_v_thms = map2 MATCH_MP (CONJUNCTS ops_thm) (map cml_trans defs)
  val fmap_inv = hd fmap_v_thms |> concl |> rator |> rator
  val _ = add_type_inv fmap_inv rep_ty
  val _ = prove_EqualityType rep_ty |> UNDISCH |> MATCH_MP eq_thm
          |> DISCH_ALL |> store_eq_thm
  in app (ignore o add_user_proved_v_thm) fmap_v_thms end;

(* defines NUM_FMAP_v, which maps finite maps to values, and stores its
   IsTypeRep theorem for use by fetch_v_fun. The first argument of NUM_FMAP_v is
   for the keys. It is not used, but fetch_v_fun expects one argument for each
   argument of the type operator. *)

fun define_num_fmap_v () = let
  val fmap_ty = finite_mapSyntax.mk_fmap_ty (numSyntax.num, alpha)
  val (spt_v,spt_reps) = fetch_v_fun “:'a spt”
  val a_v = rand spt_v
  val v_ty = snd (dom_rng (type_of a_v))
  val k_v = mk_var("k_v", numSyntax.num --> v_ty)
  val m = mk_var("m", fmap_ty)
  val fmap_to_spt_tm = prim_mk_const {Thy = "misc", Name = "fmap_to_spt"}
  val NUM_FMAP_v = mk_var("NUM_FMAP_v",
    type_of k_v --> type_of a_v --> fmap_ty --> v_ty)
  val def = new_definition("NUM_FMAP_v_def",
    mk_eq (list_mk_comb (NUM_FMAP_v, [k_v,a_v,m]),
           mk_comb (spt_v, mk_comb (fmap_to_spt_tm, m))))
  val rep = def |> SPEC_ALL |> concl |> lhs |> rator
  val mk_rep = ml_translatorSyntax.mk_IsTypeRep
  in store_eq_thm (prove(
       mk_imp (mk_rep (a_v, get_type_inv alpha), mk_rep (rep, get_type_inv fmap_ty)),
       disch_tac
       \\ CONV_TAC (RATOR_CONV (RAND_CONV (REWR_CONV (GSYM ETA_AX))))
       \\ rewrite_tac [def]
       \\ match_mp_tac IsTypeRep_num_fmap
       \\ match_mp_tac (hd spt_reps)
       \\ asm_rewrite_tac [])) end;

fun add_num_fmap () =
  (add_fmap “:'a spt” []
     [num_fmap_empty_def, num_fmap_lookup_def, num_fmap_update_def,
      num_fmap_delete_def, num_fmap_union_def, num_fmap_diff_def,
      num_fmap_inter_def, num_fmap_to_alist_def]
     num_fmap_ops EqualityType_num_fmap;
   ignore (add_user_proved_v_thm
     (MATCH_MP num_fmap_to_spt_thm (cml_trans num_fmap_to_spt_def)));
   ignore (define_num_fmap_v ()));

fun translate_num_fmap_const def = let
  val c = def |> concl |> lhs
  val (_,val_ty) = finite_mapSyntax.dest_fmap_ty (type_of c)
  val fmap_to_spt_tm =
    mk_thy_const {Thy = "misc", Name = "fmap_to_spt",
                  Ty = type_of c --> mk_thy_type {Thy = "sptree", Tyop = "spt",
                                                  Args = [val_ty]}}
  val lemma = mk_comb (fmap_to_spt_tm, c)
    |> (RAND_CONV (REWR_CONV def) THENC REWRITE_CONV [miscTheory.fmap_to_spt_thm]
        THENC computeLib.EVAL_CONV)
  val spt_name = fst (dest_const c) ^ "_spt"
  val spt_tm = lemma |> concl |> rhs
  val spt_def = new_definition (spt_name ^ "_def",
    mk_eq (mk_var (spt_name, type_of spt_tm), spt_tm))
  in ignore (add_user_proved_v_thm
       (MATCH_MP (MATCH_MP num_fmap_const (TRANS spt_def (SYM lemma)))
          (cml_trans spt_def))) end;

fun add_int_fmap () =
  add_fmap “:'a spt # 'a spt”
    [int_fmap_nonneg_alist_def, int_fmap_add_neg_alist_def]
    [int_fmap_empty_def, int_fmap_lookup_def, int_fmap_update_def,
     int_fmap_delete_def, int_fmap_union_def, int_fmap_diff_def,
     int_fmap_inter_def, int_fmap_to_alist_def]
    int_fmap_ops EqualityType_int_fmap;

end
