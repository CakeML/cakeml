(*
  This module contains CakeML code implementing a functional map type
  using a self-balancing binary tree.
*)
Theory MapProg
Libs
  preamble ml_translatorLib ml_progLib basisFunctionsLib
Ancestors
  ml_translator balanced_map ArrayProg

val _ = translation_extends "ArrayProg";

val _ = (use_full_type_names := false);
val _ = register_type ``:('a,'b) balanced_map$balanced_map``;
val _ = (use_full_type_names := true);

val _ = (use_full_type_names := false);
val _ = register_type ``:('a,'b) mlmap$map``;
val _ = (use_full_type_names := true);

val _ = ml_prog_update open_local_block;

val _ = next_ml_names := ["size", "singleton"];
val _ = cml_trans size_def;
val _ = cml_trans singleton_def;

(* Helpers *)
val _ = cml_trans ratio_def;
val _ = cml_trans delta_def;
val _ = cml_trans balanceL_def;
val _ = cml_trans balanceR_def;
val _ = cml_trans_pre "deletefindmax_pre" deleteFindMax_def;

Theorem deleteFindmax_pre_thm[local]:
  !m. m ≠ Tip ⇒ deletefindmax_pre m
Proof
  ho_match_mp_tac deleteFindMax_ind >>
  ONCE_REWRITE_TAC [theorem "deletefindmax_pre_def"] >>
  rw [] >>
  ONCE_REWRITE_TAC [theorem "deletefindmax_pre_def"] >>
  rw [] >>
  metis_tac []
QED
val _ = update_precondition deleteFindmax_pre_thm;

val _ = cml_trans_pre "deletefindmin_pre" deleteFindMin_def;

Theorem deleteFindmin_pre_thm[local]:
  !m. m ≠ Tip ⇒ deletefindmin_pre m
Proof
  ho_match_mp_tac deleteFindMin_ind >>
  ONCE_REWRITE_TAC [theorem "deletefindmin_pre_def"] >>
  rw [] >>
  ONCE_REWRITE_TAC [theorem "deletefindmin_pre_def"] >>
  rw [] >>
  metis_tac []
QED
val _ = update_precondition deleteFindmin_pre_thm;

val _ = cml_trans_pre "glue_pre" glue_def;

Theorem glue_pre_thm[local]:
  !m n. glue_pre m n
Proof
  rw [fetch "-" "glue_pre_def"] >>
  metis_tac [deleteFindmin_pre_thm, deleteFindmax_pre_thm,
             balanced_map_distinct]
QED
val _ = update_precondition glue_pre_thm;

val _ = cml_trans trim_help_greater_def;
val _ = cml_trans trim_help_lesser_def;
val _ = cml_trans trim_help_middle_def;
val _ = cml_trans trim_def;
val _ = cml_trans insertMin_def;
val _ = cml_trans insertMax_def;
val _ = cml_trans bin_def;
val _ = cml_trans link_def;
val _ = cml_trans link2_def;
val _ = cml_trans filterLt_help_def;
val _ = cml_trans filterLt_def;
val _ = cml_trans filterGt_help_def;
val _ = cml_trans filterGt_def;
val _ = cml_trans insertR_def;
val _ = cml_trans hedgeUnion_def;
val _ = next_ml_names := ["lookup"];
val _ = cml_trans lookup_def;
val _ = cml_trans hedgeUnionWithKey_def;
val _ = cml_trans splitLookup_def;
val _ = cml_trans submap'_def;

(* Exported functions *)
val _ = next_ml_names :=
  ["null", "member", "empty", "insert", "delete",
   "union", "unionWithKey", "unionWith", "foldrWithKey",
   "toAscList", "compare", "mapWithKey", "map", "isSubmapOfBy",
   "isSubmapOf", "fromList", "filterWithKey", "filter", "all",
   "exists"];
val _ = cml_trans null_def;
val _ = cml_trans member_def;
val _ = cml_trans empty_def;
val _ = cml_trans insert_def;
val _ = cml_trans delete_def;
val _ = cml_trans union_def;
val _ = cml_trans unionWithKey_def;
val _ = cml_trans unionWith_def;
val _ = cml_trans foldrWithKey_def;
val _ = cml_trans toAscList_def;
val _ = cml_trans compare_def;
val _ = cml_trans mapWithKey_def;
val _ = cml_trans map_def;
val _ = cml_trans isSubmapOfBy_def;
val _ = cml_trans isSubmapOf_def;
val _ = cml_trans fromList_def;
val _ = cml_trans filterWithKey_def;
val _ = cml_trans filter_def;
val _ = cml_trans every_def;
val _ = cml_trans exists_def;

val _ = ml_prog_update open_local_in_block;

val _ = ml_prog_update (open_module "Map");

(* provides the Map.map name for the map type *)
val _ = ml_prog_update (add_dec
  ``Dtabbrev NoLocs [«'a»;«'b»] «map»
             (Atapp [Atvar «'a»; Atvar «'b»] (Short «map»))`` I);

val _ = next_ml_names := ["diff"];
val mlmap_diff_v_thm = cml_trans mlmapTheory.diff_def;
val _ = next_ml_names := ["lookup"];
val mlmap_lookup_v_thm = cml_trans mlmapTheory.lookup_def;
val _ = next_ml_names := ["member"];
val _ = cml_trans mlmapTheory.member_def;
val _ = next_ml_names := ["insert"];
val mlmap_insert_v_thm = cml_trans mlmapTheory.insert_def;
val _ = next_ml_names := ["delete"];
val mlmap_delete_v_thm = cml_trans mlmapTheory.delete_def;
val _ = next_ml_names := ["null"];
val _ = cml_trans mlmapTheory.null_def;
val _ = next_ml_names := ["size"];
val _ = cml_trans mlmapTheory.size_def;
val _ = next_ml_names := ["empty"];
val _ = cml_trans mlmapTheory.empty_def;
val _ = next_ml_names := ["singleton"];
val _ = cml_trans mlmapTheory.singleton_def;
val _ = next_ml_names := ["union"];
val mlmap_union_v_thm = cml_trans mlmapTheory.union_def;
val _ = next_ml_names := ["unionWith"];
val _ = cml_trans mlmapTheory.unionWith_def;
val _ = next_ml_names := ["unionWithKey"];
val _ = cml_trans mlmapTheory.unionWithKey_def;
val _ = next_ml_names := ["foldrWithKey"];
val _ = cml_trans mlmapTheory.foldrWithKey_def;
val _ = next_ml_names := ["map"];
val _ = cml_trans mlmapTheory.map_def;
val _ = next_ml_names := ["mapWithKey"];
val _ = cml_trans mlmapTheory.mapWithKey_def;
val _ = next_ml_names := ["toAscList"];
val mlmap_toAscList_v_thm = cml_trans mlmapTheory.toAscList_def;
val _ = next_ml_names := ["fromList"];
val _ = cml_trans mlmapTheory.fromList_def;
val _ = next_ml_names := ["isSubmapBy"];
val _ = cml_trans mlmapTheory.isSubmapBy_def;
val _ = next_ml_names := ["isSubmap"];
val _ = cml_trans mlmapTheory.isSubmap_def;
val _ = next_ml_names := ["all"];
val _ = cml_trans mlmapTheory.all_def;
val _ = next_ml_names := ["exists"];
val _ = cml_trans mlmapTheory.exists_def;
val _ = next_ml_names := ["filterWithKey"];
val _ = cml_trans mlmapTheory.filterWithKey_def;
val _ = next_ml_names := ["filter"];
val _ = cml_trans mlmapTheory.filter_def;
val _ = next_ml_names := ["compare"];
val _ = cml_trans mlmapTheory.compare_def;

val _ = ml_prog_update (close_module NONE);

(* this is here so that the type name is accessible without the full name *)
val _ = ml_prog_update (add_dec
  ``Dtabbrev NoLocs [«'a»;«'b»] «map»
             (Atapp [Atvar «'a»; Atvar «'b»] (Short «map»))`` I);

val _ = ml_prog_update close_local_block;

(*----------------------------------------------------------------------*
   general tooling for adding mlmap support for fmaps
 *----------------------------------------------------------------------*)

Definition FMAP_TYPE_def:
  FMAP_TYPE cmp a b f v =
    ∃m. mlmap$map_ok m ∧ mlmap$to_fmap m = f ∧ MAP_TYPE a b m v ∧
        mlmap$cmp_of m = cmp
End

Theorem MAP_TYPE_empty_IMP_FMAP_TYPE[local]:
  MAP_TYPE a b (mlmap$empty cmp) v ∧ TotOrd cmp ⇒
  FMAP_TYPE cmp a b FEMPTY v
Proof
  rw [FMAP_TYPE_def]
  \\ last_x_assum $ irule_at Any
  \\ fs [mlmapTheory.empty_thm]
QED

Theorem IMP_FMAP_TYPE_FLOOKUP[local]:
  (MAP_TYPE b a --> b --> OPTION_TYPE a) mlmap$lookup v ⇒
  (FMAP_TYPE cmp b a --> b --> OPTION_TYPE a) FLOOKUP v
Proof
  fs [ml_translatorTheory.Arrow_def,FMAP_TYPE_def,
      ml_translatorTheory.AppReturns_def]
  \\ rw [] \\ simp [GSYM (mlmapTheory.lookup_thm)]
QED

Theorem IMP_FMAP_TYPE_FUPDATE[local]:
  (MAP_TYPE b a --> (b:'a -> v -> bool) --> a --> MAP_TYPE b a) mlmap$insert v ⇒
  (FMAP_TYPE cmp b a --> b --> a --> FMAP_TYPE cmp b a) fmap_update v
Proof
  fs [ml_translatorTheory.Arrow_def,FMAP_TYPE_def,
      ml_translatorTheory.AppReturns_def] \\ rw []
  \\ fs [fmap_update_def]
  \\ last_x_assum drule \\ strip_tac
  \\ first_x_assum $ qspecl_then [‘refs’,‘po’] strip_assume_tac \\ fs []
  \\ first_x_assum $ irule_at Any \\ rw []
  \\ last_x_assum drule \\ strip_tac
  \\ first_x_assum $ qspecl_then [‘refs’,‘po’] strip_assume_tac \\ fs []
  \\ first_x_assum $ irule_at Any \\ rw []
  \\ last_x_assum drule \\ strip_tac
  \\ first_x_assum $ qspecl_then [‘refs’,‘po’] strip_assume_tac \\ fs []
  \\ first_x_assum $ irule_at Any \\ rw []
  \\ first_x_assum $ irule_at Any \\ rw []
  \\ metis_tac [mlmapTheory.insert_thm]
QED

Theorem IMP_FMAP_TYPE_DOMSUB[local]:
  (MAP_TYPE b a --> (b:'a -> v -> bool) --> MAP_TYPE b a) mlmap$delete v ⇒
  (FMAP_TYPE cmp b a --> b --> FMAP_TYPE cmp b a) $\\ v
Proof
  fs [ml_translatorTheory.Arrow_def,FMAP_TYPE_def,
      ml_translatorTheory.AppReturns_def] \\ rw []
  \\ last_x_assum drule \\ strip_tac
  \\ first_x_assum $ qspecl_then [‘refs’,‘po’] strip_assume_tac \\ fs []
  \\ first_x_assum $ irule_at Any \\ rw []
  \\ last_x_assum drule \\ strip_tac
  \\ first_x_assum $ qspecl_then [‘refs’,‘po’] strip_assume_tac \\ fs []
  \\ first_x_assum $ irule_at Any \\ rw []
  \\ first_x_assum $ irule_at Any \\ rw []
  \\ metis_tac [mlmapTheory.delete_thm]
QED

Theorem IMP_FMAP_TYPE_FUNION[local]:
  (MAP_TYPE b a --> MAP_TYPE b a --> MAP_TYPE b a) mlmap$union v ⇒
  (FMAP_TYPE cmp b a --> FMAP_TYPE cmp b a --> FMAP_TYPE cmp b a) FUNION v
Proof
  fs [ml_translatorTheory.Arrow_def,FMAP_TYPE_def,
      ml_translatorTheory.AppReturns_def] \\ rw []
  \\ last_x_assum drule \\ strip_tac
  \\ first_x_assum $ qspecl_then [‘refs’,‘po’] strip_assume_tac \\ fs []
  \\ first_x_assum $ irule_at Any \\ rw []
  \\ last_x_assum drule \\ strip_tac
  \\ first_x_assum $ qspecl_then [‘refs’,‘po’] strip_assume_tac \\ fs []
  \\ first_x_assum $ irule_at Any \\ rw []
  \\ first_x_assum $ irule_at Any \\ rw []
  \\ metis_tac [mlmapTheory.union_thm]
QED

Theorem IMP_FMAP_TYPE_fdiff_fdom[local]:
  (MAP_TYPE b a --> MAP_TYPE b c --> MAP_TYPE b a) mlmap$diff v ⇒
  (FMAP_TYPE cmp b a --> FMAP_TYPE cmp b c --> FMAP_TYPE cmp b a) mlmap$fdiff_fdom v
Proof
  fs [ml_translatorTheory.Arrow_def,FMAP_TYPE_def,
      ml_translatorTheory.AppReturns_def] \\ rw []
  \\ last_x_assum drule \\ strip_tac
  \\ first_x_assum $ qspecl_then [‘refs’,‘po’] strip_assume_tac \\ fs []
  \\ first_x_assum $ irule_at Any \\ rw []
  \\ last_x_assum drule \\ strip_tac
  \\ first_x_assum $ qspecl_then [‘refs’,‘po’] strip_assume_tac \\ fs []
  \\ first_x_assum $ irule_at Any \\ rw []
  \\ first_x_assum $ irule_at Any \\ rw []
  >~ [‘mlmap$cmp_of (mlmap$diff c m)’]
  >- (Cases_on ‘c’ \\ Cases_on ‘m’ \\ gvs [mlmapTheory.diff_def,mlmapTheory.cmp_of_def])
  \\ metis_tac [mlmapTheory.diff_thm]
QED

Theorem IMP_FMAP_TYPE_fmap_to_sorted_alist[local]:
  (MAP_TYPE b a --> LIST_TYPE (PAIR_TYPE b a)) mlmap$toAscList v ⇒
  (FMAP_TYPE cmp b a --> LIST_TYPE (PAIR_TYPE b a)) (fmap_to_sorted_alist cmp) v
Proof
  fs [ml_translatorTheory.Arrow_def,FMAP_TYPE_def,
      ml_translatorTheory.AppReturns_def]
  \\ rw [] \\ simp [GSYM (mlmapTheory.toAscList_thm)]
QED

Theorem IMP_FMAP_TYPE_ops:
  MAP_TYPE (key:'k -> v -> bool) (a:'a -> v -> bool) (mlmap$empty cmp) v ∧ TotOrd cmp ⇒
  FMAP_TYPE cmp key a FEMPTY v ∧
  ((MAP_TYPE key a --> key --> OPTION_TYPE a) mlmap$lookup v1 ⇒
   (FMAP_TYPE cmp key a --> key --> OPTION_TYPE a) FLOOKUP v1) ∧
  ((MAP_TYPE key a --> key --> a --> MAP_TYPE key a) mlmap$insert v1 ⇒
   (FMAP_TYPE cmp key a --> key --> a --> FMAP_TYPE cmp key a) fmap_update v1) ∧
  ((MAP_TYPE key a --> key --> MAP_TYPE key a) mlmap$delete v1 ⇒
   (FMAP_TYPE cmp key a --> key --> FMAP_TYPE cmp key a) $\\ v1) ∧
  ((MAP_TYPE key a --> MAP_TYPE key a --> MAP_TYPE key a) mlmap$union v1 ⇒
   (FMAP_TYPE cmp key a --> FMAP_TYPE cmp key a --> FMAP_TYPE cmp key a) FUNION v1) ∧
  ((MAP_TYPE key a --> MAP_TYPE key c --> MAP_TYPE key a) mlmap$diff v1 ⇒
   (FMAP_TYPE cmp key a --> FMAP_TYPE cmp key c --> FMAP_TYPE cmp key a) mlmap$fdiff_fdom v1) ∧
  ((MAP_TYPE key a --> LIST_TYPE (PAIR_TYPE key a)) mlmap$toAscList v1 ⇒
   (FMAP_TYPE cmp key a --> LIST_TYPE (PAIR_TYPE key a)) (fmap_to_sorted_alist cmp) v1)
Proof
  rw []
  >- (irule MAP_TYPE_empty_IMP_FMAP_TYPE \\ simp [])
  >- (irule IMP_FMAP_TYPE_FLOOKUP \\ simp [])
  >- (irule IMP_FMAP_TYPE_FUPDATE \\ simp [])
  >- (irule IMP_FMAP_TYPE_DOMSUB \\ simp [])
  >- (irule IMP_FMAP_TYPE_FUNION \\ simp [])
  >- (irule IMP_FMAP_TYPE_fdiff_fdom \\ simp [])
  >- (irule IMP_FMAP_TYPE_fmap_to_sorted_alist \\ simp [])
QED

Theorem mlmap_op_v_thms =
  LIST_CONJ [mlmap_lookup_v_thm,
             mlmap_diff_v_thm,
             mlmap_union_v_thm,
             mlmap_delete_v_thm,
             mlmap_insert_v_thm,
             mlmap_toAscList_v_thm];
