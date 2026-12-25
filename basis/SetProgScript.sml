(*
  This module contains CakeML code implementing a functional set type
  using a self-balancing binary tree.
*)
Theory SetProg
Libs
  preamble ml_translatorLib ml_progLib basisFunctionsLib
Ancestors
  ml_translator balanced_map MapProg mlset[qualified]

val _ = translation_extends "MapProg";

val _ = ml_prog_update open_local_block;

val _ = (use_full_type_names := false);
val _ = register_type ``:'a mlset$mlset``;
val _ = (use_full_type_names := true);

val _ = next_ml_names := ["size", "singleton"];
val _ = cml_trans size_def;
val _ = cml_trans singleton_def;

(* Helpers *)

val _ = cml_trans_ho_pre "foldl_pre" FOLDL;

Theorem foldl_pre_thm:
  foldl_pre f_pre f e xs <=>
  !ys x zs. xs = ys ++ x::zs ==> f_pre (FOLDL f e ys) x
Proof
  qid_spec_tac `e` \\ qid_spec_tac `xs` \\ Induct
  \\ simp [Once (fetch "-" "foldl_pre_def")]
  \\ qx_genl_tac [`y`,`e`] \\ eq_tac \\ rw []
  >- (Cases_on `ys` \\ gvs [])
  >- (first_x_assum (qspecl_then [`y::ys`,`x`,`zs`] mp_tac) \\ simp [])
  \\ first_x_assum (qspecl_then [`[]`,`y`,`xs`] mp_tac) \\ simp []
QED

val _ = update_precondition foldl_pre_thm;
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
  ["null", "member", "empty", "insert", "delete", "union", "foldrWithKey",
   "toAscList", "compare", "isSubmapOfBy", "isSubmapOf", "fromList",
   "filterWithKey", "all", "exists"];
val _ = cml_trans null_def;
val _ = cml_trans member_def;
val _ = cml_trans empty_def;
val _ = cml_trans insert_def;
val _ = cml_trans delete_def;
val _ = cml_trans union_def;
val _ = cml_trans foldrWithKey_def;
val _ = cml_trans toAscList_def;
val _ = cml_trans compare_def;
val _ = cml_trans isSubmapOfBy_def;
val _ = cml_trans isSubmapOf_def;
val _ = cml_trans fromList_def;
val _ = cml_trans filterWithKey_def;
val _ = cml_trans every_def;
val _ = cml_trans exists_def;

val _ = ml_prog_update open_local_in_block;

val _ = ml_prog_update (open_module "Set");

(* provides the Set.set name for the set type *)
val _ = ml_prog_update (add_dec
  ``Dtabbrev NoLocs [«'a»] «set» (Atapp [Atvar «'a»] (Short «mlset»))`` I);

val _ = next_ml_names := ["singleton"];
val _ = cml_trans mlsetTheory.singleton_def;
val _ = next_ml_names := ["member"];
val _ = cml_trans mlsetTheory.member_def;
val _ = next_ml_names := ["delete"];
val _ = cml_trans mlsetTheory.delete_def;
val _ = next_ml_names := ["union"];
val _ = cml_trans mlsetTheory.union_def;
val _ = next_ml_names := ["isSubset"];
val _ = cml_trans mlsetTheory.isSubset_def;
val _ = next_ml_names := ["compare"];
val _ = cml_trans mlsetTheory.compare_def;
val _ = next_ml_names := ["all"];
val _ = cml_trans mlsetTheory.all_def;
val _ = next_ml_names := ["exists"];
val _ = cml_trans mlsetTheory.exists_def;
val _ = next_ml_names := ["translate"];
val _ = cml_trans mlsetTheory.translate_def;
val _ = next_ml_names := ["map"];
val _ = cml_trans mlsetTheory.map_def;
val _ = next_ml_names := ["filter"];
val _ = cml_trans mlsetTheory.filter_def;
val _ = next_ml_names := ["fromList"];
val _ = cml_trans mlsetTheory.fromList_def;
val _ = next_ml_names := ["toList"];
val _ = cml_trans mlsetTheory.toList_def;
val _ = next_ml_names := ["null"];
val _ = cml_trans mlsetTheory.null_def;
val _ = next_ml_names := ["size"];
val _ = cml_trans mlsetTheory.size_def;
val _ = next_ml_names := ["fold"];
val _ = cml_trans mlsetTheory.fold_def;
val _ = next_ml_names := ["empty"];
val _ = cml_trans mlsetTheory.empty_def;
val _ = next_ml_names := ["insert"];
val _ = cml_trans mlsetTheory.insert_def;

val _ = ml_prog_update (close_module NONE);

val _ = ml_prog_update (add_dec
  ``Dtabbrev NoLocs [«'a»] «set» (Atapp [Atvar «'a»] (Short «mlset»))`` I);

val _ = ml_prog_update close_local_block;

(* Remove all overloads introduced by loading mlset: *)
val _ = List.app (fn tm => let val {Name, Thy,...} = dest_thy_const tm
                           in remove_ovl_mapping Name {Name = Name, Thy = Thy}
                           end)
                 (constants "mlset");
