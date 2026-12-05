(*
  Translation of namespaces and of their balanced-map form,
  mlstring_namespace, to cv equations: every executable operation of the two
  theories.  Not translated, as specifications rather than operations: nsSub,
  nsAll, nsAll2, nsDom, nsDomMod, and ms_to_ns and ms_wf (the meaning and the
  invariant of an mlstring_namespace).  nsMap takes a function argument and
  is translated where it is applied.  Namespace functions defined in later
  theories (ns_nub in infer, nsContents in addPrintVals) are translated with
  those theories.
*)
Theory namespace_cv
Ancestors
  cv_std basis_cv source_cv namespace mlstring_namespace
Libs
  preamble cv_transLib

(* namespace *)

val _ = cv_trans mk_id_def;
val _ = cv_trans id_to_n_def;
val _ = cv_trans id_to_mods_def;
val _ = cv_auto_trans nsLookup_def;
val _ = cv_auto_trans nsLookupMod_def;
val _ = cv_trans nsOpen_def;
val _ = cv_trans nsEmpty_def;
val _ = cv_trans nsAppend_def;
val _ = cv_trans nsLift_def;
val _ = cv_trans alist_to_ns_def;
val _ = cv_trans nsBind_def;
val _ = cv_auto_trans nsBindList_def;
val _ = cv_trans nsOptBind_def;
val _ = cv_trans nsSing_def;

(* mlstring_namespace *)

val _ = cv_auto_trans (msLookup_def |> REWRITE_RULE [GSYM lookup_fast_compare_def]);
val _ = cv_auto_trans msLookupMod_def;
val _ = cv_trans msOpen_def;
val _ = cv_trans msEmpty_def;
val _ = cv_trans (msAppend_def |> REWRITE_RULE [foldr_insert_fast_compare_thm]);
val _ = cv_trans msLift_def;
val _ = cv_trans (alist_to_ms_def |> REWRITE_RULE [fromList_fast_compare_thm]);
val _ = cv_trans (msBind_def |> REWRITE_RULE [GSYM insert_fast_compare_def]);
val _ = cv_auto_trans msBindList_def;
val _ = cv_trans (msSing_def |> REWRITE_RULE [balanced_mapTheory.singleton_def]);
val _ = cv_trans msOptBind_def;
val _ = cv_trans (ns_copy_def |> REWRITE_RULE [fromList_fast_compare_thm]);
val _ = cv_trans (ms_insert_def
                    |> REWRITE_RULE [GSYM insert_fast_compare_def,
                                     balanced_mapTheory.singleton_def]);
val _ = cv_trans ms_insert_list_def;
val _ = cv_trans msAppendL_def;
