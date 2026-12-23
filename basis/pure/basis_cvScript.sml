(*
  Translation of basis types and functions for use with cv_compute.
*)
Theory basis_cv[no_sig_docs]
Ancestors
  mlsexp cv_std cv_string_fmap balanced_map[qualified]
Libs
  preamble cv_transLib

val _ = cv_memLib.use_long_names := true;

Theorem list_mem[local,cv_inline] = listTheory.MEM;

val _ = cv_trans sptreeTheory.fromAList_def;
val _ = cv_trans miscTheory.SmartAppend_def;
val _ = cv_trans miscTheory.append_aux_def;
val _ = cv_trans miscTheory.append_def;
val _ = cv_trans miscTheory.tlookup_def;

val _ = cv_trans mlstringTheory.explode_thm;
val _ = cv_trans mlstringTheory.strcat_thm;
val _ = cv_trans mlstringTheory.chr_to_str_def;
val _ = cv_auto_trans mlstringTheory.concat_def;

val res = cv_trans_pre "strsub_pre" mlstringTheory.strsub_def;

Theorem strsub_pre[cv_pre]:
  ∀v n. strsub_pre v n ⇔ n < strlen v
Proof
  Cases \\ simp [Once res, mlstringTheory.strlen_def]
QED

val _ = cv_trans rich_listTheory.MAX_LIST_def;
val _ = cv_trans (miscTheory.max3_def |> PURE_REWRITE_RULE [GREATER_DEF]);

val toChar_pre = cv_trans_pre "mlint_toChar_pre" mlintTheory.toChar_def
val num_to_chars_pre = cv_auto_trans_pre "mlint_num_to_chars_pre" mlintTheory.num_to_chars_def;

Theorem IMP_toChar_pre:
  n < 16 ⇒ mlint_toChar_pre n
Proof
  gvs [toChar_pre]
QED

Theorem num_to_chars_pre[cv_pre,local]:
  ∀a0 a1 a2 a3. mlint_num_to_chars_pre a0 a1 a2 a3
Proof
  ho_match_mp_tac mlintTheory.num_to_chars_ind \\ rw []
  \\ rw [] \\ simp [Once num_to_chars_pre]
  \\ once_rewrite_tac [toChar_pre] \\ gvs [] \\ rw []
  \\ ‘k MOD 10 < 10’ by gvs [] \\ simp []
QED

Theorem Num_ABS[local]:
  Num (ABS i) = Num i
Proof
  Cases_on ‘i’ \\ gvs []
QED

val _ = cv_trans (mlintTheory.toString_def |> SRULE [Num_ABS]);
val _ = cv_trans mlintTheory.num_to_str_def;

val _ = cv_auto_trans (mlsexpTheory.smart_remove_def |> SRULE [GSYM GREATER_DEF]);
val _ = cv_auto_trans mlsexpTheory.v2pretty_def;
val _ = cv_auto_trans mlsexpTheory.str_tree_to_strs_def;

(* -- finite maps with an mlstring domain --
   These are represented as HOL's string |-> 'a maps, see cv_string_fmap,
   by exploding the keys. *)

Theorem FLOOKUP_MAP_KEYS_explode[local]:
  FLOOKUP (MAP_KEYS explode m) s = FLOOKUP m (implode s)
Proof
  ‘s = explode (implode s)’ by simp [mlstringTheory.explode_implode]
  \\ pop_assum (fn th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [th])))
  \\ irule FLOOKUP_MAP_KEYS_MAPPED
  \\ simp [pred_setTheory.INJ_DEF, mlstringTheory.explode_11]
QED

Theorem FLOOKUP_MAP_KEYS_implode[local]:
  FLOOKUP (MAP_KEYS implode m) k = FLOOKUP m (explode k)
Proof
  ‘k = implode (explode k)’ by simp [mlstringTheory.implode_explode]
  \\ pop_assum (fn th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [th])))
  \\ irule FLOOKUP_MAP_KEYS_MAPPED
  \\ simp [pred_setTheory.INJ_DEF]
  \\ metis_tac [mlstringTheory.explode_implode]
QED

Definition from_mlstring_fmap_def:
  from_mlstring_fmap (f:'a -> cv) (m:mlstring |-> 'a) =
    from_string_fmap f (MAP_KEYS explode m)
End

Definition to_mlstring_fmap_def:
  to_mlstring_fmap (t:cv -> 'a) v : mlstring |-> 'a =
    MAP_KEYS implode (to_string_fmap t v)
End

Theorem from_to_mlstring_fmap[cv_from_to]:
  from_to (f:'a -> cv) t ⇒
  from_to (from_mlstring_fmap f) (to_mlstring_fmap t)
Proof
  strip_tac \\ drule from_to_string_fmap
  \\ rw [cv_typeTheory.from_to_def, from_mlstring_fmap_def,
         to_mlstring_fmap_def]
  \\ rw [fmap_eq_flookup, FLOOKUP_MAP_KEYS_implode, FLOOKUP_MAP_KEYS_explode,
         mlstringTheory.implode_explode]
QED

val cv_explode_thm = fetch "-" "cv_mlstring_explode_thm";

Theorem cv_rep_mlstring_FEMPTY[cv_rep]:
  from_mlstring_fmap f FEMPTY = cv$Num 0
Proof
  simp [from_mlstring_fmap_def, MAP_KEYS_FEMPTY, cv_rep_string_FEMPTY]
QED

Theorem cv_rep_mlstring_FLOOKUP[cv_rep]:
  from_option f (FLOOKUP m k) =
  cv_st_get (from_mlstring_fmap f m)
    (cv_mlstring_explode (from_mlstring_mlstring_mlstring k))
Proof
  simp [from_mlstring_fmap_def, GSYM cv_explode_thm,
        GSYM cv_rep_string_FLOOKUP, FLOOKUP_MAP_KEYS_explode,
        mlstringTheory.implode_explode]
QED

Theorem cv_rep_mlstring_IN_FDOM[cv_rep]:
  b2c (k ∈ FDOM m) =
  cv_ispair (cv_st_get (from_mlstring_fmap (f:'a -> cv) m)
               (cv_mlstring_explode (from_mlstring_mlstring_mlstring k)))
Proof
  simp [GSYM cv_rep_mlstring_FLOOKUP, FLOOKUP_DEF]
  \\ rw [cv_typeTheory.from_option_def]
QED

Theorem cv_rep_mlstring_FUPDATE[cv_rep]:
  from_mlstring_fmap f (m |+ (k,v)) =
  cv_st_set (from_mlstring_fmap f m)
    (cv_mlstring_explode (from_mlstring_mlstring_mlstring k)) (f v)
Proof
  simp [from_mlstring_fmap_def, GSYM cv_explode_thm,
        GSYM cv_rep_string_FUPDATE]
  \\ AP_TERM_TAC
  \\ rw [fmap_eq_flookup, FLOOKUP_MAP_KEYS_explode, FLOOKUP_UPDATE]
  \\ metis_tac [mlstringTheory.implode_explode, mlstringTheory.explode_implode]
QED

Theorem cv_rep_mlstring_DOMSUB[cv_rep]:
  from_mlstring_fmap f (m \\ k) =
  cv_st_del (from_mlstring_fmap f m)
    (cv_mlstring_explode (from_mlstring_mlstring_mlstring k))
Proof
  simp [from_mlstring_fmap_def, GSYM cv_explode_thm,
        GSYM cv_rep_string_DOMSUB]
  \\ AP_TERM_TAC
  \\ rw [fmap_eq_flookup, FLOOKUP_MAP_KEYS_explode, DOMSUB_FLOOKUP_THM]
  \\ metis_tac [mlstringTheory.implode_explode, mlstringTheory.explode_implode]
QED

Theorem cv_rep_mlstring_FUNION[cv_rep]:
  from_mlstring_fmap f (FUNION m1 m2) =
  cv_st_union (from_mlstring_fmap f m1) (from_mlstring_fmap f m2)
Proof
  simp [from_mlstring_fmap_def, GSYM cv_rep_string_FUNION]
  \\ AP_TERM_TAC
  \\ rw [fmap_eq_flookup, FLOOKUP_MAP_KEYS_explode, FLOOKUP_FUNION]
QED

Theorem cv_rep_mlstring_FINTER[cv_rep]:
  from_mlstring_fmap f (FINTER m1 m2) =
  cv_st_inter (from_mlstring_fmap f m1) (from_mlstring_fmap (g:'b -> cv) m2)
Proof
  simp [from_mlstring_fmap_def, GSYM cv_rep_string_FINTER]
  \\ AP_TERM_TAC
  \\ rw [fmap_eq_flookup, FLOOKUP_MAP_KEYS_explode, FLOOKUP_FINTER]
QED

Theorem cv_rep_mlstring_FCARD[cv_rep]:
  cv$Num (FCARD m) = cv_st_card (from_mlstring_fmap (f:'a -> cv) m)
Proof
  simp [from_mlstring_fmap_def, GSYM cv_rep_string_FCARD]
  \\ simp [FCARD_DEF, MAP_KEYS_def, pred_setTheory.CARD_IMAGE_INJ,
           mlstringTheory.explode_11]
QED

(* -- the fast_compare ordering on mlstrings -- *)

Theorem fast_compare_explode[local]:
  fast_compare s1 s2 =
    if strlen s1 < strlen s2 then LESS
    else if strlen s2 < strlen s1 then GREATER
    else if string_lt (explode s1) (explode s2) then LESS
    else if s1 = s2 then EQUAL
    else GREATER
Proof
  rw [mlstringTheory.fast_compare_def, mlstringTheory.fast_lt_def,
      mlstringTheory.fast_le_def, mlstringTheory.mlstring_le_thm,
      mlstringTheory.mlstring_lt_inv_image]
  \\ gvs []
QED

val _ = cv_trans stringTheory.string_lt_def;
val _ = cv_trans fast_compare_explode;

(* -- balanced_map: operations independent of the key ordering -- *)

val fix = REWRITE_RULE [balanced_mapTheory.ratio_def,
                        balanced_mapTheory.delta_def,
                        GREATER_DEF]

val _ = balanced_mapTheory.empty_def |> cv_trans;
val _ = balanced_mapTheory.size_def |> cv_trans;
val _ = balanced_mapTheory.balanceR_def |> oneline |> fix |> cv_trans;
val _ = balanced_mapTheory.balanceL_def |> oneline |> fix |> cv_trans;

(* link_def, passing on the subtree it leaves unchanged instead of rebuilding it *)
Theorem link_eq[local]:
  balanced_map$link k v left right =
    case (left,right) of
    | (balanced_map$Tip, _) => balanced_map$insertMin k v right
    | (_, balanced_map$Tip) => balanced_map$insertMax k v left
    | (balanced_map$Bin sl kl vl ll lr, balanced_map$Bin sr kr vr rl rr) =>
        if balanced_map$delta * sl < sr then
          balanced_map$balanceL kr vr (balanced_map$link k v left rl) rr
        else if balanced_map$delta * sr < sl then
          balanced_map$balanceR kl vl ll (balanced_map$link k v lr right)
        else balanced_map$bin k v left right
Proof
  Cases_on ‘left’ \\ Cases_on ‘right’ \\ simp [balanced_mapTheory.link_def]
QED

val link_pre = cv_auto_trans_pre_rec "" (fix link_eq)
  (WF_REL_TAC ‘measure (λ(_,_,l,r). cv_size l + cv_size r)’
   \\ cv_termination_tac);

Theorem balanced_map_link_pre[cv_pre,local]:
  ∀k v left right. balanced_map_link_pre k v left right
Proof
  ho_match_mp_tac (fix balanced_mapTheory.link_ind)
  \\ rw []
  \\ simp [Once link_pre]
QED

(* -- balanced_map at the fast_compare ordering on mlstrings -- *)

fun at_fast_compare def = let
  fun specialise clause = let
    val eq = SPEC_ALL clause
    val cmp = eq |> concl |> lhs |> strip_comb |> snd |> hd
    in INST_TY_TERM (match_term cmp “fast_compare”) eq end
  in def |> CONJUNCTS |> map specialise |> LIST_CONJ end;

Definition lookup_fast_compare_def:
  lookup_fast_compare = balanced_map$lookup fast_compare
End

val lookup_fast_compare_eq =
  at_fast_compare balanced_mapTheory.lookup_def
    |> REWRITE_RULE [GSYM lookup_fast_compare_def];

val pre = cv_trans_pre "" lookup_fast_compare_eq;

Theorem lookup_fast_compare_pre[cv_pre]:
  ∀k v. lookup_fast_compare_pre k v
Proof
  Induct_on ‘v’ \\ gvs [] \\ simp [Once pre]
QED

Definition insert_fast_compare_def:
  insert_fast_compare = balanced_map$insert fast_compare
End

val insert_fast_compare_eq =
  at_fast_compare balanced_mapTheory.insert_def
    |> REWRITE_RULE [GSYM insert_fast_compare_def, balanced_mapTheory.singleton_def];

val pre = insert_fast_compare_eq |> cv_trans_pre "";

Theorem insert_fast_compare_pre[cv_pre]:
  ∀k v t. insert_fast_compare_pre k v t
Proof
  Induct_on ‘t’ \\ simp [Once pre]
QED

Definition fromList_fast_compare_def:
  fromList_fast_compare [] = balanced_map$Tip ∧
  fromList_fast_compare ((k,v)::l) =
    insert_fast_compare k v (fromList_fast_compare l)
End

Theorem fromList_fast_compare_thm:
  ∀l. balanced_map$fromList fast_compare l = fromList_fast_compare l
Proof
  Induct \\ gvs [FORALL_PROD, balanced_mapTheory.fromList_def,
                 fromList_fast_compare_def, insert_fast_compare_def,
                 balanced_mapTheory.empty_def]
QED

val _ = cv_trans fromList_fast_compare_def;

Definition insertR_fast_compare_def:
  insertR_fast_compare = balanced_map$insertR fast_compare
End

val insertR_pre = at_fast_compare balanced_mapTheory.insertR_def
  |> REWRITE_RULE [GSYM insertR_fast_compare_def, balanced_mapTheory.singleton_def]
  |> cv_trans_pre "";

Theorem insertR_fast_compare_pre[cv_pre,local]:
  ∀k v tree. insertR_fast_compare_pre k v tree
Proof
  Induct_on ‘tree’ \\ simp [Once insertR_pre]
QED

Definition hedgeUnion_fast_compare_def:
  hedgeUnion_fast_compare = balanced_map$hedgeUnion fast_compare
End

val hedge_pre = cv_auto_trans_pre ""
  (at_fast_compare balanced_mapTheory.hedgeUnion_def
   |> REWRITE_RULE [GSYM hedgeUnion_fast_compare_def, GSYM insertR_fast_compare_def]
   |> measure_args [2]);

Theorem hedgeUnion_fast_compare_pre[cv_pre,local]:
  ∀left blo bhi right. hedgeUnion_fast_compare_pre blo bhi left right
Proof
  Induct \\ rw [] \\ simp [Once hedge_pre]
QED

Definition union_fast_compare_def:
  union_fast_compare = balanced_map$union fast_compare
End

val _ = at_fast_compare balanced_mapTheory.union_def
  |> REWRITE_RULE [GSYM union_fast_compare_def, GSYM hedgeUnion_fast_compare_def]
  |> cv_trans;
