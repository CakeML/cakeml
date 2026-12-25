(*
  Module about the built-in list type.
*)
Theory ListProg
Ancestors
  mergesort std_prelude mllist ml_translator OptionProg
Libs
  preamble ml_translatorLib ml_progLib cfLib basisFunctionsLib

val _ = translation_extends "OptionProg"

val _ = ml_prog_update (open_module "List");

val () = generate_sigs := true;

val _ = ml_prog_update (add_dec
  ``Dtabbrev NoLocs [«'a»] «list» (Atapp [Atvar «'a»] (Short «list»))`` I);

val r = cml_trans NULL;

val _ = ml_prog_update open_local_block;
val res = cml_trans LENGTH_AUX_def;
val _ = ml_prog_update open_local_in_block;

val result = next_ml_names := ["length"]
val res = cml_trans LENGTH_AUX_THM;

val _ = ml_prog_update open_local_block;
val res = cml_trans REV_DEF;
val res = cml_trans map_rev'_def;
val res = cml_trans filter_rev'_def;
val res = cml_trans flat_rev'_def;
val _ = ml_prog_update open_local_in_block;

val result = next_ml_names := ["rev"];
val res = cml_trans REVERSE_REV;
val result = next_ml_names := ["mapRev"];
val res = cml_trans map_rev_def;
val result = next_ml_names := ["filterRev"];
val res = cml_trans filter_rev_def;
val result = next_ml_names := ["flatRev"];
val res = cml_trans flat_rev_def;

(* New list-append translation *)
val append_v_thm = trans "@" listSyntax.append_tm;
Theorem append_v_thm[allow_rebind] =
  append_v_thm

(* Old list-append translation *)
(* val append_v_thm = cml_trans APPEND; *)
(* Theorem append_v_thm = append_v_thm *)

val result = cml_trans_pre "hd_pre" HD;
val hd_pre_def = Q.prove(
  `!xs. hd_pre xs = ~(xs = [])`,
  Cases THEN FULL_SIMP_TAC (srw_ss()) [fetch "-" "hd_pre_def"])
  |> update_precondition;

val result = cml_trans TL_DEF;

val result = cml_trans_pre "last_pre" LAST_DEF;

val _ = next_ml_names := ["getItem"];
val result = cml_trans mllistTheory.getItem_def;

Theorem nth_thm[local]:
  mllist$nth l 0 = HD l ∧
  mllist$nth l (SUC n) = mllist$nth (TL l) n
Proof
  gvs [mllistTheory.nth_def,listTheory.EL]
QED

val result = cml_trans_pre "nth_pre" nth_thm;
val nth_pre_def = theorem"nth_pre_def";

val result = cml_trans (TAKE_def |> REWRITE_RULE[GSYM take_def]);
val result = cml_trans (DROP_def |> REWRITE_RULE[GSYM drop_def]);

val _ = next_ml_names := ["takeUntil","dropUntil"];
val result = cml_trans takeUntil_def;
val result = cml_trans dropUntil_def;

val _ = next_ml_names := ["cmp"];
val result = cml_trans list_compare_def;

val result = next_ml_names := ["concat"];
val result = cml_trans FLAT;

val result = next_ml_names := ["intersperse"];
val result = cml_trans mllistTheory.intersperse_def;

(* unrolled for speed, lets for evaluation order and tailrec-mod-cons opt *)
Theorem MAP_let[local]:
    MAP f xs =
    case xs of
    | [] => []
    | [y1] => let z1 = f y1 in [z1]
    | (y1::y2::ys) => let z1 = f y1 in let z2 = f y2 in z1 :: z2 :: MAP f ys
Proof
  rpt (CASE_TAC \\ simp [])
QED

Theorem MAP_ind:
   ∀P. (∀f xs. (∀y1 y2 ys. xs = y1::y2::ys ⇒ P f ys) ⇒ P f xs) ⇒
       ∀f xs. P f xs
Proof
  ntac 3 strip_tac \\ measureInduct_on `LENGTH xs`
  \\ last_x_assum match_mp_tac \\ rw []
QED

val _ = add_preferred_thy "-"; (* so that the translator finds MAP_ind above *)

val result = next_ml_names := ["map"]
val result = cml_trans_ho_pre "map_pre" MAP_let;

Theorem map_pre_thm:
  map_pre f_pre f xs <=> !x. MEM x xs ==> f_pre x
Proof
  qid_spec_tac `xs` \\ qid_spec_tac `f` \\ ho_match_mp_tac MAP_ind \\ rw []
  \\ simp [Once (fetch "-" "map_pre_def")]
  \\ Cases_on `xs` \\ gvs [] \\ rename1 `ys = []`
  \\ Cases_on `ys` \\ gvs [] \\ metis_tac []
QED

val _ = update_precondition map_pre_thm;

val _ = ml_prog_update open_local_block;
val result = cml_trans mllistTheory.mapi_def;
val _ = ml_prog_update open_local_in_block;

val result = next_ml_names := ["mapi","mapPartial"];
val result = cml_trans MAPI_thm;
val result = cml_trans listTheory.mapPartial_def;

Quote add_cakeml:
  fun app f ls = case ls of [] => ()
    | (x::xs) => (f x; app f xs)
End

val result = cml_trans FIND_thm;

val result = next_ml_names := ["filter"];
val result = cml_trans_ho_pre "filter_pre" FILTER;

Theorem filter_pre_thm:
  filter_pre P_pre P xs <=> !x. MEM x xs ==> P_pre x
Proof
  Induct_on `xs` \\ simp [Once (fetch "-" "filter_pre_def")] \\ metis_tac []
QED

val _ = update_precondition filter_pre_thm;

val _ = ml_prog_update open_local_block;
val result = cml_trans partition_aux_def;
val _ = ml_prog_update open_local_in_block;

val result = next_ml_names := ["partition"];
val result = cml_trans mllistTheory.partition_def;

val result = cml_trans foldl_def;

val _ = ml_prog_update open_local_block;
val result = cml_trans foldli_aux_def;
val _ = ml_prog_update open_local_in_block;

val result = next_ml_names := ["foldli"];
val result = cml_trans foldli_def;

val result = cml_trans_ho_pre "foldr_pre" FOLDR;

Theorem foldr_pre_thm:
  foldr_pre f_pre f e xs <=>
  !ys x zs. xs = ys ++ x::zs ==> f_pre x (FOLDR f e zs)
Proof
  qid_spec_tac `xs` \\ Induct
  \\ simp [Once (fetch "-" "foldr_pre_def")]
  \\ qx_gen_tac `y` \\ eq_tac \\ rw []
  \\ Cases_on `ys` \\ gvs []
QED

val _ = update_precondition foldr_pre_thm;
val result = next_ml_names := ["foldri"];
val result = cml_trans (FOLDRi_def |> REWRITE_RULE[o_DEF]);

(* EXISTS and EVERY only apply P to the elements up to the first one that
   decides the result *)
val result = cml_trans_ho_pre "exists_pre" EXISTS_DEF;

Theorem exists_pre_thm:
  exists_pre P_pre P xs <=>
  !ys x zs. xs = ys ++ x::zs /\ ~EXISTS P ys ==> P_pre x
Proof
  qid_spec_tac `xs` \\ Induct
  \\ simp [Once (fetch "-" "exists_pre_def")]
  \\ qx_gen_tac `y` \\ eq_tac \\ rw []
  >- (Cases_on `ys` \\ gvs [] \\ metis_tac [])
  >- (first_x_assum (qspec_then `[]` mp_tac) \\ simp [])
  \\ first_x_assum (qspecl_then [`y::ys`,`x`,`zs`] mp_tac) \\ simp []
QED

val _ = update_precondition exists_pre_thm;

val result = next_ml_names := ["all"];
val result = cml_trans_ho_pre "every_pre" EVERY_DEF;

Theorem every_pre_thm:
  every_pre P_pre P xs <=>
  !ys x zs. xs = ys ++ x::zs /\ EVERY P ys ==> P_pre x
Proof
  qid_spec_tac `xs` \\ Induct
  \\ simp [Once (fetch "-" "every_pre_def")]
  \\ qx_gen_tac `y` \\ eq_tac \\ rw []
  >- (Cases_on `ys` \\ gvs [] \\ metis_tac [])
  >- (first_x_assum (qspec_then `[]` mp_tac) \\ simp [])
  \\ first_x_assum (qspecl_then [`y::ys`,`x`,`zs`] mp_tac) \\ simp []
QED

val _ = update_precondition every_pre_thm;

val result = cml_trans SNOC;

val _ = ml_prog_update open_local_block;

val result = cml_trans GENLIST_AUX;

val _ = ml_prog_update open_local_in_block;

val result = next_ml_names := ["genlist"];
val result = cml_trans GENLIST_GENLIST_AUX;

val result = next_ml_names := ["tabulate"];
val result = cml_trans tabulate_aux_def;

local
  val st = get_ml_prog_state();
in
Theorem tabulate_aux_inv_spec:
  ∀f fv A heap_inv n m nv mv acc accv ls.
    NUM n nv /\ NUM m mv /\ LIST_TYPE A acc accv /\
    ls = REVERSE acc ++ GENLIST (f o FUNPOW SUC n) (m - n) /\
    (!i iv. NUM i iv /\ n <= i /\ i < m ==>
            app p fv [iv] heap_inv (POSTv v. &(A (f i) v) * heap_inv))
    ==>
    app (p:'ffi ffi_proj) ^(fetch_v "tabulate" st) [nv;mv;fv;accv] heap_inv
      (POSTv lv. &LIST_TYPE A ls lv * heap_inv)
Proof
  ntac 6 gen_tac
  \\ Induct_on`m-n`
  >- (
    rw[]
    \\ xcf "tabulate" st \\ simp []
    \\ xlet `POSTv boolv. &BOOL (n >= m) boolv * heap_inv`
    >- (xint_cmp \\ xsimpl \\ fs[NUM_def, INT_def] \\ intLib.COOPER_TAC)
    \\ xif \\ gvs[]
    \\ xapp
    \\ instantiate \\ xsimpl
    \\ `m - n = 0` by simp[] \\ simp[])
  \\ rw[]
  \\ xcf "tabulate" st \\ simp []
  \\ xlet `POSTv boolv. &BOOL (n >= m) boolv * heap_inv`
  >- (xint_cmp \\ xsimpl \\ fs[NUM_def, INT_def] \\ intLib.COOPER_TAC)
  \\ xif \\ gvs []
  \\ Cases_on`m` \\ fs[]
  \\ rename1`SUC v = SUC m - n`
  \\ `v = m - n` by decide_tac
  \\ qpat_x_assum`SUC v = _`(assume_tac o SYM)
  \\ rw[] \\ fs[GENLIST_CONS,FUNPOW_SUC_PLUS]
  \\ xlet `POSTv v. &(A (f n) v) * heap_inv`
  >- ( xapp \\ xsimpl )
  \\ xlet `POSTv nv. &NUM (n+1) nv * heap_inv`
  >-( xarith \\  xsimpl \\ fs[NUM_def,INT_def] \\ intLib.COOPER_TAC)
  \\ xlet `POSTv av. &LIST_TYPE A (f n::acc) av * heap_inv`
  >-( xcon \\ xsimpl \\ fs[LIST_TYPE_def] )
  \\ xapp
  \\ xsimpl
  \\ map_every qexists_tac[`n+1`,`SUC m`]
  \\ instantiate
  \\ simp[o_DEF,ADD1]
  \\ once_rewrite_tac[CONS_APPEND]
  \\ simp[]
QED
end

val result = next_ml_names := ["tabulate"];
val result = cml_trans tabulate_def;

local
  val st = get_ml_prog_state();
in
Theorem tabulate_inv_spec:
  !f fv A heap_inv n nv ls.
    NUM n nv /\ ls = GENLIST f n /\
    (!i iv. NUM i iv /\ i < n ==> app p fv [iv] heap_inv (POSTv v. &(A (f i) v) * heap_inv))
    ==>
    app (p:'ffi ffi_proj) ^(fetch_v "tabulate" st) [nv; fv] heap_inv (POSTv lv. &LIST_TYPE A ls lv * heap_inv)
Proof
  rpt strip_tac
  \\ xcf "tabulate" st
  \\ xlet`POSTv v. &LIST_TYPE A [] v * heap_inv`
  >- (xcon \\ xsimpl \\ fs[LIST_TYPE_def] )
  \\ xapp_spec tabulate_aux_inv_spec
  \\ xsimpl
  \\ instantiate
  \\ simp[FUNPOW_SUC_PLUS,o_DEF,ETA_AX]
QED
end

val result = cml_trans collate_def;

(* curried to avoid allocating a pair of lists for each recursive call *)
Definition zip_aux_def:
  zip_aux [] ys = [] ∧
  zip_aux (x::xs) [] = [] ∧
  zip_aux (x::xs) (y::ys) = (x,y) :: zip_aux xs ys
End

Theorem ZIP_eq:
  ZIP x = case x of (xs,ys) => zip_aux xs ys
Proof
  PairCases_on ‘x’ \\ rename1 ‘ZIP (xs,ys)’ \\ simp []
  \\ qid_spec_tac ‘ys’ \\ Induct_on ‘xs’
  \\ simp [ZIP_def,zip_aux_def]
  \\ gen_tac \\ Cases \\ simp [ZIP_def,zip_aux_def]
QED

val _ = ml_prog_update open_local_block;
val result = cml_trans zip_aux_def;
val _ = ml_prog_update open_local_in_block;

val result = cml_trans ZIP_eq;

val result = cml_trans MEMBER_def;

val result = cml_trans SUM;

Theorem UNZIP_eq:
  !xs.
    UNZIP xs =
      case xs of
        [] => ([], [])
      | (y,z)::xs =>
          let (ys,zs) = UNZIP xs in
            (y::ys, z::zs)
Proof
  Induct \\ simp [ELIM_UNCURRY, FORALL_PROD]
QED

Theorem UNZIP_ind:
  ∀P. (∀v. (∀x4 x3. v = x4::x3 ⇒ ∀x2 x1. x4 = (x2,x1) ⇒ P x3) ⇒ P v) ⇒ ∀v. P v
Proof
  simp [FORALL_PROD]
  \\ gen_tac \\ strip_tac
  \\ Induct \\ rw []
QED

val result = cml_trans UNZIP_eq;

val result = cml_trans (PAD_RIGHT |> REWRITE_RULE [GSYM sub_check_def]);
val result = cml_trans (PAD_LEFT |> REWRITE_RULE [GSYM sub_check_def]);
val result = cml_trans (ALL_DISTINCT |> REWRITE_RULE [MEMBER_INTRO]);
val _ = next_ml_names := ["isPrefix"];
val result = cml_trans isPREFIX;
val result = cml_trans FRONT_DEF;

val _ = next_ml_names := ["splitAtPki"];
val result = cml_trans (splitAtPki_def |> REWRITE_RULE [SUC_LEMMA])

Theorem SPLITP_alt[local]:
  SPLITP P [] = ([],[]) ∧
  SPLITP P (x::l) =
  if P x then ([],x::l) else
    let (l',l'') = SPLITP P l in
      (x::l',l'')
Proof
  rw[rich_listTheory.SPLITP,pairTheory.ELIM_UNCURRY]
QED
val _ = next_ml_names := ["split"];
val result = cml_trans SPLITP_alt

val last_pre_def = Q.prove(
  `!xs. last_pre xs = ~(xs = [])`,
  Induct THEN ONCE_REWRITE_TAC [fetch "-" "last_pre_def"]
  THEN FULL_SIMP_TAC (srw_ss()) [CONTAINER_def])
  |> update_precondition;

val nth_pre_def = Q.prove(
  `!n xs. nth_pre xs n = (n < LENGTH xs)`,
  Induct THEN Cases_on `xs` THEN ONCE_REWRITE_TAC [fetch "-" "nth_pre_def"]
  THEN fs[CONTAINER_def])
  |> update_precondition;

Theorem LUPDATE_ind:
  ∀P. (∀e n. P e n []) ∧ (∀e n x xs. (∀e n. P e n xs) ⇒ P e n (x::xs)) ⇒ ∀e n xs. P e n xs
Proof
  ntac 2 strip_tac \\ Induct_on ‘xs’ \\ fs []
QED

Theorem LUPDATE_eq:
  LUPDATE e n xs =
    case xs of
    | [] => []
    | y::ys => if n = 0 then e :: ys else y :: LUPDATE e (n-1) ys
Proof
  Cases_on ‘xs’ \\ fs [LUPDATE_DEF,PRE_SUB1]
QED

val _ = next_ml_names := ["update"];
val result = cml_trans LUPDATE_eq;

val _ = (next_ml_names := ["compare"]);
val _ = cml_trans mllistTheory.list_compare_def;

val _ = ml_prog_update open_local_block;

val result = cml_trans sort2_tail_def;
val result = cml_trans sort3_tail_def;
val result = cml_trans REV_DEF;
val result = cml_trans merge_tail_def;
val result = cml_trans DIV2_def;
val result = cml_trans DROP_def;
val result = cml_trans_pre "mergesortn_tail_pre" mergesortN_tail_def;

Theorem mergesortn_tail_pre[local]:

  !w x y z. mergesortn_tail_pre w x y z
Proof
  completeInduct_on `y`
  \\ once_rewrite_tac[(fetch "-" "mergesortn_tail_pre_def")]
  \\ rpt gen_tac \\ rename1 `SUC x1`
  \\ rw[DIV2_def]
     >- (
        first_x_assum match_mp_tac
        \\ fs[]
        \\ qspecl_then [`2`,`SUC x1`] assume_tac dividesTheory.DIV_POS
        \\ gvs[]
      )
     >- (
        qspecl_then [`SUC x1`, `2`] assume_tac arithmeticTheory.DIV_LESS
        \\ `0 < SUC x1` by fs[]
        \\ `SUC x1 DIV 2 < SUC x1` suffices_by rw[]
        \\ first_x_assum match_mp_tac
        \\ fs[]
      )
QED

val result = mergesortn_tail_pre |> update_precondition;
val result = cml_trans mergesort_tail_def

val _ = ml_prog_update open_local_in_block;

val _ = next_ml_names := ["sort"];

val result = cml_trans sort_def;

val _ =  ml_prog_update close_local_blocks;
val _ =  ml_prog_update (close_module NONE);

(* finite maps -- depend on lists *)

val _ = ml_prog_update (open_module "Alist");

(*

Definition FMAP_EQ_ALIST_def:
  FMAP_EQ_ALIST f l <=> (ALOOKUP l = FLOOKUP f)
End

Definition FMAP_TYPE_def:
  FMAP_TYPE (a:'a -> v -> bool) (b:'b -> v -> bool) (f:'a|->'b) =
    \v. ?l. LIST_TYPE (PAIR_TYPE a b) l v /\ FMAP_EQ_ALIST f l
End

val _ = add_type_inv ``FMAP_TYPE (a:'a -> v -> bool) (b:'b -> v -> bool)``
                     ``:('a # 'b) list``;

*)

val _ = next_ml_names := ["lookup"];
val ALOOKUP_eval = cml_trans ALOOKUP_def;

(*

val Eval_FLOOKUP = Q.prove(
  `!v. ((LIST_TYPE (PAIR_TYPE (b:'b -> v -> bool) (a:'a -> v -> bool)) -->
          b --> OPTION_TYPE a) ALOOKUP) v ==>
        ((FMAP_TYPE b a --> b --> OPTION_TYPE a) FLOOKUP) v`,
  SIMP_TAC (srw_ss()) [Arrow_def,AppReturns_def,FMAP_TYPE_def,
    PULL_EXISTS,FMAP_EQ_ALIST_def] THEN METIS_TAC [])
  |> (fn th => MATCH_MP th ALOOKUP_eval)
  |> add_user_proved_v_thm;

*)

val _ = next_ml_names := ["update"];
Definition AUPDATE_def:
  AUPDATE l (x:'a,y:'b) = (x,y)::l
End
val AUPDATE_eval = cml_trans AUPDATE_def;

(*

Theorem FMAP_EQ_ALIST_UPDATE[local]:
  FMAP_EQ_ALIST f l ==> FMAP_EQ_ALIST (FUPDATE f (x,y)) (AUPDATE l (x,y))
Proof
  SIMP_TAC (srw_ss()) [FMAP_EQ_ALIST_def,AUPDATE_def,ALOOKUP_def,FUN_EQ_THM,
    finite_mapTheory.FLOOKUP_DEF,finite_mapTheory.FAPPLY_FUPDATE_THM]
  THEN METIS_TAC []
QED

val Eval_FUPDATE = Q.prove(
  `!v. ((LIST_TYPE (PAIR_TYPE a b) -->
          PAIR_TYPE (a:'a -> v -> bool) (b:'b -> v -> bool) -->
          LIST_TYPE (PAIR_TYPE a b)) AUPDATE) v ==>
        ((FMAP_TYPE a b --> PAIR_TYPE a b --> FMAP_TYPE a b) FUPDATE) v`,
  rw[Arrow_def,AppReturns_def,FMAP_TYPE_def] \\
  first_x_assum(fn th => first_x_assum (qspec_then`refs`strip_assume_tac o MATCH_MP th)) \\
  METIS_TAC[FMAP_EQ_ALIST_UPDATE,PAIR,APPEND_ASSOC] (* this also works above, but slower *))
  |> (fn th => MATCH_MP th AUPDATE_eval)
  |> add_user_proved_v_thm;

val NIL_eval = translate_tm ``[]:('a # 'b) list``

val Eval_FEMPTY = Q.prove(
  `!v. (LIST_TYPE (PAIR_TYPE (a:'a -> v -> bool) (b:'b -> v -> bool)) []) v ==>
        ((FMAP_TYPE a b) FEMPTY) v`,
  SIMP_TAC (srw_ss()) [Arrow_def,AppReturns_def,FMAP_TYPE_def,
    PULL_EXISTS,FMAP_EQ_ALIST_def] THEN REPEAT STRIP_TAC THEN Q.EXISTS_TAC `[]`
  THEN FULL_SIMP_TAC (srw_ss()) [ALOOKUP_def,FUN_EQ_THM,
         finite_mapTheory.FLOOKUP_DEF])
  |> MATCH_MP (MATCH_MP Eval_WEAKEN NIL_eval)
  |> add_eval_thm;

*)

Definition AEVERY_AUX_def:
  (AEVERY_AUX aux P [] = T) /\
  (AEVERY_AUX aux P ((x:'a,y:'b)::xs) =
     if MEMBER x aux then AEVERY_AUX aux P xs else
       P (x,y) /\ AEVERY_AUX (x::aux) P xs)
End
Definition AEVERY_def:
  AEVERY = AEVERY_AUX []
End
val _ = next_ml_names := ["every","every"];
val _ = cml_trans AEVERY_AUX_def;
val AEVERY_eval = cml_trans AEVERY_def;

(*

Theorem AEVERY_AUX_THM[local]:
  !l aux P. AEVERY_AUX aux P l <=>
              !x y. (ALOOKUP l x = SOME y) /\ ~(MEM x aux) ==> P (x,y)
Proof
  Induct
  THEN FULL_SIMP_TAC std_ss [ALOOKUP_def,AEVERY_AUX_def,FORALL_PROD,
    MEM,GSYM MEMBER_INTRO] THEN REPEAT STRIP_TAC
  THEN SRW_TAC [] [] THEN METIS_TAC [SOME_11]
QED

Theorem AEVERY_THM[local]:
  AEVERY P l <=> !x y. (ALOOKUP l x = SOME y) ==> P (x,y)
Proof
  SIMP_TAC (srw_ss()) [AEVERY_def,AEVERY_AUX_THM]
QED

Theorem AEVERY_EQ_FEVERY[local]:
  FMAP_EQ_ALIST f l ==> (AEVERY P l <=> FEVERY P f)
Proof
  FULL_SIMP_TAC std_ss [FMAP_EQ_ALIST_def,FEVERY_DEF,AEVERY_THM]
  THEN FULL_SIMP_TAC std_ss [FLOOKUP_DEF]
QED

val Eval_FEVERY = Q.prove(
  `!v. (((PAIR_TYPE (a:'a->v->bool) (b:'b->v->bool) --> BOOL) -->
         LIST_TYPE (PAIR_TYPE a b) --> BOOL) AEVERY) v ==>
        (((PAIR_TYPE (a:'a->v->bool) (b:'b->v->bool) --> BOOL) -->
         FMAP_TYPE a b --> BOOL) FEVERY) v`,
  rw[Arrow_def,AppReturns_def,FMAP_TYPE_def,PULL_EXISTS,BOOL_def] \\
  first_x_assum(fn th => first_x_assum (qspec_then`refs`strip_assume_tac o MATCH_MP th)) \\
  fs [] \\ first_assum(part_match_exists_tac (hd o strip_conj) o concl) \\ fs[] \\
  METIS_TAC[AEVERY_EQ_FEVERY,Boolv_11])
  |> (fn th => MATCH_MP th AEVERY_eval)
  |> add_user_proved_v_thm;

*)

val _ = next_ml_names := ["map"];
Definition AMAP_def:
  (AMAP f [] = []) /\
  (AMAP f ((x:'a,y:'b)::xs) = (x,(f y):'c) :: AMAP f xs)
End
val AMAP_eval = cml_trans AMAP_def;

(*

Theorem ALOOKUP_AMAP[local]:
  !l. ALOOKUP (AMAP f l) a =
        case ALOOKUP l a of NONE => NONE | SOME x => SOME (f x)
Proof
  Induct THEN SIMP_TAC std_ss [AMAP_def,ALOOKUP_def,FORALL_PROD]
  THEN SRW_TAC [] []
QED

Theorem FMAP_EQ_ALIST_o_f[local]:
  FMAP_EQ_ALIST m l ==> FMAP_EQ_ALIST (x o_f m) (AMAP x l)
Proof
  SIMP_TAC std_ss [FMAP_EQ_ALIST_def,FUN_EQ_THM,FLOOKUP_DEF,
    o_f_DEF,ALOOKUP_AMAP] THEN REPEAT STRIP_TAC THEN SRW_TAC [] []
QED

val Eval_o_f = Q.prove(
  `!v. (((b --> c) --> LIST_TYPE (PAIR_TYPE (a:'a->v->bool) (b:'b->v->bool)) -->
          LIST_TYPE (PAIR_TYPE a (c:'c->v->bool))) AMAP) v ==>
        (((b --> c) --> FMAP_TYPE a b --> FMAP_TYPE a c) $o_f) v`,
  rw[Arrow_def,AppReturns_def,FMAP_TYPE_def,PULL_EXISTS] \\
  first_x_assum(fn th => first_x_assum (qspec_then`refs`strip_assume_tac o MATCH_MP th)) \\
  fs [] \\ first_assum(part_match_exists_tac (hd o strip_conj) o concl) \\ fs[] \\
  METIS_TAC[FMAP_EQ_ALIST_o_f])
  |> (fn th => MATCH_MP th AMAP_eval)
  |> add_user_proved_v_thm;

(* TODO: quick fix on account of hol2deep not accepting ``$++`` *)
val append_eval =
  let
    val th  = fetch "-" "append_v_thm"
    val pat = th |> concl |> rator
    val inv = ``(LIST_TYPE (PAIR_TYPE a b) -->
                 LIST_TYPE (PAIR_TYPE a b) -->
                 LIST_TYPE (PAIR_TYPE a b))
                 ((++) : ('a # 'b) list -> ('a # 'b) list -> ('a # 'b) list)``
    val (ii,ss) = match_term pat inv
    val th = INST ii (INST_TYPE ss th)
  in th end

val Eval_FUNION = Q.prove(
  `!v. (LIST_TYPE (PAIR_TYPE a b) --> LIST_TYPE (PAIR_TYPE a b) -->
         LIST_TYPE (PAIR_TYPE a b)) APPEND v ==>
        (FMAP_TYPE a b --> FMAP_TYPE a b --> FMAP_TYPE a b) $FUNION v`,
  rw[Arrow_def,AppReturns_def,FMAP_TYPE_def,FMAP_EQ_ALIST_def,PULL_EXISTS] \\
  first_x_assum(fn th => first_x_assum (qspec_then`refs`strip_assume_tac o MATCH_MP th)) \\
  fs [] \\ first_assum(part_match_exists_tac (hd o strip_conj) o concl) \\ fs[] \\ rw[] \\
  first_x_assum(fn th => first_x_assum (qspec_then`refs''`strip_assume_tac o MATCH_MP th)) \\
  fs [] \\ first_assum(part_match_exists_tac (hd o strip_conj) o concl) \\ fs[] \\
  first_assum(part_match_exists_tac (hd o strip_conj) o concl) \\ fs[] \\
  FULL_SIMP_TAC std_ss [ALOOKUP_APPEND,FUN_EQ_THM]
  THEN FULL_SIMP_TAC std_ss [FLOOKUP_DEF,FUNION_DEF,IN_UNION]
  THEN REPEAT STRIP_TAC THEN SRW_TAC [] [] THEN FULL_SIMP_TAC std_ss [])
  |> (fn th => MATCH_MP th append_eval)
  |> add_user_proved_v_thm;

*)

val _ = next_ml_names := ["delete"];
Definition ADEL_def:
  (ADEL [] z = []) /\
  (ADEL ((x:'a,y:'b)::xs) z = if x = z then ADEL xs z else (x,y)::ADEL xs z)
End
val ADEL_eval = cml_trans ADEL_def;

(*

Theorem ALOOKUP_ADEL[local]:
  !l a x. ALOOKUP (ADEL l a) x = if x = a then NONE else ALOOKUP l x
Proof
  Induct THEN SRW_TAC [] [ALOOKUP_def,ADEL_def] THEN Cases_on `h`
  THEN SRW_TAC [] [ALOOKUP_def,ADEL_def]
QED

Theorem FMAP_EQ_ALIST_ADEL[local]:
  !x l. FMAP_EQ_ALIST x l ==>
          FMAP_EQ_ALIST (x \\ a) (ADEL l a)
Proof
  FULL_SIMP_TAC std_ss [FMAP_EQ_ALIST_def,ALOOKUP_def,fmap_domsub,FUN_EQ_THM]
  THEN REPEAT STRIP_TAC THEN SRW_TAC [] [ALOOKUP_ADEL,FLOOKUP_DEF,DRESTRICT_DEF]
  THEN FULL_SIMP_TAC std_ss []
QED

val Eval_fmap_domsub = Q.prove(
  `!v. ((LIST_TYPE (PAIR_TYPE a b) --> a -->
          LIST_TYPE (PAIR_TYPE a b)) ADEL) v ==>
        ((FMAP_TYPE a b --> a --> FMAP_TYPE a b) $\\) v`,
  rw[Arrow_def,AppReturns_def,FMAP_TYPE_def,PULL_EXISTS] \\
  first_x_assum(fn th => first_x_assum (qspec_then`refs`strip_assume_tac o MATCH_MP th)) \\
  METIS_TAC[FMAP_EQ_ALIST_ADEL])
  |> (fn th => MATCH_MP th ADEL_eval)
  |> add_user_proved_v_thm;

*)

val _ =  ml_prog_update (close_module NONE);
