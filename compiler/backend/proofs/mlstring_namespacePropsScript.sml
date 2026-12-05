(*
  Proofs about mlstring_namespace: lookups in it are lookups in the
  namespace it stands for (ms_to_ns), and its operations preserve ms_wf.
*)
Theory mlstring_namespaceProps
Ancestors
  namespace namespaceProps mlstring_namespace mlmap[qualified]
Libs
  preamble

(* balanced_map trees ordered by fast_compare *)

Theorem fast_compare_Equal[local]:
  fast_compare x y = Equal ⇔ x = y
Proof
  metis_tac [mlstringTheory.TotOrd_fast_compare, totoTheory.TotOrd]
QED

Theorem map_ok_fast[local]:
  balanced_map$invariant fast_compare t ⇒ mlmap$map_ok (mlmap$Map fast_compare t)
Proof
  simp [mlmapTheory.map_ok_def, mlstringTheory.TotOrd_fast_compare]
QED

Theorem invariant_insert_fast[local]:
  balanced_map$invariant fast_compare t ⇒
  balanced_map$invariant fast_compare (balanced_map$insert fast_compare k x t)
Proof
  strip_tac
  \\ imp_res_tac map_ok_fast
  \\ drule mlmapTheory.insert_thm
  \\ simp [mlmapTheory.insert_def, mlmapTheory.map_ok_def]
QED

Theorem lookup_insert_fast[local]:
  balanced_map$invariant fast_compare t ⇒
  balanced_map$lookup fast_compare k' (balanced_map$insert fast_compare k x t) =
    if k = k' then SOME x else balanced_map$lookup fast_compare k' t
Proof
  strip_tac
  \\ imp_res_tac map_ok_fast
  \\ drule mlmapTheory.lookup_insert
  \\ simp [mlmapTheory.insert_def, mlmapTheory.lookup_def]
QED

Theorem singleton_insert_fast[local]:
  balanced_map$singleton k x =
    balanced_map$insert fast_compare k x balanced_map$Tip
Proof
  simp [balanced_mapTheory.insert_def]
QED

Theorem ALOOKUP_toAscList_fast:
  balanced_map$invariant fast_compare t ⇒
  ALOOKUP (balanced_map$toAscList t) k = balanced_map$lookup fast_compare k t
Proof
  strip_tac \\ irule balanced_mapTheory.ALOOKUP_toAscList
  \\ simp [comparisonTheory.TotOrder_imp_good_cmp, mlstringTheory.TotOrd_fast_compare,
           fast_compare_Equal]
QED

Theorem foldrWithKey_cons_acc[local]:
  ∀t acc. balanced_map$foldrWithKey (λk x xs. (k,x)::xs) acc t =
          balanced_map$foldrWithKey (λk x xs. (k,x)::xs) [] t ++ acc
Proof
  Induct \\ rewrite_tac [balanced_mapTheory.foldrWithKey_def, APPEND]
  \\ rpt strip_tac \\ BETA_TAC
  \\ once_asm_rewrite_tac [] \\ once_asm_rewrite_tac []
  \\ rewrite_tac [APPEND_NIL]
  \\ rewrite_tac [GSYM APPEND_ASSOC, APPEND]
QED

Theorem toAscList_Bin[local]:
  balanced_map$toAscList (balanced_map$Bin s k x l r) =
    balanced_map$toAscList l ++ [(k,x)] ++ balanced_map$toAscList r
Proof
  rewrite_tac [balanced_mapTheory.toAscList_def, balanced_mapTheory.foldrWithKey_def]
  \\ BETA_TAC
  \\ once_rewrite_tac [foldrWithKey_cons_acc]
  \\ rewrite_tac [APPEND_NIL, GSYM APPEND_ASSOC, APPEND]
QED

Theorem foldrWithKey_FOLDR:
  ∀t z. balanced_map$foldrWithKey f z t =
        FOLDR (λ(k,x) acc. f k x acc) z (balanced_map$toAscList t)
Proof
  Induct
  >- simp [balanced_mapTheory.foldrWithKey_def, balanced_mapTheory.toAscList_def]
  \\ simp [balanced_mapTheory.foldrWithKey_def, toAscList_Bin, FOLDR_APPEND]
QED

Theorem lookup_MEM_toAscList_fast[local]:
  ∀t k x.
    balanced_map$lookup fast_compare k t = SOME x ⇒
    MEM (k,x) (balanced_map$toAscList t)
Proof
  Induct
  >- simp [balanced_mapTheory.lookup_def]
  \\ rw [balanced_mapTheory.lookup_def, toAscList_Bin, AllCaseEqs()]
  \\ gvs [fast_compare_Equal]
QED

(* the bindings of a tree that ms_to_ns lists *)
Theorem ALOOKUP_ms_bindings:
  ALOOKUP (FILTER (λ(k,x). balanced_map$lookup fast_compare k t = SOME x)
             (balanced_map$toAscList t)) k =
  balanced_map$lookup fast_compare k t
Proof
  qmatch_goalsub_abbrev_tac ‘ALOOKUP bs k’
  \\ Cases_on ‘ALOOKUP bs k’
  >- (
    gvs [ALOOKUP_NONE, Abbr ‘bs’, MEM_MAP, MEM_FILTER, EXISTS_PROD]
    \\ Cases_on ‘balanced_map$lookup fast_compare k t’ \\ gvs []
    \\ metis_tac [lookup_MEM_toAscList_fast])
  \\ imp_res_tac ALOOKUP_MEM
  \\ gvs [Abbr ‘bs’, MEM_FILTER]
QED

Theorem ms_bindings_invariant:
  balanced_map$invariant fast_compare t ⇒
  FILTER (λ(k,x). balanced_map$lookup fast_compare k t = SOME x)
    (balanced_map$toAscList t) = balanced_map$toAscList t
Proof
  strip_tac
  \\ imp_res_tac map_ok_fast
  \\ drule mlmapTheory.MAP_FST_toAscList
  \\ simp [mlmapTheory.toAscList_def] \\ strip_tac
  \\ simp [FILTER_EQ_ID, EVERY_MEM, FORALL_PROD]
  \\ gvs [MEM_ALOOKUP, ALOOKUP_toAscList_fast]
QED

Theorem toAscList_eq_fast:
  balanced_map$invariant fast_compare t1 ∧
  balanced_map$invariant fast_compare t2 ∧
  (∀k. balanced_map$lookup fast_compare k t1 =
       balanced_map$lookup fast_compare k t2) ⇒
  balanced_map$toAscList t1 = balanced_map$toAscList t2
Proof
  strip_tac
  \\ imp_res_tac map_ok_fast
  \\ imp_res_tac mlmapTheory.MAP_FST_toAscList
  \\ gvs [mlmapTheory.toAscList_def, mlmapTheory.cmp_of_def, sorted_map]
  \\ ‘ALL_DISTINCT (balanced_map$toAscList t1) ∧
      ALL_DISTINCT (balanced_map$toAscList t2)’
    by metis_tac [ALL_DISTINCT_MAP]
  \\ irule sortingTheory.SORTED_ALL_DISTINCT_LIST_TO_SET_EQ
  \\ simp [EXTENSION, FORALL_PROD, MEM_ALOOKUP, ALOOKUP_toAscList_fast]
  \\ qexists_tac ‘inv_image (λx y. fast_compare x y = Less) FST’
  \\ simp []
  \\ assume_tac mlstringTheory.TotOrd_fast_compare
  \\ gvs [totoTheory.TotOrd, antisymmetric_def, transitive_def, inv_image_def]
  \\ metis_tac [EVAL “Greater = Less”]
QED

Theorem FOLDR_insert_fast:
  ∀l t.
    balanced_map$invariant fast_compare t ⇒
    balanced_map$invariant fast_compare
      (FOLDR (λ(k,x) t. balanced_map$insert fast_compare k x t) t l) ∧
    ∀k'. balanced_map$lookup fast_compare k'
           (FOLDR (λ(k,x) t. balanced_map$insert fast_compare k x t) t l) =
         case ALOOKUP l k' of
         | SOME x => SOME x
         | NONE => balanced_map$lookup fast_compare k' t
Proof
  Induct \\ simp [FORALL_PROD]
  \\ rpt gen_tac \\ strip_tac
  \\ first_x_assum drule \\ strip_tac
  \\ simp [invariant_insert_fast, lookup_insert_fast]
  \\ rw []
QED

Theorem ms_wf_msBind[local]:
  ms_wf e ⇒ ms_wf (msBind k x e)
Proof
  Cases_on ‘e’ \\ simp [ms_wf_def, msBind_def, invariant_insert_fast]
QED

Theorem ms_wf_simps[simp]:
  ms_wf msEmpty ∧
  (ms_wf (msLift mn e) ⇔ ms_wf e) ∧
  ms_wf (alist_to_ms l) ∧
  ms_wf (msSing n x) ∧
  (ms_wf e ⇒ ms_wf (msBind k x e)) ∧
  (ms_wf e ⇒ ms_wf (msBindList bs e)) ∧
  (ms_wf e1 ∧ ms_wf e2 ⇒ ms_wf (msAppend e1 e2))
Proof
  simp [ms_wf_def, msEmpty_def, msLift_def, alist_to_ms_def, msSing_def,
        balanced_mapTheory.fromList_def, balanced_mapTheory.empty_def,
        FOLDR_insert_fast, singleton_insert_fast, invariant_insert_fast,
        balanced_mapTheory.invariant_def, ms_wf_msBind]
  \\ conj_tac
  >- (
    simp [msBindList_def]
    \\ Induct_on ‘bs’ \\ simp [FORALL_PROD, ms_wf_msBind])
  \\ Cases_on ‘e1’ \\ Cases_on ‘e2’
  \\ simp [ms_wf_def, msAppend_def, foldrWithKey_FOLDR, FOLDR_insert_fast]
QED

Theorem ms_wf_msLookupMod:
  ∀e path e'. ms_wf e ∧ msLookupMod e path = SOME e' ⇒ ms_wf e'
Proof
  ho_match_mp_tac msLookupMod_ind
  \\ rw [msLookupMod_def, AllCaseEqs()]
  \\ first_x_assum irule
  \\ gvs [ms_wf_def, EVERY_MEM]
  \\ imp_res_tac ALOOKUP_MEM
  \\ first_x_assum drule \\ simp []
QED

Theorem ms_wf_msOpen:
  ms_wf e ∧ msOpen path e = SOME e' ⇒ ms_wf e'
Proof
  rw [msOpen_def] \\ metis_tac [ms_wf_msLookupMod]
QED

(* lookups are stated on the namespace an mlstring_namespace stands for *)
Theorem msLookup_nsLookup[simp]:
  msLookup e id = nsLookup (ms_to_ns e) id
Proof
  qid_spec_tac ‘id’ \\ qid_spec_tac ‘e’
  \\ ho_match_mp_tac msLookup_ind
  \\ rw [ms_to_ns_def, msLookup_def, nsLookup_def, ALOOKUP_MAP,
         ALOOKUP_ms_bindings]
  \\ Cases_on ‘ALOOKUP m mn’ \\ gvs []
QED

Theorem nsLookupMod_ms_to_ns:
  ∀e path. nsLookupMod (ms_to_ns e) path = OPTION_MAP ms_to_ns (msLookupMod e path)
Proof
  ho_match_mp_tac msLookupMod_ind
  \\ rw [ms_to_ns_def, msLookupMod_def, nsLookupMod_def, ALOOKUP_MAP]
  \\ Cases_on ‘ALOOKUP m mn’ \\ gvs []
QED

Theorem ms_to_ns_msEmpty[simp]:
  ms_to_ns msEmpty = nsEmpty
Proof
  simp [msEmpty_def, ms_to_ns_def, nsEmpty_def, balanced_mapTheory.empty_def,
        balanced_mapTheory.toAscList_def, balanced_mapTheory.foldrWithKey_def]
QED

Theorem ms_to_ns_msLift[simp]:
  ms_to_ns (msLift mn e) = nsLift mn (ms_to_ns e)
Proof
  simp [msLift_def, ms_to_ns_def, nsLift_def, balanced_mapTheory.empty_def,
        balanced_mapTheory.toAscList_def, balanced_mapTheory.foldrWithKey_def]
QED

(* namespaces with the same lookups *)
Definition ns_lookup_eq_def:
  ns_lookup_eq e1 e2 ⇔
    (∀id. nsLookup e1 id = nsLookup e2 id) ∧
    (∀path. nsLookupMod e1 path = NONE ⇔ nsLookupMod e2 path = NONE)
End

Theorem ns_lookup_eq_refl[simp]:
  ns_lookup_eq e e
Proof
  simp [ns_lookup_eq_def]
QED

Theorem ns_lookup_eq_sym:
  ns_lookup_eq e1 e2 ⇒ ns_lookup_eq e2 e1
Proof
  simp [ns_lookup_eq_def]
QED

Theorem ns_lookup_eq_trans:
  ns_lookup_eq e1 e2 ∧ ns_lookup_eq e2 e3 ⇒ ns_lookup_eq e1 e3
Proof
  simp [ns_lookup_eq_def]
QED

Theorem ns_lookup_eq_Bind:
  ALOOKUP v1 = ALOOKUP v2 ⇒ ns_lookup_eq (Bind v1 m) (Bind v2 m)
Proof
  rw [ns_lookup_eq_def]
  >- (Cases_on ‘id’ \\ simp [nsLookup_def])
  \\ Cases_on ‘path’ \\ simp [nsLookupMod_def]
QED

Theorem nsDom_ns_lookup_eq:
  ns_lookup_eq e1 e2 ⇒ nsDom e1 = nsDom e2 ∧ nsDomMod e1 = nsDomMod e2
Proof
  rw [ns_lookup_eq_def, nsDom_def, nsDomMod_def, EXTENSION, GSPECIFICATION,
      EXISTS_PROD]
  \\ first_x_assum (qspec_then ‘x’ mp_tac)
  \\ Cases_on ‘nsLookupMod e1 x’ \\ Cases_on ‘nsLookupMod e2 x’ \\ simp []
QED

Theorem ns_lookup_eq_msBind:
  ms_wf e ⇒ ns_lookup_eq (ms_to_ns (msBind k x e)) (nsBind k x (ms_to_ns e))
Proof
  Cases_on ‘e’ \\ rw [ms_wf_def, msBind_def, ms_to_ns_def, nsBind_def]
  \\ irule ns_lookup_eq_Bind
  \\ rw [FUN_EQ_THM, ALOOKUP_ms_bindings, lookup_insert_fast]
QED

Theorem ns_lookup_eq_msAppend:
  ms_wf e1 ∧ ms_wf e2 ⇒
  ns_lookup_eq (ms_to_ns (msAppend e1 e2)) (nsAppend (ms_to_ns e1) (ms_to_ns e2))
Proof
  Cases_on ‘e1’ \\ Cases_on ‘e2’
  \\ rw [ms_wf_def, msAppend_def, ms_to_ns_def, nsAppend_def]
  \\ irule ns_lookup_eq_Bind
  \\ rw [FUN_EQ_THM, ALOOKUP_ms_bindings, foldrWithKey_FOLDR, FOLDR_insert_fast,
         ALOOKUP_toAscList_fast, ALOOKUP_APPEND]
QED

Theorem ns_lookup_eq_alist_to_ms:
  ns_lookup_eq (ms_to_ns (alist_to_ms l)) (alist_to_ns l)
Proof
  rw [alist_to_ms_def, ms_to_ns_def, alist_to_ns_def]
  \\ irule ns_lookup_eq_Bind
  \\ rw [FUN_EQ_THM, ALOOKUP_ms_bindings, balanced_mapTheory.fromList_def,
         balanced_mapTheory.empty_def, FOLDR_insert_fast,
         balanced_mapTheory.invariant_def, balanced_mapTheory.lookup_def]
  \\ CASE_TAC
QED

Theorem ns_lookup_eq_msSing:
  ns_lookup_eq (ms_to_ns (msSing k x)) (nsSing k x)
Proof
  rw [msSing_def, ms_to_ns_def, nsSing_def, singleton_insert_fast]
  \\ irule ns_lookup_eq_Bind
  \\ rw [FUN_EQ_THM, ALOOKUP_ms_bindings, lookup_insert_fast,
         balanced_mapTheory.invariant_def, balanced_mapTheory.lookup_def]
QED

Theorem ns_lookup_eq_msBindList:
  ms_wf e ⇒ ns_lookup_eq (ms_to_ns (msBindList l e)) (nsBindList l (ms_to_ns e))
Proof
  namedCases_on ‘e’ ["vs ms"] \\ rw [ms_wf_def]
  \\ ‘∀l. ∃vs'. msBindList l (MsBind vs ms) = MsBind vs' ms ∧
               balanced_map$invariant fast_compare vs' ∧
               ∀k. balanced_map$lookup fast_compare k vs' =
                   case ALOOKUP l k of
                   | SOME x => SOME x
                   | NONE => balanced_map$lookup fast_compare k vs’
    by (
      Induct \\ simp [msBindList_def, FORALL_PROD]
      \\ gvs [GSYM msBindList_def] \\ rw []
      \\ simp [msBind_def, invariant_insert_fast, lookup_insert_fast]
      \\ rw [])
  \\ ‘∀l. nsBindList l (ms_to_ns (MsBind vs ms)) =
          Bind (l ++ balanced_map$toAscList vs) (MAP (λ(mn,e). (mn, ms_to_ns e)) ms)’
    by (
      Induct \\ simp [nsBindList_def, FORALL_PROD, ms_to_ns_def, ms_bindings_invariant]
      \\ gvs [GSYM nsBindList_def, ms_to_ns_def, nsBind_def, ms_bindings_invariant])
  \\ qpat_x_assum ‘∀l. ∃vs'. _’ (qspec_then ‘l’ strip_assume_tac)
  \\ simp [ms_to_ns_def, ms_bindings_invariant]
  \\ irule ns_lookup_eq_Bind
  \\ rw [FUN_EQ_THM, ALOOKUP_toAscList_fast, ALOOKUP_APPEND]
QED

Theorem lookup_msAppend_fast[local]:
  balanced_map$invariant fast_compare v1 ∧
  balanced_map$invariant fast_compare v2 ⇒
  balanced_map$invariant fast_compare
    (balanced_map$foldrWithKey
       (λk x t. balanced_map$insert fast_compare k x t) v2 v1) ∧
  ∀k. balanced_map$lookup fast_compare k
        (balanced_map$foldrWithKey
           (λk x t. balanced_map$insert fast_compare k x t) v2 v1) =
      case balanced_map$lookup fast_compare k v1 of
      | NONE => balanced_map$lookup fast_compare k v2
      | SOME x => SOME x
Proof
  rw [foldrWithKey_FOLDR, FOLDR_insert_fast, ALOOKUP_toAscList_fast]
QED

(* for well-formed namespaces, ms_to_ns (msAppend e1 e2) is determined by
   ms_to_ns e1 and ms_to_ns e2 *)
Theorem ms_to_ns_msAppend_cong:
  ms_wf a ∧ ms_wf a' ∧ ms_wf b ∧ ms_wf b' ∧
  ms_to_ns a = ms_to_ns a' ∧ ms_to_ns b = ms_to_ns b' ⇒
  ms_to_ns (msAppend a b) = ms_to_ns (msAppend a' b')
Proof
  map_every Cases_on [‘a’, ‘a'’, ‘b’, ‘b'’]
  \\ rw [ms_wf_def, msAppend_def, ms_to_ns_def]
  \\ gvs [ms_bindings_invariant, lookup_msAppend_fast]
  \\ irule toAscList_eq_fast
  \\ simp [lookup_msAppend_fast, GSYM ALOOKUP_toAscList_fast]
QED

Theorem ms_to_ns_msAppend_assoc:
  ms_wf a ∧ ms_wf b ∧ ms_wf c ⇒
  ms_to_ns (msAppend a (msAppend b c)) = ms_to_ns (msAppend (msAppend a b) c)
Proof
  namedCases_on ‘a’ ["va ma"] \\ namedCases_on ‘b’ ["vb mb"]
  \\ namedCases_on ‘c’ ["vc mc"]
  \\ rw [ms_wf_def, msAppend_def, ms_to_ns_def]
  \\ gvs [ms_bindings_invariant, lookup_msAppend_fast]
  \\ irule toAscList_eq_fast
  \\ simp [lookup_msAppend_fast]
  \\ gen_tac \\ Cases_on ‘balanced_map$lookup fast_compare k va’ \\ simp []
QED

Theorem ms_to_ns_msAppend_msEmpty:
  ms_wf e ⇒ ms_to_ns (msAppend e msEmpty) = ms_to_ns e
Proof
  namedCases_on ‘e’ ["v m"]
  \\ rw [ms_wf_def, msAppend_def, msEmpty_def, balanced_mapTheory.empty_def,
         ms_to_ns_def]
  \\ gvs [ms_bindings_invariant, lookup_msAppend_fast,
          balanced_mapTheory.invariant_def]
  \\ irule toAscList_eq_fast
  \\ simp [lookup_msAppend_fast, balanced_mapTheory.invariant_def,
           balanced_mapTheory.lookup_def]
  \\ gen_tac \\ CASE_TAC
QED

Theorem ns_lookup_eq_nsAll2:
  ns_lookup_eq e2 e3 ⇒ (nsAll2 R e1 e2 ⇔ nsAll2 R e1 e3)
Proof
  rw [nsAll2_def, nsSub_def, ns_lookup_eq_def] \\ metis_tac []
QED

(* nsAll2, nsDom and nsDomMod see an mlstring_namespace operation as the
   corresponding namespace operation *)
Theorem nsAll2_ms_to_ns[simp]:
  (ms_wf m ⇒
   (nsAll2 R e (ms_to_ns (msBind k x m)) ⇔ nsAll2 R e (nsBind k x (ms_to_ns m)))) ∧
  (ms_wf m1 ∧ ms_wf m2 ⇒
   (nsAll2 R e (ms_to_ns (msAppend m1 m2)) ⇔
      nsAll2 R e (nsAppend (ms_to_ns m1) (ms_to_ns m2)))) ∧
  (nsAll2 R e (ms_to_ns (alist_to_ms l)) ⇔ nsAll2 R e (alist_to_ns l)) ∧
  (nsAll2 R e (ms_to_ns (msSing k x)) ⇔ nsAll2 R e (nsSing k x)) ∧
  (ms_wf m ⇒
   (nsAll2 R e (ms_to_ns (msBindList l m)) ⇔
      nsAll2 R e (nsBindList l (ms_to_ns m))))
Proof
  rpt conj_tac \\ rpt strip_tac \\ irule ns_lookup_eq_nsAll2
  \\ simp [ns_lookup_eq_msBind, ns_lookup_eq_msAppend, ns_lookup_eq_alist_to_ms,
           ns_lookup_eq_msSing, ns_lookup_eq_msBindList]
QED

Theorem nsDom_ms_to_ns[simp]:
  (ms_wf m ⇒
   nsDom (ms_to_ns (msBind k x m)) = nsDom (nsBind k x (ms_to_ns m)) ∧
   nsDomMod (ms_to_ns (msBind k x m)) = nsDomMod (nsBind k x (ms_to_ns m))) ∧
  (ms_wf m1 ∧ ms_wf m2 ⇒
   nsDom (ms_to_ns (msAppend m1 m2)) = nsDom (nsAppend (ms_to_ns m1) (ms_to_ns m2)) ∧
   nsDomMod (ms_to_ns (msAppend m1 m2)) =
     nsDomMod (nsAppend (ms_to_ns m1) (ms_to_ns m2))) ∧
  nsDom (ms_to_ns (alist_to_ms l)) = nsDom (alist_to_ns l) ∧
  nsDomMod (ms_to_ns (alist_to_ms l)) = nsDomMod (alist_to_ns l) ∧
  nsDom (ms_to_ns (msSing k x)) = nsDom (nsSing k x) ∧
  nsDomMod (ms_to_ns (msSing k x)) = nsDomMod (nsSing k x) ∧
  (ms_wf m ⇒
   nsDom (ms_to_ns (msBindList l m)) = nsDom (nsBindList l (ms_to_ns m)) ∧
   nsDomMod (ms_to_ns (msBindList l m)) = nsDomMod (nsBindList l (ms_to_ns m)))
Proof
  metis_tac [nsDom_ns_lookup_eq, ns_lookup_eq_msBind, ns_lookup_eq_msAppend,
             ns_lookup_eq_alist_to_ms, ns_lookup_eq_msSing, ns_lookup_eq_msBindList]
QED

(* lookups in the result of an mlstring_namespace operation, as lookups in the
   result of the corresponding namespace operation *)
Theorem nsLookup_ms_to_ns_ops[simp]:
  (ms_wf m ⇒
   nsLookup (ms_to_ns (msBind k x m)) id = nsLookup (nsBind k x (ms_to_ns m)) id) ∧
  (ms_wf m1 ∧ ms_wf m2 ⇒
   nsLookup (ms_to_ns (msAppend m1 m2)) id =
     nsLookup (nsAppend (ms_to_ns m1) (ms_to_ns m2)) id) ∧
  nsLookup (ms_to_ns (alist_to_ms l)) id = nsLookup (alist_to_ns l) id ∧
  nsLookup (ms_to_ns (msSing k x)) id = nsLookup (nsSing k x) id ∧
  (ms_wf m ⇒
   nsLookup (ms_to_ns (msBindList l m)) id =
     nsLookup (nsBindList l (ms_to_ns m)) id)
Proof
  metis_tac [ns_lookup_eq_def, ns_lookup_eq_msBind, ns_lookup_eq_msAppend,
             ns_lookup_eq_alist_to_ms, ns_lookup_eq_msSing, ns_lookup_eq_msBindList]
QED

Theorem nsOpen_ms_to_ns:
  nsOpen path (ms_to_ns e) = OPTION_MAP ms_to_ns (msOpen path e)
Proof
  rw [nsOpen_def, msOpen_def, nsLookupMod_ms_to_ns]
QED
