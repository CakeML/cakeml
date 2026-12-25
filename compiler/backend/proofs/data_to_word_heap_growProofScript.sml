(*
  Part of the correctness proof for data_to_word: heap growth in malloc
  mode (grow_heap) preserves the memory relation.
*)
Theory data_to_word_heap_growProof
Ancestors
  data_to_word_memoryProof wordSem set_sep gc_shared misc mallocSem
  data_to_word
Libs
  preamble helperLib

(* word_heap is a word_list whose contents do not depend on the address *)

Theorem word_el_eq_word_list_gen:
   !hs curr frame.
      (word_el (curr:'a word) hs conf * frame) (fun2set (m,dm)) ==>
      ?xs. (word_list curr xs * frame) (fun2set (m,dm)) /\
           el_length hs = LENGTH xs /\
           !frame1 (curr1:'a word) m1 dm1. (word_list curr1 xs * frame1) (fun2set (m1,dm1)) ==>
            (word_el curr1 hs conf * frame1) (fun2set (m1,dm1))
Proof
  Cases \\ fs [word_el_def,el_length_def,word_list_exists_def]
  \\ fs [SEP_CLAUSES,SEP_EXISTS_THM]
  \\ full_simp_tac (std_ss++sep_cond_ss) [cond_STAR]
  THEN1 (rw [] \\ asm_exists_tac \\ fs [] \\ rpt strip_tac \\ asm_exists_tac \\ fs[])
  THEN1 (rw [] \\ fs [GSYM word_list_def] \\ asm_exists_tac \\ fs[] \\ rpt strip_tac
         \\ qexists_tac `xs` \\ fs[])
  \\ Cases_on `b` \\ fs [word_el_def]
  \\ rw [] \\ pairarg_tac \\ fs []
  \\ fs [SEP_CLAUSES,SEP_EXISTS_THM]
  \\ full_simp_tac (std_ss++sep_cond_ss) [cond_STAR]
  \\ asm_exists_tac \\ fs []
  \\ Cases_on `q` \\ fs [word_payload_def] \\ rfs [] \\ rveq \\ fs []
QED

Theorem word_heap_eq_word_list_gen:
   !(hs:'a ml_heap) curr frame.
      (word_heap (curr:'a word) (hs:'a ml_heap) conf * frame) (fun2set (m,dm)) ==>
      ?xs. (word_list curr xs * frame) (fun2set (m,dm)) /\
            heap_length hs = LENGTH xs /\
            !(curr1:'a word) frame1 m1 dm1. (word_list curr1 xs * frame1) (fun2set (m1,dm1))
              ==> (word_heap curr1 hs conf * frame1) (fun2set (m1,dm1))
Proof
  Induct
  >- rw[word_list_def,word_heap_def]
  \\ rw [] \\ fs [word_heap_def] \\ fs [GSYM STAR_ASSOC]
  \\ drule word_el_eq_word_list_gen
  \\ strip_tac \\ pop_assum mp_tac \\ SEP_F_TAC \\ rpt strip_tac
  \\ qexists_tac `xs ++ xs'`
  \\ fs [word_list_APPEND,AC STAR_ASSOC STAR_COMM,heap_length_def] \\ rfs []
  \\ rpt strip_tac
  \\ fs[STAR_ASSOC]
  \\ first_x_assum drule
  \\ strip_tac
  \\ qabbrev_tac `a1 = word_heap (curr + bytes_in_word * n2w (LENGTH xs)) hs conf`
  \\ fs[AC STAR_ASSOC STAR_COMM]
  \\ fs[STAR_ASSOC] \\ SEP_F_TAC \\ fs[AC STAR_ASSOC STAR_COMM]
QED

(* the domain and contents of a word_list *)

Theorem malloc_span_SUC:
  good_dimindex (:'a) ==>
  malloc_span (a:'a word) (SUC n * (dimindex (:'a) DIV 8)) =
  a INSERT malloc_span (a + bytes_in_word) (n * (dimindex (:'a) DIV 8))
Proof
  strip_tac
  \\ `0 < dimindex (:'a) DIV 8` by fs [good_dimindex_def]
  \\ rw [malloc_span_def,EXTENSION,LT_MULT_RCANCEL]
  \\ eq_tac \\ rw []
  >- (Cases_on `j` \\ fs []
      \\ disj2_tac \\ qexists_tac `n'`
      \\ fs [ADD1,GSYM word_add_n2w,WORD_LEFT_ADD_DISTRIB])
  >- (qexists_tac `0` \\ fs [])
  \\ qexists_tac `SUC j`
  \\ fs [ADD1,GSYM word_add_n2w,WORD_LEFT_ADD_DISTRIB]
QED

Theorem word_list_fun2set_dom:
  !xs a d. good_dimindex (:'a) /\ word_list (a:'a word) xs (fun2set (m,d)) ==>
    d = malloc_span a (LENGTH xs * (dimindex (:'a) DIV 8))
Proof
  Induct \\ rw [word_list_def]
  >- fs [emp_def,fun2set_EMPTY,malloc_span_def]
  \\ fs [set_sepTheory.one_fun2set]
  \\ first_x_assum drule \\ strip_tac
  \\ simp [malloc_span_SUC]
  \\ pop_assum (SUBST1_TAC o GSYM)
  \\ simp [INSERT_DELETE]
QED

Theorem word_list_fun2set_read:
  !xs a d. word_list (a:'a word) xs (fun2set (m,d)) ==>
    !i. i < LENGTH xs ==> m (a + bytes_in_word * n2w i) = EL i xs
Proof
  Induct \\ rw [word_list_def] \\ fs [set_sepTheory.one_fun2set]
  \\ Cases_on `i` \\ fs []
  \\ first_x_assum drule \\ disch_then (qspec_then `n` mp_tac)
  \\ simp [n2w_SUC,WORD_LEFT_ADD_DISTRIB,WORD_ADD_ASSOC]
QED

Theorem word_list_fun2set_intro:
  !xs a. good_dimindex (:'a) /\
    LENGTH xs * (dimindex (:'a) DIV 8) < dimword (:'a) /\
    (!i. i < LENGTH xs ==> m (a + bytes_in_word * n2w i) = EL i xs) ==>
    word_list (a:'a word) xs
      (fun2set (m,malloc_span a (LENGTH xs * (dimindex (:'a) DIV 8))))
Proof
  Induct \\ rw [word_list_def]
  >- simp [emp_def,fun2set_EMPTY,malloc_span_def]
  \\ simp [malloc_span_SUC,set_sepTheory.one_fun2set]
  \\ conj_tac >- (first_x_assum (qspec_then `0` mp_tac) \\ simp [])
  \\ sg `a NOTIN malloc_span (a + bytes_in_word) (LENGTH xs * (dimindex (:'a) DIV 8))`
  >- (
    simp [malloc_span_def] \\ rpt strip_tac
    \\ `0 < dimindex (:'a) DIV 8` by fs [good_dimindex_def]
    \\ CCONTR_TAC \\ fs []
    \\ `bytes_in_word + bytes_in_word * n2w j = 0w:'a word` by
      metis_tac [WORD_ADD_ASSOC,WORD_ADD_0,WORD_EQ_ADD_LCANCEL]
    \\ pop_assum mp_tac
    \\ simp [bytes_in_word_def,word_mul_n2w,word_add_n2w]
    \\ `(j + 1) * (dimindex (:'a) DIV 8) <= LENGTH xs * (dimindex (:'a) DIV 8)` by
      (irule LESS_MONO_MULT \\ decide_tac)
    \\ `SUC (LENGTH xs) * (dimindex (:'a) DIV 8) =
        LENGTH xs * (dimindex (:'a) DIV 8) + dimindex (:'a) DIV 8` by simp [MULT]
    \\ `(j + 1) * (dimindex (:'a) DIV 8) =
        j * (dimindex (:'a) DIV 8) + dimindex (:'a) DIV 8` by simp [RIGHT_ADD_DISTRIB]
    \\ `j * (dimindex (:'a) DIV 8) + dimindex (:'a) DIV 8 < dimword (:'a)` by
      decide_tac
    \\ simp [LESS_MOD])
  \\ simp [DELETE_INSERT,DELETE_NON_ELEMENT_RWT]
  \\ first_x_assum irule \\ rw []
  >- (first_x_assum (qspec_then `SUC i` mp_tac)
      \\ simp [n2w_SUC,WORD_LEFT_ADD_DISTRIB,WORD_ADD_ASSOC])
  \\ fs [ADD1,RIGHT_ADD_DISTRIB]
QED

(* copying a block of words to a disjoint block *)

Theorem bytes_in_word_SUC_offset:
  (a:'a word) + bytes_in_word * n2w (SUC i) =
  a + bytes_in_word + bytes_in_word * n2w i
Proof
  simp [n2w_SUC,WORD_LEFT_ADD_DISTRIB]
  \\ metis_tac [WORD_ADD_ASSOC,WORD_ADD_COMM]
QED

Theorem bytes_in_word_offset_neq:
  good_dimindex (:'a) /\ 0 < n /\ n * (dimindex (:'a) DIV 8) < dimword (:'a) ==>
  (b:'a word) <> b + bytes_in_word * n2w n
Proof
  rpt strip_tac
  \\ `bytes_in_word * n2w n = 0w:'a word` by
    metis_tac [WORD_ADD_0,WORD_EQ_ADD_LCANCEL]
  \\ pop_assum mp_tac \\ simp [bytes_in_word_def,word_mul_n2w]
  \\ `0 < dimindex (:'a) DIV 8` by fs [good_dimindex_def]
  \\ `dimindex (:'a) DIV 8 * n < dimword (:'a)` by fs []
  \\ simp [LESS_MOD]
QED

Theorem heap_copy_thm:
  !k (a:'a word) b m dom m2.
    heap_copy k a b m dom = SOME m2 /\ good_dimindex (:'a) /\
    k * (dimindex (:'a) DIV 8) < dimword (:'a) /\
    (!i j. i < k /\ j < k ==>
           a + bytes_in_word * n2w i <> b + bytes_in_word * n2w j) ==>
    (!i. i < k ==> m2 (b + bytes_in_word * n2w i) = m (a + bytes_in_word * n2w i)) /\
    (!x. (!i. i < k ==> x <> b + bytes_in_word * n2w i) ==> m2 x = m x)
Proof
  Induct \\ simp [heap_copy_def] \\ rpt gen_tac \\ strip_tac
  \\ first_x_assum drule
  \\ impl_tac
  >- (
    simp [] \\ conj_tac >- fs [MULT]
    \\ rw [] \\ first_x_assum (qspecl_then [`SUC i`,`SUC j`] mp_tac)
    \\ simp [bytes_in_word_SUC_offset])
  \\ strip_tac
  \\ `!i. i < k ==> b <> b + bytes_in_word + bytes_in_word * n2w i` by
    (rw [GSYM bytes_in_word_SUC_offset]
     \\ irule bytes_in_word_offset_neq \\ simp []
     \\ `SUC i * (dimindex (:'a) DIV 8) <= SUC k * (dimindex (:'a) DIV 8)` by
       (irule LESS_MONO_MULT \\ decide_tac)
     \\ decide_tac)
  \\ `!i. i < k ==> b <> a + bytes_in_word + bytes_in_word * n2w i` by
    (rw [] \\ first_x_assum (qspecl_then [`SUC i`,`0`] mp_tac)
     \\ simp [bytes_in_word_SUC_offset])
  \\ conj_tac
  >- (
    Cases \\ rw []
    \\ qpat_x_assum `!i. i < k ==> m2 _ = _` (qspec_then `n` mp_tac)
    \\ fs [bytes_in_word_SUC_offset,APPLY_UPDATE_THM])
  \\ rw []
  \\ qpat_x_assum `!x. _ ==> m2 x = _` (qspec_then `x` mp_tac)
  \\ impl_tac
  >- (rw [] \\ first_x_assum (qspec_then `SUC i` mp_tac)
      \\ simp [bytes_in_word_SUC_offset])
  \\ first_x_assum (qspec_then `0` mp_tac) \\ simp [APPLY_UPDATE_THM]
QED

Theorem heap_copy_IS_SOME:
  !k (a:'a word) b m dom.
    (!i. i < k ==> a + bytes_in_word * n2w i IN dom /\
                   b + bytes_in_word * n2w i IN dom) ==>
    ?m2. heap_copy k a b m dom = SOME m2
Proof
  Induct \\ simp [heap_copy_def] \\ rpt strip_tac
  \\ qpat_assum `!i. i < SUC k ==> _` (qspec_then `0` mp_tac)
  \\ simp_tac (srw_ss()) [WORD_MULT_CLAUSES] \\ strip_tac
  \\ first_x_assum irule \\ rw []
  \\ first_x_assum (qspec_then `SUC i` mp_tac)
  \\ simp [bytes_in_word_SUC_offset]
QED

(* adding unused space at the end of the abstract heap *)

Theorem isSomeDataElement_heap_expand:
  isSomeDataElement (heap_lookup p (heap ++ heap_expand n)) =
  isSomeDataElement (heap_lookup p heap)
Proof
  fs [isSomeDataElement_def,heap_lookup_expand_eq_SOME]
QED

Theorem ADDR_MAP_FUN_FMAP_I:
  !xs. FINITE D /\ (!p d. MEM (Pointer p d) xs ==> p IN D) ==>
       ADDR_MAP ($' (FUN_FMAP I D)) xs = xs
Proof
  Induct >- rw [ADDR_MAP_def]
  \\ Cases \\ rw [ADDR_MAP_def,FUN_FMAP_DEF]
  \\ metis_tac []
QED

Theorem abs_ml_inv_heap_grow:
  abs_ml_inv conf stack refs (roots,H ++ heap_expand sp,be,a,sp,0,gens) limit /\
  heap_length H = a /\ conf.gc_kind = Simple ==>
  abs_ml_inv conf stack refs
    (roots,H ++ heap_expand sp2,be,a,sp2,0,gens) (a + sp2)
Proof
  rw [abs_ml_inv_def]
  >- (fs [roots_ok_def,isSomeDataElement_heap_expand] \\ metis_tac [])
  >- (
    fs [heap_ok_def,heap_length_APPEND,heap_length_heap_expand,FILTER_APPEND,
        isSomeDataElement_heap_expand,heap_expand_def]
    \\ rw [] \\ fs [isForwardPointer_def] \\ metis_tac [])
  >- fs [gc_kind_inv_def]
  >- (
    fs [unused_space_inv_def,heap_length_APPEND,heap_length_heap_expand,
        heap_lookup_APPEND]
    \\ rw [heap_expand_def,heap_lookup_def])
  \\ qabbrev_tac `D = {p | isSomeDataElement (heap_lookup p (H ++ heap_expand sp))}`
  \\ `FINITE D` by
    (irule SUBSET_FINITE_I \\ qexists_tac `count (heap_length (H ++ heap_expand sp))`
     \\ rw [SUBSET_DEF,Abbr`D`,isSomeDataElement_def]
     \\ imp_res_tac heap_lookup_LESS \\ fs [])
  \\ drule_at (Pos last) bc_stack_ref_inv_gc_related_roots_heap
  \\ disch_then irule
  \\ qexists_tac `FUN_FMAP I D`
  \\ `!ptr u. MEM (Pointer ptr u) roots ==> ptr IN D` by
    (fs [roots_ok_def,Abbr`D`] \\ metis_tac [])
  \\ `!i xs l d ptr u. heap_lookup i (H ++ heap_expand sp) = SOME (DataElement xs l d) /\
                     MEM (Pointer ptr u) xs ==> ptr IN D` by
    (fs [heap_ok_def,Abbr`D`] \\ rw []
     \\ drule heap_lookup_MEM \\ rw [] \\ metis_tac [])
  \\ simp [gc_related_roots_heap_def,gc_related_def,FUN_FMAP_DEF]
  \\ rpt conj_tac
  >- (rw [INJ_DEF,FUN_FMAP_DEF] \\ fs [Abbr`D`,isSomeDataElement_heap_expand])
  >- fs [Abbr`D`]
  >- (
    rpt gen_tac \\ strip_tac
    \\ `ADDR_MAP ($' (FUN_FMAP I D)) xs = xs` by
      (irule ADDR_MAP_FUN_FMAP_I \\ metis_tac [])
    \\ fs [heap_lookup_expand_eq_SOME] \\ metis_tac [])
  >- (irule EQ_SYM \\ irule ADDR_MAP_FUN_FMAP_I \\ metis_tac [])
  \\ metis_tac []
QED

(* in malloc mode, both heap halves are malloc'd blocks, and their length
   len stays within the limits HeapMin and HeapMax, which are word aligned
   and at most lim *)

Definition heap_lims_ok_def:
  heap_lims_ok lim (st:store_name |-> 'a word_loc) (len:'a word) <=>
    ?mn mx.
      FLOOKUP st HeapMin = SOME (Word (bytes_in_word * n2w mn)) /\
      FLOOKUP st HeapMax = SOME (Word (bytes_in_word * n2w mx)) /\
      mn <= mx /\ w2n len <= mx * (dimindex (:'a) DIV 8) /\
      mx * (dimindex (:'a) DIV 8) <= lim
End

Definition heap_halves_ok_def:
  heap_halves_ok lim (st:store_name |-> 'a word_loc) (dm:'a word set) arena mst <=>
    ?curr other len.
      FLOOKUP st CurrHeap = SOME (Word curr) /\
      FLOOKUP st OtherHeap = SOME (Word other) /\
      FLOOKUP st HeapLength = SOME (Word len) /\
      FLOOKUP st EndOfHeap = SOME (Word (curr + len)) /\
      (curr,w2n len) IN mst /\ (other,w2n len) IN mst /\
      malloc_inv arena dm mst /\ (!p n. (p,n) IN mst ==> 0 < n) /\
      heap_lims_ok lim st len
End

(* the invariant kept between GCs: EndOfHeap moves when refs are allocated *)
Definition heap_halves_inv_def:
  heap_halves_inv lim (st:store_name |-> 'a word_loc) (dm:'a word set) arena mst <=>
    ?curr other len.
      FLOOKUP st CurrHeap = SOME (Word curr) /\
      FLOOKUP st OtherHeap = SOME (Word other) /\
      FLOOKUP st HeapLength = SOME (Word len) /\
      (curr,w2n len) IN mst /\ (other,w2n len) IN mst /\
      malloc_inv arena dm mst /\ (!p n. (p,n) IN mst ==> 0 < n) /\
      heap_lims_ok lim st len
End

Theorem heap_halves_ok_IMP_inv:
  heap_halves_ok lim st dm arena mst ==> heap_halves_inv lim st dm arena mst
Proof
  rw [heap_halves_ok_def,heap_halves_inv_def] \\ metis_tac []
QED

Theorem heap_lims_ok_FUPDATE[simp]:
  k <> HeapMin /\ k <> HeapMax ==>
  (heap_lims_ok lim (st |+ (k,v)) len <=> heap_lims_ok lim st len)
Proof
  simp [heap_lims_ok_def,FLOOKUP_UPDATE]
QED

Theorem heap_halves_inv_FUPDATE[simp]:
  k <> CurrHeap /\ k <> OtherHeap /\ k <> HeapLength /\
  k <> HeapMin /\ k <> HeapMax ==>
  (heap_halves_inv lim (st |+ (k,v)) dm arena mst <=>
   heap_halves_inv lim st dm arena mst)
Proof
  simp [heap_halves_inv_def,FLOOKUP_UPDATE]
QED

(* the Simple GC swaps the halves and resets EndOfHeap *)
Theorem word_gc_fun_heap_halves_ok:
  word_gc_fun c (xs,m,dm,s) = SOME (ys,m1,s1) /\ c.gc_kind = Simple /\
  heap_halves_inv lim s dm arena mst ==>
  heap_halves_ok lim s1 dm arena mst
Proof
  rw [word_gcFunctionsTheory.word_gc_fun_def,heap_halves_ok_def,heap_halves_inv_def]
  \\ rpt (pairarg_tac \\ gvs [])
  \\ gvs [AllCaseEqs(),FUPDATE_LIST_THM,FLOOKUP_UPDATE,FLOOKUP_DEF]
  \\ qexistsl_tac [`other`,`curr`,`len`]
  \\ fs [FAPPLY_FUPDATE_THM,WORD_ADD_COMM,theWord_def]
  \\ first_assum ACCEPT_TAC
QED

Theorem grow_heap_FLOOKUP:
  grow_heap arena (m,dm,st,mst,orc) = SOME (r,m1,dm1,st1,mst1,orc1) /\
  ~MEM k [CurrHeap; OtherHeap; NextFree; GlobReal; HeapLength; EndOfHeap;
          TriggerGC; Temp 0w] ==>
  FLOOKUP st1 k = FLOOKUP st k
Proof
  simp [grow_heap_def] \\ rpt (TOP_CASE_TAC \\ gvs [])
  \\ rpt (pairarg_tac \\ gvs []) \\ strip_tac \\ gvs [AllCaseEqs()]
  \\ rw [FLOOKUP_UPDATE,FUPDATE_LIST_THM] \\ gvs []
QED

Theorem malloc_inv_some_eq:
  malloc_inv arena dom mst /\ (!p n. (p,n) IN mst ==> 0 < n) /\
  (a:'a word,n) IN mst ==>
  (some n'. (a,n') IN mst) = SOME n
Proof
  rw [] \\ DEEP_INTRO_TAC some_intro \\ rw []
  >- (CCONTR_TAC \\ fs [malloc_inv_def]
      \\ first_x_assum (qspecl_then [`a`,`x`,`a`,`n`] mp_tac)
      \\ simp [IN_DISJOINT,malloc_span_def]
      \\ simp [PULL_EXISTS] \\ qexistsl_tac [`0`,`0`] \\ simp []
      \\ metis_tac [])
  \\ metis_tac []
QED

Theorem fun2set_STAR_split:
  (p * q) (fun2set (m,d)) ==>
  ?d1 d2. d = d1 UNION d2 /\ DISJOINT d1 d2 /\
          p (fun2set (m,d1)) /\ q (fun2set (m,d2))
Proof
  rw [STAR_def,SPLIT_def]
  \\ qexistsl_tac [`IMAGE FST u`,`IMAGE FST v`]
  \\ `!x. x IN u \/ x IN v ==> SND x = m (FST x) /\ FST x IN d` by
    (rpt strip_tac
     \\ `x IN fun2set (m,d)` by
       (qpat_x_assum `_ = fun2set _` (SUBST1_TAC o GSYM) \\ simp [])
     \\ fs [fun2set_def])
  \\ `u = fun2set (m,IMAGE FST u) /\ v = fun2set (m,IMAGE FST v)` by
    (rw [fun2set_def,EXTENSION,EXISTS_PROD] \\ eq_tac \\ rw []
     \\ metis_tac [PAIR,FST,SND])
  \\ rpt conj_tac
  >- (qpat_x_assum `u UNION v = _` mp_tac
      \\ rw [EXTENSION,fun2set_def,EXISTS_PROD] \\ metis_tac [PAIR,FST,SND])
  >- (fs [IN_DISJOINT] \\ rw [] \\ CCONTR_TAC \\ fs []
      \\ metis_tac [PAIR,FST,SND])
  >- metis_tac []
  \\ metis_tac []
QED

Theorem word_list_exists_malloc_span:
  good_dimindex (:'a) /\ n * (dimindex (:'a) DIV 8) < dimword (:'a) ==>
  word_list_exists (a:'a word) n
    (fun2set (m,malloc_span a (n * (dimindex (:'a) DIV 8))))
Proof
  rw [word_list_exists_def,SEP_EXISTS_THM,cond_STAR]
  \\ qexists_tac `GENLIST (\i. m (a + bytes_in_word * n2w i)) n`
  \\ qspecl_then [`GENLIST (\i. m (a + bytes_in_word * n2w i)) n`,`a`]
       mp_tac word_list_fun2set_intro
  \\ simp [EL_GENLIST]
QED

Theorem heap_grow_limit_IMP:
  good_dimindex (:'a) /\
  x * (dimindex (:'a) DIV 8) <= heap_grow_limit (dimindex (:'a)) c ==>
  2 * x <= dimword (:'a) DIV 2 ** shift_length c /\
  (2 * x + 3) * (dimindex (:'a) DIV 8) + 1 < dimword (:'a) /\
  2 * x * (dimindex (:'a) DIV 8) < dimword (:'a)
Proof
  strip_tac
  \\ qabbrev_tac `MM = max_heap_limit (dimindex (:'a)) c`
  \\ `MM <= dimword (:'a) DIV 2 ** shift_length c /\
      MM * (2 * (dimindex (:'a) DIV 8)) <= dimword (:'a)` by
    (simp [Abbr`MM`,max_heap_limit_def,MIN_DEF]
     \\ fs [good_dimindex_def]
     \\ gvs [dimword_def,EVAL ``shift 32``,EVAL ``shift 64``]
     \\ rw [] \\ decide_tac)
  \\ `2 * x <= MM` by
    (fs [heap_grow_limit_def] \\ fs [good_dimindex_def] \\ gvs []
     \\ fs [X_LE_DIV] \\ decide_tac)
  \\ fs [good_dimindex_def] \\ gvs [dimword_def]
QED

Theorem heap_grow_limit_LT:
  good_dimindex (:'a) ==> heap_grow_limit (dimindex (:'a)) c < dimword (:'a)
Proof
  strip_tac
  \\ qabbrev_tac `MM = max_heap_limit (dimindex (:'a)) c`
  \\ `MM * (2 * (dimindex (:'a) DIV 8)) <= dimword (:'a)` by
    (simp [Abbr`MM`,max_heap_limit_def,MIN_DEF]
     \\ fs [good_dimindex_def]
     \\ gvs [dimword_def,EVAL ``shift 32``,EVAL ``shift 64``]
     \\ rw [] \\ decide_tac)
  \\ simp [heap_grow_limit_def] \\ fs [good_dimindex_def]
  \\ gvs [dimword_def] \\ fs [DIV_LT_X] \\ decide_tac
QED

Theorem unused_space_inv_full:
  unused_space_inv a sp heap /\ heap_length heap = a + sp ==>
  ?H. heap = H ++ heap_expand sp /\ heap_length H = a /\ EVERY isDataElement H
Proof
  rw [unused_space_inv_def,data_up_to_def]
  \\ imp_res_tac heap_split_heap_length \\ gvs [heap_length_APPEND]
  \\ qexists_tac `h1` \\ simp []
  \\ Cases_on `sp = 0` \\ gvs [heap_expand_def]
  \\ gvs [heap_lookup_APPEND]
  \\ Cases_on `h2` \\ gvs [heap_lookup_def,heap_length_def,el_length_def]
  \\ Cases_on `t` \\ fs [] \\ Cases_on `h` \\ fs [el_length_def]
QED

Theorem heap_star_word_lists:
  (word_heap curr (H ++ heap_expand sp) c *
   word_heap other (heap_expand (sp + heap_length H)) c)
    (fun2set ((m:'a word -> 'a word_loc),dm)) /\
  good_dimindex (:'a) /\
  (sp + heap_length H) * (dimindex (:'a) DIV 8) < dimword (:'a) ==>
  ?xs. LENGTH xs = heap_length H /\
       dm = malloc_span (curr:'a word) ((sp + heap_length H) * (dimindex (:'a) DIV 8)) UNION
            malloc_span other ((sp + heap_length H) * (dimindex (:'a) DIV 8)) /\
       DISJOINT (malloc_span curr ((sp + heap_length H) * (dimindex (:'a) DIV 8)))
                (malloc_span other ((sp + heap_length H) * (dimindex (:'a) DIV 8))) /\
       (!i. i < heap_length H ==> m (curr + bytes_in_word * n2w i) = EL i xs) /\
       (!(curr1:'a word) frame1 m1 dm1. (word_list curr1 xs * frame1) (fun2set (m1,dm1)) ==>
           (word_heap curr1 H c * frame1) (fun2set (m1,dm1)))
Proof
  rw [word_heap_APPEND]
  \\ fs [word_heap_heap_expand,GSYM STAR_ASSOC]
  \\ drule word_heap_eq_word_list_gen \\ strip_tac
  \\ qexists_tac `xs` \\ simp []
  \\ qpat_x_assum `(word_list curr xs * _) _` mp_tac
  \\ qpat_x_assum `(word_heap curr H c * _) _` kall_tac
  \\ simp [word_list_exists_def,SEP_CLAUSES,SEP_EXISTS_THM]
  \\ strip_tac
  \\ fs [STAR_ASSOC]
  \\ full_simp_tac (std_ss++sep_cond_ss) [cond_STAR] \\ rveq
  \\ `(word_list curr (xs ++ xs') * word_list other xs'') (fun2set (m,dm))` by
    fs [word_list_APPEND,STAR_ASSOC]
  \\ drule fun2set_STAR_split \\ strip_tac
  \\ `d1 = malloc_span curr (LENGTH (xs ++ xs') * (dimindex (:'a) DIV 8)) /\
      d2 = malloc_span other (LENGTH xs'' * (dimindex (:'a) DIV 8))` by
    metis_tac [word_list_fun2set_dom]
  \\ gvs []
  \\ rpt strip_tac
  \\ qspecl_then [`xs ++ xs'`,`curr`] mp_tac word_list_fun2set_read
  \\ disch_then drule \\ disch_then (qspec_then `i` mp_tac)
  \\ simp [EL_APPEND1]
QED

Theorem new_heap_star:
  (!(curr1:'a word) frame1 m1 dm1. (word_list curr1 xs * frame1) (fun2set (m1,dm1)) ==>
       (word_heap curr1 H c * frame1) (fun2set (m1,dm1))) /\
  LENGTH xs = heap_length H /\ good_dimindex (:'a) /\
  (heap_length H + k) * (dimindex (:'a) DIV 8) < dimword (:'a) /\
  n2 * (dimindex (:'a) DIV 8) < dimword (:'a) /\
  (!i. i < heap_length H ==>
       (m:'a word -> 'a word_loc) ((a1:'a word) + bytes_in_word * n2w i) = EL i xs) /\
  DISJOINT (malloc_span a1 ((heap_length H + k) * (dimindex (:'a) DIV 8)))
           (malloc_span (a2:'a word) (n2 * (dimindex (:'a) DIV 8))) ==>
  (word_heap a1 (H ++ heap_expand k) c * word_heap a2 (heap_expand n2) c)
    (fun2set (m,
       malloc_span a1 ((heap_length H + k) * (dimindex (:'a) DIV 8)) UNION
       malloc_span a2 (n2 * (dimindex (:'a) DIV 8))))
Proof
  strip_tac
  \\ irule fun2set_disjoint_union \\ simp []
  \\ simp [word_heap_heap_expand,word_list_exists_malloc_span]
  \\ qabbrev_tac `ys = GENLIST (\i. m (a1 + bytes_in_word * n2w (heap_length H + i))) k`
  \\ sg `word_list a1 (xs ++ ys)
        (fun2set (m,malloc_span a1 ((heap_length H + k) * (dimindex (:'a) DIV 8))))`
  >- (
    qspecl_then [`xs ++ ys`,`a1`] mp_tac word_list_fun2set_intro
    \\ simp [Abbr`ys`]
    \\ disch_then irule \\ rw []
    \\ Cases_on `i < heap_length H` \\ fs [EL_APPEND1,EL_APPEND2])
  \\ `k + heap_length H = heap_length H + k` by simp []
  \\ pop_assum SUBST1_TAC
  \\ fs [word_list_APPEND]
  \\ first_x_assum drule
  \\ simp [word_heap_APPEND,word_heap_heap_expand]
  \\ simp [word_list_exists_def,SEP_CLAUSES,SEP_EXISTS_THM]
  \\ strip_tac \\ qexists_tac `ys`
  \\ full_simp_tac (std_ss++sep_cond_ss) [cond_STAR]
  \\ simp [Abbr`ys`]
QED

Theorem bytes_in_word_mul_2:
  2w * (bytes_in_word * n2w l) = bytes_in_word * n2w (2 * l) :'a word
Proof
  simp [bytes_in_word_def,word_mul_n2w]
QED

(* the new length of the heap halves, in words *)
Theorem n2w_lsr_DIV[local]:
  x < dimword (:'a) ==> (n2w x : 'a word) >>> k = n2w (x DIV 2 ** k)
Proof
  strip_tac
  \\ `x DIV 2 ** k <= x` by simp [DIV_LESS_EQ]
  \\ `x DIV 2 ** k < dimword (:'a)` by decide_tac
  \\ simp_tac std_ss [GSYM w2n_11,w2n_lsr,w2n_n2w]
  \\ simp []
QED

Theorem le_div8_imp[local]:
  0 < d /\ d * a <= d * L DIV 8 ==> a <= L DIV 2
Proof
  rw [X_LE_DIV]
  \\ `(8 * a) * d <= L * d` by metis_tac [MULT_ASSOC]
  \\ fs [LE_MULT_RCANCEL]
QED

(* growing the heap to fit the pending allocation, with a quarter of the
   resulting used space as headroom, rounded up to a whole word, stays
   within the limit when the headroom does *)
Theorem heap_round_up_thm[local]:
  good_dimindex (:'a) /\ 2 ** word_shift (dimindex (:'a)) = d /\ a <= MX /\
  (!x. x <= 2 * MX ==> d * x < dimword (:'a)) /\
  ~(n2w (d * MX) - n2w (d * a) <+ (asz:'a word)) /\
  ~(n2w (d * MX) <+ asz + n2w (d * a) + (asz + n2w (d * a)) >>> 2) ==>
  ?N. ((asz + n2w (d * a) + (asz + n2w (d * a)) >>> 2 + n2w d - 1w) >>>
         word_shift (dimindex (:'a))) << word_shift (dimindex (:'a)) =
      n2w (d * N) /\ a <= N /\ N <= MX
Proof
  strip_tac
  \\ `0 < d /\ d < dimword (:'a)` by
    (qpat_x_assum `2 ** _ = _` (SUBST_ALL_TAC o SYM)
     \\ fs [good_dimindex_def] \\ fs [dimword_def,backend_commonTheory.word_shift_def])
  \\ Cases_on `asz` \\ rename1 `n2w A`
  \\ `d * a <= d * MX` by simp []
  \\ `d * MX < dimword (:'a) /\ d * (2 * MX) < dimword (:'a)` by simp []
  \\ `n2w (d * MX) - n2w (d * a) = n2w (d * MX - d * a) :'a word` by
    (irule (GSYM n2w_sub) \\ simp [])
  \\ `A <= d * MX - d * a` by
    (qpat_x_assum `~(_ - _ <+ _)` mp_tac \\ simp [word_lo_n2w])
  \\ qabbrev_tac `t = A + d * a`
  \\ `d * a <= t /\ t <= d * MX /\ t DIV 4 <= t` by simp [Abbr `t`,DIV_LESS_EQ]
  \\ `t + t DIV 4 < dimword (:'a)` by
    (`d * (2 * MX) = d * MX + d * MX` by simp []
     \\ decide_tac)
  \\ `n2w A + n2w (d * a) + (n2w A + n2w (d * a)) >>> 2 =
      n2w (t + t DIV 4) :'a word` by
    simp [word_add_n2w,n2w_lsr_DIV,Abbr `t`]
  \\ `t + t DIV 4 <= d * MX` by
    (qpat_x_assum `~(_ <+ _ + _ + _)` mp_tac
     \\ asm_rewrite_tac [] \\ simp [word_lo_n2w])
  \\ qabbrev_tac `tot = t + t DIV 4 + d - 1`
  \\ `tot < dimword (:'a)` by
    (`MX <> 0 ==> d * MX + d < dimword (:'a)` by
       (strip_tac \\ qpat_x_assum `!x. _` (qspec_then `MX + 1` mp_tac)
        \\ simp [LEFT_ADD_DISTRIB])
     \\ `MX = 0 ==> d * MX = 0` by simp []
     \\ simp_tac std_ss [Abbr `tot`] \\ decide_tac)
  \\ `n2w (t + t DIV 4) + n2w d - 1w = n2w tot :'a word` by
    (`n2w d - 1w = n2w (d - 1) :'a word` by (irule (GSYM n2w_sub) \\ simp [])
     \\ asm_rewrite_tac [WORD_ADD_SUB_ASSOC,word_add_n2w]
     \\ simp [Abbr `tot`])
  \\ asm_rewrite_tac []
  \\ simp [n2w_lsr_DIV,WORD_MUL_LSL,word_mul_n2w]
  \\ qexists_tac `tot DIV d`
  \\ simp [X_LE_DIV,DIV_LE_X,ZERO_LESS_MULT,Abbr `tot`]
QED

Theorem heap_new_len_thm:
  good_dimindex (:'a) /\ a <= L /\ L <= MX /\ MN <= MX /\
  2 * (MX * (dimindex (:'a) DIV 8)) < dimword (:'a) ==>
  ?N. heap_new_len (bytes_in_word * n2w L : 'a word) (bytes_in_word * n2w a)
        asz (bytes_in_word * n2w MN) (bytes_in_word * n2w MX) =
      bytes_in_word * n2w N /\ a <= N /\ N <= MX
Proof
  strip_tac
  \\ qabbrev_tac `d = dimindex (:'a) DIV 8`
  \\ `0 < d /\ 2 ** word_shift (dimindex (:'a)) = d` by
    fs [good_dimindex_def,Abbr`d`,backend_commonTheory.word_shift_def]
  \\ `bytes_in_word = n2w d : 'a word` by simp [bytes_in_word_def,Abbr`d`]
  \\ `!x. x <= 2 * MX ==> d * x < dimword (:'a)` by
    (rpt strip_tac \\ irule LESS_EQ_LESS_TRANS
     \\ qexists_tac `d * (2 * MX)` \\ conj_tac >- simp []
     \\ qpat_x_assum `2 * (MX * d) < _` mp_tac \\ simp [])
  \\ `d * L < dimword (:'a) /\ d * a < dimword (:'a) /\ d * MN < dimword (:'a) /\
      d * MX < dimword (:'a) /\ d * (2 * L) < dimword (:'a)` by simp []
  \\ asm_rewrite_tac [] \\ simp_tac std_ss [word_mul_n2w]
  \\ simp_tac std_ss [heap_new_len_def,heap_grow_needed_def,LET_THM]
  \\ `n2w (d * L) - n2w (d * a) = n2w (d * L - d * a) :'a word` by
    (irule (GSYM n2w_sub) \\ simp [])
  \\ `n2w (d * a) >>> 2 = n2w (d * a DIV 4) :'a word` by
    (simp [n2w_lsr_DIV])
  \\ `n2w (d * L) >>> 3 = n2w (d * L DIV 8) :'a word` by
    (simp [n2w_lsr_DIV])
  \\ `(n2w (d * L) >>> (word_shift (dimindex (:'a)) + 1)) <<
         word_shift (dimindex (:'a)) = n2w (d * (L DIV 2)) :'a word` by
    (simp [n2w_lsr_DIV,WORD_MUL_LSL,word_mul_n2w,EXP_ADD]
     \\ `L * d DIV (2 * d) = L DIV 2` by
       (`2 * d = d * 2` by simp [] \\ pop_assum SUBST1_TAC
        \\ simp [GSYM DIV_DIV_DIV_MULT,MULT_DIV])
     \\ simp [])
  \\ `n2w (d * L) + n2w (d * L) = n2w (d * (2 * L)) :'a word` by
    simp [word_add_n2w]
  \\ asm_rewrite_tac []
  \\ `d * (L DIV 2) <= d * L /\ d * L DIV 8 <= d * L /\ d * a DIV 4 <= d * a` by
    (simp [DIV_LESS_EQ] \\ simp [DIV_LE_X])
  \\ `d * a <= d * L DIV 8 ==> a <= L DIV 2` by
    (strip_tac \\ irule le_div8_imp \\ qexists_tac `d` \\ simp [])
  \\ `L DIV 2 <= L` by simp [DIV_LESS_EQ]
  \\ `d * L DIV 8 < dimword (:'a) /\ d * a DIV 4 < dimword (:'a) /\
      d * L - d * a < dimword (:'a)` by simp []
  \\ `(!x y. d * x < y * d <=> x < y) /\
      (!x y. x * d < 2 * (y * d) <=> x < 2 * y)` by
    (conj_tac \\ rpt gen_tac
     >- (CONV_TAC (LAND_CONV (LAND_CONV (REWR_CONV MULT_COMM)))
         \\ simp [LT_MULT_RCANCEL])
     \\ CONV_TAC (LAND_CONV (RAND_CONV (REWR_CONV MULT_ASSOC)))
     \\ simp [LT_MULT_RCANCEL])
  \\ `d = 4 \/ d = 8` by fs [good_dimindex_def,Abbr`d`]
  \\ rpt IF_CASES_TAC
  >>~- ([`(asz + _ + _ + _ - _) >>> _`],
        irule heap_round_up_thm \\ asm_rewrite_tac [] \\ decide_tac)
  \\ qpat_x_assum `Abbrev _` kall_tac
  \\ qpat_x_assum `2 ** _ = _` kall_tac
  \\ irule_at (Pos hd) EQ_REFL
  \\ rfs [word_lo_n2w,word_ls_n2w]
  \\ gvs [] \\ decide_tac
QED

Theorem grow_assemble_mem:
  word_ml_inv (H ++ heap_expand sp,be,heap_length H,sp,0,gens) L c refs vars /\
  L = sp + heap_length H /\ c.gc_kind = Simple /\ good_dimindex (:'a) /\
  LENGTH xs = heap_length H /\
  (!(curr1:'a word) frame1 m1 dm1. (word_list curr1 xs * frame1) (fun2set (m1,dm1)) ==>
       (word_heap curr1 H c * frame1) (fun2set (m1,dm1))) /\
  (!i. i < heap_length H ==> m (curr + bytes_in_word * n2w i) = EL i xs) /\
  heap_copy (heap_length H) curr a1
    (malloc_fill (malloc_span a1 (D * N)) c1 m)
    (malloc_span curr (D * L) UNION malloc_span a1 (D * N)) = SOME m2 /\
  malloc_ok arena (malloc_span curr (D * L)) a1 (D * N) /\
  malloc_ok arena (malloc_span a1 (D * N)) a2 (D * N) /\
  D = dimindex (:'a) DIV 8 /\ heap_length H <= N /\
  N <= dimword (:'a) DIV 2 ** shift_length c /\
  D * (N + 3) + 1 < dimword (:'a) /\
  FLOOKUP st Globals = SOME (Word w) /\ Globals IN FDOM st /\
  gen_starts_in_store c gens (FLOOKUP st GenStart) /\
  shift (dimindex (:'a)) <= shift_length c /\ c.len_size <> 0 /\
  arch_width_bits c.arch_width = dimindex (:'a) /\
  c.len_size + 9 < dimindex (:'a) /\ shift_length c < dimindex (:'a) ==>
  memory_rel c be refs 0
    (st |+ (HeapLength,Word (bytes_in_word * n2w N)) |++
            [(OtherHeap,Word a2); (CurrHeap,Word a1);
             (NextFree,Word (a1 + bytes_in_word * n2w (heap_length H)));
             (GlobReal,Word (a1 + w >>> shift_length c << shift (dimindex (:'a))));
             (EndOfHeap,Word (a1 + bytes_in_word * n2w N));
             (TriggerGC,Word (a1 + bytes_in_word * n2w N));
             (Temp 0w,Word 0w)])
    (malloc_fill (malloc_span a2 (D * N)) c2 m2)
    (malloc_span a1 (D * N) UNION malloc_span (a2:'a word) (D * N)) vars
Proof
  strip_tac
  \\ qpat_x_assum `D = _` SUBST_ALL_TAC
  \\ qpat_x_assum `L = _` SUBST_ALL_TAC
  \\ simp [memory_rel_def,heap_in_memory_store_def]
  \\ qexistsl_tac [`H ++ heap_expand (N - heap_length H)`,
                   `N`,`heap_length H`,
                   `N - heap_length H`,`0`,`gens`]
  \\ simp [FUPDATE_LIST_THM,FLOOKUP_UPDATE,heap_length_APPEND,
           heap_length_heap_expand]
  \\ conj_tac
  >- (
    ntac 2 (conj_tac >- fs [malloc_ok_def])
    \\ rpt conj_tac
    >- simp [glob_real_inv_def]
    \\ `0 < dimindex (:'a) DIV 8` by fs [good_dimindex_def]
    \\ `!a i k. i < k ==> (a:'a word) + bytes_in_word * n2w i IN
           malloc_span a (k * (dimindex (:'a) DIV 8))` by
      (rw [malloc_span_def] \\ qexists_tac `i` \\ simp [])
    \\ qpat_x_assum `malloc_ok _ (malloc_span curr _) a1 _`
         (strip_assume_tac o REWRITE_RULE [malloc_ok_def])
    \\ qpat_x_assum `malloc_ok _ (malloc_span a1 _) a2 _`
         (strip_assume_tac o REWRITE_RULE [malloc_ok_def])
    \\ `heap_length H * (dimindex (:'a) DIV 8) <= N * (dimindex (:'a) DIV 8)` by
      simp []
    \\ `N * (dimindex (:'a) DIV 8) < dimword (:'a)` by
      (qpat_x_assum `_ * (N + 3) + 1 < _` mp_tac \\ simp [LEFT_ADD_DISTRIB])
    \\ `heap_length H * (dimindex (:'a) DIV 8) < dimword (:'a)` by decide_tac
    \\ drule heap_copy_thm \\ impl_tac
    >- (
      simp [] \\ rpt strip_tac
      \\ `curr + bytes_in_word * n2w i IN
          malloc_span curr (dimindex (:'a) DIV 8 * (sp + heap_length H))` by
        (once_rewrite_tac [MULT_COMM] \\ first_x_assum irule \\ simp [])
      \\ `a1 + bytes_in_word * n2w j IN
          malloc_span a1 (dimindex (:'a) DIV 8 * N)` by
        (once_rewrite_tac [MULT_COMM] \\ first_x_assum irule \\ simp [])
      \\ fs [IN_DISJOINT] \\ metis_tac [])
    \\ strip_tac
    \\ mp_tac (Q.INST [`k` |-> `N - heap_length H`,
                       `n2` |-> `N`,
                       `m` |-> `malloc_fill (malloc_span a2
                          (N * (dimindex (:'a) DIV 8))) c2 m2`]
                      new_heap_star)
    \\ `heap_length H + (N - heap_length H) = N` by simp []
    \\ pop_assum (fn th => REWRITE_TAC [th])
    \\ `N * (dimindex (:'a) DIV 8) = dimindex (:'a) DIV 8 * N` by simp []
    \\ pop_assum (fn th => REWRITE_TAC [th])
    \\ impl_tac
    >- (
      asm_rewrite_tac [] \\ rpt conj_tac
      >- (
        qpat_x_assum `_ * (N + 3) + 1 < _` mp_tac
        \\ simp [LEFT_ADD_DISTRIB])
      >- (
        qpat_x_assum `_ * (N + 3) + 1 < _` mp_tac
        \\ simp [LEFT_ADD_DISTRIB])
      >- (
        rpt strip_tac
        \\ `DISJOINT (malloc_span a2 (N * (dimindex (:'a) DIV 8)))
                     (malloc_span a1 (N * (dimindex (:'a) DIV 8))) /\
            DISJOINT (malloc_span a1 (N * (dimindex (:'a) DIV 8)))
                     (malloc_span curr ((sp + heap_length H) * (dimindex (:'a) DIV 8)))` by
          (`N * (dimindex (:'a) DIV 8) = dimindex (:'a) DIV 8 * N /\
            (sp + heap_length H) * (dimindex (:'a) DIV 8) =
            dimindex (:'a) DIV 8 * (sp + heap_length H)` by simp []
           \\ pop_assum (fn th => REWRITE_TAC [th] \\ assume_tac th)
           \\ pop_assum kall_tac \\ asm_rewrite_tac [])
        \\ `curr + bytes_in_word * n2w i IN
            malloc_span curr ((sp + heap_length H) * (dimindex (:'a) DIV 8))` by
          (first_x_assum irule \\ simp [])
        \\ `a1 + bytes_in_word * n2w i IN
            malloc_span a1 (N * (dimindex (:'a) DIV 8))` by
          (first_x_assum irule \\ simp [])
        \\ `~(a1 + bytes_in_word * n2w i IN
             malloc_span a2 (N * (dimindex (:'a) DIV 8)))` by
          metis_tac [IN_DISJOINT]
        \\ `~(curr + bytes_in_word * n2w i IN
             malloc_span a1 (N * (dimindex (:'a) DIV 8)))` by
          metis_tac [IN_DISJOINT]
        \\ qpat_x_assum `!i. i < heap_length H ==> m2 _ = _` (qspec_then `i` mp_tac)
        \\ qpat_x_assum `!i. i < heap_length H ==> m _ = _` (qspec_then `i` mp_tac)
        \\ simp [malloc_fill_def])
      \\ metis_tac [DISJOINT_SYM])
    \\ simp [])
  \\ fs [word_ml_inv_def] \\ qexists_tac `hs` \\ simp []
  \\ drule (Q.INST [`sp2` |-> `N - heap_length H`] abs_ml_inv_heap_grow)
  \\ disch_then (qspec_then `N` mp_tac) \\ simp []
QED


Theorem memory_rel_grow_heap:
  memory_rel c be refs sp st m dm vars /\ c.gc_kind = Simple /\
  good_dimindex (:'a) /\ heap_halves_ok lim st dm arena mst /\
  lim <= heap_grow_limit (dimindex (:'a)) c /\
  FLOOKUP st AllocSize = SOME (Word asz) ==>
  ?r m1 dm1 st1 mst1 orc1.
    grow_heap arena (m,dm,st,mst,orc) = SOME (r,m1,dm1,st1,mst1,orc1) /\
    (r = SOME F ==> m1 = m /\ dm1 = dm /\ st1 = st /\ mst1 = mst /\ orc1 = orc) /\
    (r = SOME T ==>
     memory_rel c be refs 0 st1 m1 (dm1:'a word set) vars /\
     heap_halves_ok lim st1 dm1 arena mst1)
Proof
  simp [heap_halves_ok_def,heap_lims_ok_def] \\ strip_tac
  \\ qpat_x_assum `memory_rel _ _ _ _ _ _ _ _` (strip_assume_tac o
       SIMP_RULE (srw_ss()) [memory_rel_def,heap_in_memory_store_def])
  \\ fs []
  \\ `sp1 = 0` by
    (qpat_x_assum `word_ml_inv _ _ _ _ _` mp_tac
     \\ qpat_x_assum `c.gc_kind = Simple` mp_tac \\ rpt (pop_assum kall_tac)
     \\ rw [word_ml_inv_def,abs_ml_inv_def,gc_kind_inv_def] \\ fs [])
  \\ gvs []
  \\ `heap_length heap = limit /\ unused_space_inv a sp' heap` by
    fs [word_ml_inv_def,abs_ml_inv_def,heap_ok_def]
  \\ `a + sp' <= limit` by fs [unused_space_inv_def]
  \\ `0 < dimindex (:'a) DIV 8` by fs [good_dimindex_def]
  \\ `(a + sp') * (dimindex (:'a) DIV 8) <= limit * (dimindex (:'a) DIV 8)` by
    (irule LESS_MONO_MULT \\ simp [])
  \\ `limit * (dimindex (:'a) DIV 8) < dimword (:'a)` by fs [RIGHT_ADD_DISTRIB]
  \\ `limit = a + sp'` by
    (qpat_x_assum `bytes_in_word * n2w _ = bytes_in_word * n2w limit` mp_tac
     \\ simp [bytes_in_word_def,word_mul_n2w]
     \\ `dimindex (:'a) DIV 8 * limit < dimword (:'a) /\
         dimindex (:'a) DIV 8 * (a + sp') < dimword (:'a)` by fs []
     \\ simp [LESS_MOD])
  \\ gvs []
  \\ drule_all unused_space_inv_full \\ strip_tac \\ gvs []
  \\ `(sp' + heap_length H) * (dimindex (:'a) DIV 8) < dimword (:'a)` by
    fs [RIGHT_ADD_DISTRIB]
  \\ drule_all heap_star_word_lists \\ strip_tac
  \\ `w2n (bytes_in_word * n2w (sp' + heap_length H) :'a word) =
      (sp' + heap_length H) * (dimindex (:'a) DIV 8)` by
    (simp [bytes_in_word_def,word_mul_n2w] \\ fs [])
  \\ fs []
  \\ qabbrev_tac `L = sp' + heap_length H`
  (* the new length *)
  \\ `lim < dimword (:'a)` by
    (drule heap_grow_limit_LT \\ disch_then (qspec_then `c` mp_tac) \\ simp [])
  \\ `mx * (dimindex (:'a) DIV 8) <= heap_grow_limit (dimindex (:'a)) c` by
    decide_tac
  \\ drule_all heap_grow_limit_IMP \\ strip_tac
  \\ `?N. heap_new_len (bytes_in_word * n2w L : 'a word)
          (bytes_in_word * n2w (heap_length H)) asz
          (bytes_in_word * n2w mn) (bytes_in_word * n2w mx) =
        bytes_in_word * n2w N /\ heap_length H <= N /\ N <= mx` by
    (irule heap_new_len_thm \\ simp [Abbr`L`])
  \\ fs [glob_real_inv_def]
  \\ `(some n. (other,n) IN mst) = SOME (L * (dimindex (:'a) DIV 8))` by
    (irule malloc_inv_some_eq \\ metis_tac [])
  \\ simp [grow_heap_def]
  \\ `N * (dimindex (:'a) DIV 8) < dimword (:'a)` by
    (irule LESS_EQ_LESS_TRANS \\ qexists_tac `mx * (dimindex (:'a) DIV 8)`
     \\ simp [])
  \\ `w2n (bytes_in_word * n2w N : 'a word) = N * (dimindex (:'a) DIV 8)` by
    (simp [bytes_in_word_def,word_mul_n2w] \\ fs [])
  \\ IF_CASES_TAC >- simp []
  \\ `N <> L` by (strip_tac \\ fs [])
  \\ Cases_on `orc 0` \\ simp []
  \\ IF_CASES_TAC \\ simp []
  \\ rename1 `orc 0 = (a1,c1)`
  \\ `(malloc_span curr (L * (dimindex (:'a) DIV 8)) UNION
       malloc_span other (L * (dimindex (:'a) DIV 8))) DIFF
      malloc_span other (L * (dimindex (:'a) DIV 8)) =
      malloc_span curr (L * (dimindex (:'a) DIV 8))` by
    (fs [EXTENSION,IN_DISJOINT] \\ metis_tac [])
  \\ `heap_length H * (dimindex (:'a) DIV 8) < dimword (:'a)` by
    (irule LESS_EQ_LESS_TRANS \\ qexists_tac `L * (dimindex (:'a) DIV 8)`
     \\ simp [Abbr`L`])
  \\ sg `w2n ((bytes_in_word * n2w (heap_length H) :'a word) >>> shift (dimindex (:'a))) =
      heap_length H`
  >- (
    qpat_x_assum `heap_length H * _ < dimword _` mp_tac
    \\ qpat_x_assum `good_dimindex _` mp_tac
    \\ rpt (pop_assum kall_tac)
    \\ simp [bytes_in_word_def,word_mul_n2w,w2n_lsr]
    \\ rw [good_dimindex_def] \\ fs [backend_commonTheory.word_shift_def,MULT_DIV])
  \\ fs []
  \\ qabbrev_tac `D = dimindex (:'a) DIV 8`
  \\ fs []
  \\ `0 < L` by (CCONTR_TAC \\ fs [] \\ res_tac \\ fs [])
  \\ `curr IN malloc_span curr (D * L) /\ other IN malloc_span other (D * L)` by
    (rw [malloc_span_def] \\ qexists_tac `0` \\ simp [])
  \\ `curr <> other` by metis_tac [IN_DISJOINT]
  \\ `malloc_inv arena (malloc_span curr (D * L)) (mst DELETE (other,D * L))` by
    (drule_all malloc_inv_free \\ simp [])
  \\ `malloc_inv arena (malloc_span curr (D * L) UNION malloc_span a1 (D * N))
        ((a1,D * N) INSERT (mst DELETE (other,D * L)))` by
    (drule_all malloc_inv_malloc \\ simp [])
  \\ `(some n. (curr,n) IN (a1,D * N) INSERT (mst DELETE (other,D * L))) =
      SOME (D * L)` by
    (irule malloc_inv_some_eq \\ simp []
     \\ conj_tac >- (rw [] \\ fs [malloc_ok_def] \\ res_tac)
     \\ metis_tac [])
  \\ `(some n. curr = a1 /\ n = D * N \/ (curr,n) IN mst /\
        (curr = other ==> n <> D * L)) = SOME (D * L)` by
    (qpat_x_assum `(some n. (curr,n) IN _) = _` mp_tac
     \\ qpat_x_assum `curr <> other` mp_tac \\ simp [])
  \\ pop_assum (simp o single)
  \\ `?m2. heap_copy (heap_length H) curr a1
             (malloc_fill (malloc_span a1 (D * N)) c1 m)
             (malloc_span curr (D * L) UNION malloc_span a1 (D * N)) =
           SOME m2` by
    (irule heap_copy_IS_SOME \\ rpt strip_tac \\ simp [malloc_span_def]
     \\ `i < L /\ i < N` by simp [Abbr `L`]
     >- (disj1_tac \\ qexists_tac `i` \\ simp [])
     \\ disj2_tac \\ qexists_tac `i`
     \\ `D * i < D * N` by simp [] \\ simp [])
  \\ simp []
  \\ Cases_on `shift_seq 1 orc 0` \\ simp []
  \\ qmatch_asmsub_rename_tac `shift_seq 1 orc 0 = (a2,c2)`
  \\ IF_CASES_TAC \\ simp_tac std_ss [optionTheory.SOME_11,pairTheory.PAIR_EQ]
  \\ qpat_x_assum `~ ~ malloc_ok _ _ a2 _` (assume_tac o REWRITE_RULE [])
  \\ `malloc_span curr (D * L) UNION malloc_span a1 (D * N) DIFF
      malloc_span curr (D * L) = malloc_span a1 (D * N)` by
    (qpat_x_assum `malloc_ok _ (malloc_span curr _) a1 _` mp_tac
     \\ rpt (pop_assum kall_tac)
     \\ rw [malloc_ok_def,EXTENSION,IN_DISJOINT] \\ metis_tac [])
  \\ pop_assum (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th]) \\ REWRITE_TAC [th])
  \\ conj_tac
  >- (
    `D * (N + 3) + 1 < dimword (:'a)` by
      (irule LESS_EQ_LESS_TRANS \\ qexists_tac `D * (2 * mx + 3) + 1`
       \\ simp [])
    \\ `N <= dimword (:'a) DIV 2 ** shift_length c` by decide_tac
    \\ irule grow_assemble_mem
    \\ fs [markerTheory.Abbrev_def]
    \\ qexistsl_tac [`arena`,`c1`,`curr`,`gens`,`m`,`sp'`,`xs`] \\ fs []
    \\ rfs [] \\ metis_tac [MULT_COMM])
  \\ qexistsl_tac [`a1`,`a2`,`bytes_in_word * n2w N`]
  \\ REWRITE_TAC [FUPDATE_LIST_THM,FLOOKUP_UPDATE]
  \\ simp []
  \\ `0 < D * L` by (irule LESS_MULT2 \\ fs [Abbr`D`,good_dimindex_def])
  \\ `D * N <> D * L` by (fs [Abbr`D`,good_dimindex_def])
  \\ `malloc_span curr (D * L) UNION malloc_span a1 (D * N) DIFF
      malloc_span curr (D * L) = malloc_span a1 (D * N)` by
    (qpat_x_assum `malloc_ok _ (malloc_span curr _) a1 _` mp_tac
     \\ rpt (pop_assum kall_tac)
     \\ rw [malloc_ok_def,EXTENSION,IN_DISJOINT] \\ metis_tac [])
  \\ `(curr,D * L) IN (a1,D * N) INSERT mst DELETE (other,D * L)` by
    (qpat_x_assum `(curr,D * L) IN mst` mp_tac
     \\ qpat_x_assum `curr <> other` mp_tac \\ rpt (pop_assum kall_tac)
     \\ simp_tac (srw_ss()) [])
  \\ qpat_x_assum `malloc_inv arena (malloc_span curr (D * L) UNION _) _` assume_tac
  \\ drule_all malloc_inv_free \\ strip_tac
  \\ qpat_x_assum `malloc_inv _ (_ DIFF _) _` mp_tac
  \\ qpat_x_assum `_ DIFF _ = malloc_span a1 _` (fn th => REWRITE_TAC [th])
  \\ strip_tac
  \\ drule_all malloc_inv_malloc \\ strip_tac
  \\ simp []
  \\ conj_tac
  >- (rw [] \\ gvs [malloc_ok_def] \\ res_tac)
  \\ qexistsl_tac [`mn`,`mx`] \\ simp []
QED

