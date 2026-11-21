(*
  Definitions shared by the semantics of Malloc and Free in stackLang,
  labLang and the target machine semantics.

  Malloc draws an address from an oracle and succeeds only if the
  allocated span of words is word-aligned, does not wrap around, lies
  inside a fixed arena and does not overlap the current memory domain.
*)
Theory mallocSem
Ancestors
  alignment byte misc
Libs
  preamble

(* The word addresses of an allocation of n bytes starting at a. The
   last word is included even when n is not a multiple of the word size. *)
Definition malloc_span_def:
  malloc_span (a:'a word) (n:num) =
    { a + bytes_in_word * n2w j | j * (dimindex (:'a) DIV 8) < n }
End

(* Can n bytes be allocated at a, given the arena and current domain? *)
Definition malloc_ok_def:
  malloc_ok (arena:'a word set) (dom:'a word set) (a:'a word) (n:num) ⇔
    0 < n ∧ a ≠ 0w ∧ byte_aligned a ∧ w2n a + n ≤ dimword (:'a) ∧
    malloc_span a n ⊆ arena ∧ DISJOINT (malloc_span a n) dom
End

(* All word addresses that are currently allocated. *)
Definition malloc_domain_def:
  malloc_domain (mst:('a word # num) set) =
    BIGUNION (IMAGE (λ(a,n). malloc_span a n) mst)
End

Theorem IN_malloc_domain:
  x ∈ malloc_domain mst ⇔ ∃a n. (a,n) ∈ mst ∧ x ∈ malloc_span a n
Proof
  rw[malloc_domain_def,PULL_EXISTS,EXISTS_PROD] \\ metis_tac[]
QED

(* All byte addresses that are currently allocated. *)
Definition malloc_bytes_def:
  malloc_bytes (mst:('a word # num) set) =
    { b | byte_align b ∈ malloc_domain mst }
End

(* Invariant: the allocated part of the domain is exactly the spans
   recorded in the malloc state, and these spans are pairwise disjoint. *)
Definition malloc_inv_def:
  malloc_inv (arena:'a word set) (dom:'a word set) mst ⇔
    dom ∩ arena = malloc_domain mst ∧
    ∀a1 n1 a2 n2.
      (a1,n1) ∈ mst ∧ (a2,n2) ∈ mst ∧ (a1,n1) ≠ (a2,n2) ⇒
      DISJOINT (malloc_span a1 n1) (malloc_span a2 n2)
End

Theorem malloc_inv_malloc:
  malloc_inv arena dom mst ∧ malloc_ok arena dom a n ⇒
  malloc_inv arena (dom ∪ malloc_span a n) ((a,n) INSERT mst) ∧
  (dom ∪ malloc_span a n) DIFF arena = dom DIFF arena
Proof
  rw[malloc_inv_def,malloc_ok_def,EXTENSION,SUBSET_DEF,IN_DISJOINT,
     IN_malloc_domain]
  \\ metis_tac[]
QED

Theorem malloc_inv_free:
  malloc_inv arena dom mst ∧ (a,n) ∈ mst ⇒
  malloc_inv arena (dom DIFF malloc_span a n) (mst DELETE (a,n)) ∧
  (dom DIFF malloc_span a n) DIFF arena = dom DIFF arena
Proof
  rw[malloc_inv_def,EXTENSION,IN_DISJOINT,IN_malloc_domain]
  \\ metis_tac[]
QED

(* Free looks up the size of an allocation with some. *)
Theorem some_malloc_state:
  (some n. (a,n) ∈ mst) = SOME n ⇒ (a,n) ∈ mst
Proof
  DEEP_INTRO_TAC some_intro \\ simp[]
QED

(* One successful Malloc or Free, as a change to the domain and malloc state. *)
Inductive malloc_free_step:
[~malloc:]
  malloc_ok arena dom a n ⇒
  malloc_free_step arena (dom,mst) (dom ∪ malloc_span a n, (a,n) INSERT mst)
[~free:]
  (a,n) ∈ mst ⇒
  malloc_free_step arena (dom,mst) (dom DIFF malloc_span a n, mst DELETE (a,n))
End

Theorem RTC_malloc_free_step_inv:
  ∀x y. RTC (malloc_free_step arena) x y ⇒
        malloc_inv arena (FST x) (SND x) ⇒
        malloc_inv arena (FST y) (SND y) ∧ FST y DIFF arena = FST x DIFF arena
Proof
  ho_match_mp_tac RTC_INDUCT \\ simp[]
  \\ rpt gen_tac \\ simp[malloc_free_step_cases] \\ rpt strip_tac
  \\ gvs[] \\ imp_res_tac malloc_inv_malloc \\ imp_res_tac malloc_inv_free \\ gvs[]
QED

Theorem malloc_span_byte_aligned:
  good_dimindex (:'a) ∧ byte_aligned (a:'a word) ∧ x ∈ malloc_span a n ⇒
  byte_aligned x
Proof
  rw[malloc_span_def] \\ irule byte_aligned_add \\ simp[]
  \\ fs[good_dimindex_def] \\ rw[]
  \\ fs[byte_aligned_def,bytes_in_word_def]
  \\ qspecl_then [`2`,`n2w j`] mp_tac aligned_mul_shift_1
  \\ qspecl_then [`3`,`n2w j`] mp_tac aligned_mul_shift_1
  \\ fs[WORD_MUL_LSL]
QED

Theorem malloc_ok_INTER_byte_aligned:
  good_dimindex (:'a) ⇒
  (malloc_ok arena (dom ∩ byte_aligned) (a:'a word) n ⇔ malloc_ok arena dom a n)
Proof
  rw[malloc_ok_def,IN_DISJOINT,EQ_IMP_THM]
  \\ metis_tac[malloc_span_byte_aligned,IN_DEF]
QED

Theorem malloc_span_UNION_INTER_byte_aligned:
  good_dimindex (:'a) ∧ malloc_ok arena dom (a:'a word) n ⇒
  (dom ∪ malloc_span a n) ∩ byte_aligned = dom ∩ byte_aligned ∪ malloc_span a n
Proof
  rw[EXTENSION,malloc_ok_def] \\ metis_tac[malloc_span_byte_aligned,IN_DEF]
QED

(* Two domains with the same allocated part agree on which Mallocs succeed. *)
Theorem malloc_ok_inv_eq:
  malloc_inv arena dom1 mst ∧ malloc_inv arena dom2 mst ⇒
  (malloc_ok arena dom1 a n ⇔ malloc_ok arena dom2 a n)
Proof
  rw[malloc_inv_def,malloc_ok_def,EXTENSION,IN_DISJOINT,SUBSET_DEF]
  \\ metis_tac[]
QED

Theorem malloc_domain_EMPTY[simp]:
  malloc_domain {} = {}
Proof
  rw[malloc_domain_def]
QED

Theorem malloc_inv_domain_SUBSET:
  malloc_inv arena dom mst ⇒ malloc_domain mst ⊆ dom
Proof
  rw[malloc_inv_def,SUBSET_DEF,EXTENSION] \\ metis_tac[]
QED

(* The invariant carries over to a smaller domain that keeps the
   allocated part. *)
Theorem malloc_inv_SUBSET:
  malloc_inv arena dom mst ∧ dom' ⊆ dom ∧ malloc_domain mst ⊆ dom' ⇒
  malloc_inv arena dom' mst
Proof
  rw[malloc_inv_def,SUBSET_DEF,EXTENSION] \\ metis_tac[]
QED

Theorem malloc_inv_EMPTY[simp]:
  malloc_inv arena dom {} ⇔ DISJOINT dom arena
Proof
  rw[malloc_inv_def,DISJOINT_DEF]
QED

(* labLang memory domains are kept either at word granularity (all
   addresses aligned) or at byte granularity (closed under byte_align).
   Malloc and Free extend and shrink the domain at the same granularity. *)
Definition malloc_extent_def:
  malloc_extent (dom:'a word set) (span:'a word set) =
    if (∀x. x ∈ dom ⇒ byte_aligned x) then span
    else { b | byte_align b ∈ span }
End

Theorem malloc_extent_all_aligned:
  (∀x. x ∈ dom ⇒ byte_aligned x) ⇒ malloc_extent dom span = span
Proof
  rw[malloc_extent_def]
QED

Theorem malloc_extent_INTER_byte_aligned:
  malloc_extent dom span ∩ byte_aligned = span ∩ byte_aligned
Proof
  rw[malloc_extent_def,EXTENSION,IN_DEF]
  \\ metis_tac[byte_aligned_def,byte_align_def,aligned_def]
QED

Theorem malloc_extent_UNION_INTER_byte_aligned:
  good_dimindex (:'a) ∧ malloc_ok arena dom (a:'a word) n ⇒
  (dom ∪ malloc_extent dom (malloc_span a n)) ∩ byte_aligned =
  dom ∩ byte_aligned ∪ malloc_extent (dom ∩ byte_aligned) (malloc_span a n)
Proof
  strip_tac
  \\ `malloc_extent (dom ∩ byte_aligned) (malloc_span a n) = malloc_span a n`
       by (irule malloc_extent_all_aligned \\ rw[IN_DEF])
  \\ `malloc_extent dom (malloc_span a n) ∩ byte_aligned =
      malloc_span a n ∩ byte_aligned`
       by simp[malloc_extent_INTER_byte_aligned]
  \\ `∀x. x ∈ malloc_span a n ⇒ byte_aligned x`
       by metis_tac[malloc_span_byte_aligned,malloc_ok_def]
  \\ fs[EXTENSION] \\ metis_tac[IN_DEF]
QED

Theorem malloc_extent_DIFF_INTER_byte_aligned:
  (dom DIFF malloc_extent dom span) ∩ byte_aligned =
  dom ∩ byte_aligned DIFF malloc_extent (dom ∩ byte_aligned) span
Proof
  `malloc_extent (dom ∩ byte_aligned) span = span`
    by (irule malloc_extent_all_aligned \\ rw[IN_DEF])
  \\ `malloc_extent dom span ∩ byte_aligned = span ∩ byte_aligned`
    by simp[malloc_extent_INTER_byte_aligned]
  \\ fs[EXTENSION] \\ metis_tac[IN_DEF]
QED
