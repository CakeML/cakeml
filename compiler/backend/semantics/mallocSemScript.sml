(*
  Definitions shared by the semantics of Malloc and Free in stackLang,
  labLang and the target machine semantics.

  Malloc draws an address from an oracle and succeeds only if the
  allocated span of words is word-aligned, does not wrap around, lies
  inside a fixed arena and does not overlap the current memory domain.
*)
Theory mallocSem
Ancestors
  alignment byte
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

(* All byte addresses that are currently allocated. *)
Definition malloc_bytes_def:
  malloc_bytes (mst:('a word # num) set) =
    { b | byte_align b ∈ malloc_domain mst }
End
