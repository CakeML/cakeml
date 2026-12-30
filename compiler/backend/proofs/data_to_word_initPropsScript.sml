(*
  Conditions on the initial store that data_to_wordProof assumes and
  stack_to_labProof establishes. They are kept apart from both proofs
  so that neither proof needs to wait for the other.
*)
Theory data_to_word_initProps
Ancestors
  wordSem wordProps mallocSem data_to_word gc_shared set_sep misc
  word_gcFunctions
Libs
  preamble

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

Definition init_store_ok_def:
  init_store_ok c store m (dm:'a word set) code_buffer data_buffer <=>
    ?limit curr.
      limit <= max_heap_limit (dimindex (:'a)) c /\
      FLOOKUP store Globals = SOME (Word 0w) /\
      FLOOKUP store GlobReal = SOME (Word curr) /\
      FLOOKUP store GenStart = SOME (Word 0w) ∧
      FLOOKUP store CurrHeap = SOME (Word curr) ∧
      FLOOKUP store OtherHeap = FLOOKUP store EndOfHeap ∧
      FLOOKUP store NextFree = SOME (Word curr) ∧
      FLOOKUP store EndOfHeap =
        SOME (Word (curr + bytes_in_word * n2w limit)) ∧
      FLOOKUP store TriggerGC =
        SOME (Word (case c.gc_kind of
                    | Generational _ => curr
                    | _ => curr + bytes_in_word * n2w limit)) ∧
      FLOOKUP store HeapLength =
        SOME (Word (bytes_in_word * n2w limit)) ∧
      FLOOKUP store CodeBuffer = SOME (Word code_buffer.position) ∧
      FLOOKUP store CodeBufferEnd =
        SOME (Word (code_buffer.position + n2w code_buffer.space_left)) ∧
      FLOOKUP store BitmapBuffer = SOME (Word data_buffer.position) ∧
      FLOOKUP store BitmapBufferEnd = SOME
        (Word (data_buffer.position +
               bytes_in_word * n2w data_buffer.space_left)) ∧
      code_buffer.buffer = [] /\
      data_buffer.buffer = [] /\
      (word_list_exists curr (limit + limit)) (fun2set (m,dm)) ∧
      byte_aligned curr
End

(* malloc mode: the two heap halves are separately allocated blocks *)

Definition init_store_malloc_ok_def:
  init_store_malloc_ok c n store m (dm:'a word set) arena mst
      code_buffer data_buffer <=>
    ?curr other.
      n <= max_heap_limit (dimindex (:'a)) c /\
      FLOOKUP store Globals = SOME (Word 0w) /\
      FLOOKUP store GlobReal = SOME (Word curr) /\
      FLOOKUP store GenStart = SOME (Word 0w) ∧
      FLOOKUP store CurrHeap = SOME (Word curr) ∧
      FLOOKUP store OtherHeap = SOME (Word other) ∧
      FLOOKUP store NextFree = SOME (Word curr) ∧
      FLOOKUP store EndOfHeap = SOME (Word (curr + bytes_in_word * n2w n)) ∧
      FLOOKUP store TriggerGC = SOME (Word (curr + bytes_in_word * n2w n)) ∧
      FLOOKUP store HeapLength = SOME (Word (bytes_in_word * n2w n)) ∧
      FLOOKUP store CodeBuffer = SOME (Word code_buffer.position) ∧
      FLOOKUP store CodeBufferEnd =
        SOME (Word (code_buffer.position + n2w code_buffer.space_left)) ∧
      FLOOKUP store BitmapBuffer = SOME (Word data_buffer.position) ∧
      FLOOKUP store BitmapBufferEnd = SOME
        (Word (data_buffer.position +
               bytes_in_word * n2w data_buffer.space_left)) ∧
      code_buffer.buffer = [] /\
      data_buffer.buffer = [] /\
      (word_list_exists curr n * word_list_exists other n) (fun2set (m,dm)) ∧
      byte_aligned curr /\ byte_aligned other /\
      heap_halves_inv (heap_grow_limit (dimindex (:'a)) c) store dm arena mst
End

Theorem gc_fun_ok_word_gc_fun:
   gc_fun_ok (word_gc_fun c1)
Proof
  fs [gc_fun_ok_def] \\ rpt gen_tac \\ strip_tac
  \\ imp_res_tac word_gc_fun_LENGTH \\ fs []
  \\ imp_res_tac word_gc_fun_IMP
  \\ fs [FLOOKUP_DEF]
  \\ fs [word_gc_fun_def]
  \\ TOP_CASE_TAC \\ fs []
  \\ rpt (pairarg_tac \\ fs []) \\ fs [] \\ rveq
  \\ rpt IF_CASES_TAC \\ fs []
  \\ fs [word_gen_gc_can_do_partial_def]
  \\ fs [DOMSUB_FAPPLY_THM] \\ rveq \\ fs []
  \\ fs [word_gc_fun_assum_def,DOMSUB_FAPPLY_THM]
  \\ fs [fmap_EXT,FUPDATE_LIST,EXTENSION]
  \\ fs [FAPPLY_FUPDATE_THM,DOMSUB_FAPPLY_THM] \\ rw [] \\ fs []
  \\ eq_tac \\ rw[] \\ fs []
  \\ metis_tac []
QED
