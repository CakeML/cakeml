(*
  Condition on the initial stackLang state that word_to_stackProof assumes
  and stack_to_labProof establishes. It is kept apart from both proofs
  so that neither proof needs to wait for the other.
*)
Theory word_to_stack_initProps
Ancestors
  backend_common wordConvs wordProps wordSem stackSem word_to_stack
Libs
  preamble

Definition init_state_ok_def:
  init_state_ok (ac:asm_config) k (t:('a,'c,'ffi) stackSem$state) coracle <=>
    4n < k /\ good_dimindex (:'a) /\ isa_bits ac = dimindex (:'a) /\
    8 <= dimindex (:'a) /\
    t.use_stack /\ t.use_store /\ t.use_alloc /\ gc_fun_ok t.gc_fun /\
    t.stack_space <= LENGTH t.stack /\
    FLOOKUP t.regs 0 = SOME (Loc 1 0) /\
    LENGTH t.bitmaps + 1 < dimword (:'a) /\
    [4w] ≼ t.bitmaps /\
    LENGTH t.stack < dimword (:'a) /\
    DROP t.stack_space t.stack = [Word 0w] /\
    Handler IN FDOM t.store /\
    LENGTH t.bitmaps + LENGTH t.data_buffer.buffer +
       t.data_buffer.space_left + 1 < dimword (:'a) /\
    t.compile_oracle = (λn.
      let ((bm0,cfg),progs) = coracle n in
      let (progs,fs,bm) = word_to_stack$compile_word_to_stack ac F k progs (Nil, bm0) in
        (cfg,progs,MAP n2w (append (FST bm)))) ∧
    (∀n. let ((bm0,cfg),progs) = coracle n in
        EVERY (post_alloc_conventions (dimindex (:α)) k o FST o SND o SND) progs ∧
        EVERY (flat_exp_conventions o FST o SND o SND) progs ∧
        EVERY ((<>) raise_stub_location o FST) progs ∧
        EVERY ((<>) store_consts_stub_location o FST) progs ∧
        (n = 0 ⇒ bm0 = LENGTH t.bitmaps))
End
