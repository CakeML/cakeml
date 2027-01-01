(*
  Pancake programs never use the bitmaps, the data buffer or the code buffer:
  the compiled stackLang code satisfies no_bitmaps_code.
*)
Theory pan_no_bitmapsProof
Ancestors
  pan_to_word crep_to_loop loop_to_wordProof loopProps wordConvs
  wordConvsProof word_to_stackProof stack_allocProof stack_rawcallProof
  stack_no_bitmapsProof
  loop_call[qualified] loop_live[qualified] pan_to_crep[qualified]
  word_remove[qualified] word_to_word[qualified]
  stackLang stackSem stackProps word_to_stack wordLang
Libs
  preamble

val _ = temp_delsimps ["NORMEQ_CONV"];

(*** crepLang to wordLang ***)

(* loopLang: no code address or call target is the stub *)
Definition loop_nb_def:
  (loop_nb stub (loopLang$Call _ dest _ _) <=> dest <> SOME (stub:num)) /\
  (loop_nb stub (loopLang$LocValue _ l) <=> l <> stub) /\
  (loop_nb stub _ <=> T)
End

Theorem loop_nb_call_comp:
  !l prog.
    every_prog (loop_nb stub) prog /\ (!n m. lookup n l = SOME m ==> m <> stub) ==>
    every_prog (loop_nb stub) (FST (loop_call$comp l prog)) /\
    (!n m. lookup n (SND (loop_call$comp l prog)) = SOME m ==> m <> stub)
Proof
  ho_match_mp_tac loop_callTheory.comp_ind \\ rpt conj_tac \\ rpt gen_tac
  \\ rpt (disch_then strip_assume_tac)
  \\ fs [every_prog_def,loop_callTheory.comp_def,loop_nb_def]
  \\ rpt (pairarg_tac \\ gvs [])
  \\ gvs [every_prog_def,loop_nb_def,lookup_def]
  \\ every_case_tac
  \\ gvs [every_prog_def,loop_nb_def,lookup_def,lookup_insert,lookup_delete,
          AllCaseEqs()]
  \\ rw [] \\ gvs [AllCaseEqs(),backend_commonTheory.lookup_list_delete]
  \\ metis_tac []
QED

Theorem loop_nb_live_comp:
  !prog. every_prog (loop_nb stub) prog ==>
         every_prog (loop_nb stub) (loop_live$comp prog)
Proof
  rw[loop_liveTheory.comp_def] \\
  `(!p prog q. every_prog (loop_nb stub) prog ==> every_prog (loop_nb stub) (FST $ shrink p prog q)) /\
   (!p q r s prog. every_prog (loop_nb stub) prog ==> OPTION_ALL (every_prog (loop_nb stub) o FST) (fixedpoint p q r s prog))`
    by(pop_assum kall_tac \\
       ho_match_mp_tac loop_liveTheory.shrink_ind \\ rw[] \\
       gvs $ every_prog_def::loop_nb_def::
              butlast(CONJUNCTS loop_liveTheory.shrink_def) \\
       rpt(pairarg_tac \\ gvs[]) \\
       gvs $ every_prog_def::loop_nb_def::
              butlast(CONJUNCTS loop_liveTheory.shrink_def) \\
       rpt TOP_CASE_TAC \\ gvs[every_prog_def,loop_nb_def] \\
       rpt(pairarg_tac \\ gvs[]) \\
       gvs $ every_prog_def::loop_nb_def::
              butlast(CONJUNCTS loop_liveTheory.shrink_def) \\
       simp[Once loop_liveTheory.shrink_def] \\
       rpt(pairarg_tac \\ gvs[]) \\
       rw[]) \\
  `!prog. every_prog (loop_nb stub) prog ==>
          every_prog (loop_nb stub) (FST $ mark_all prog)`
    by(rpt $ pop_assum kall_tac \\
       ho_match_mp_tac loop_liveTheory.mark_all_ind \\
       rw[every_prog_def,loop_nb_def,loop_liveTheory.mark_all_def] \\
       rpt(pairarg_tac \\ gvs[]) \\
       every_case_tac \\
       gvs[every_prog_def,loop_nb_def,loop_liveTheory.mark_all_def] \\
       rpt(pairarg_tac \\ gvs[]) \\
       rw[every_prog_def,loop_nb_def,loop_liveTheory.mark_all_def]) \\
  metis_tac[]
QED

Theorem loop_nb_optimise:
  every_prog (loop_nb stub) prog ==>
  every_prog (loop_nb stub) (loop_live$optimise prog)
Proof
  rw [loop_liveTheory.optimise_def]
  \\ irule loop_nb_live_comp
  \\ irule (cj 1 loop_nb_call_comp) \\ simp [lookup_def]
QED

Theorem loop_nb_nested_seq:
  !ps. every_prog (loop_nb stub) (nested_seq ps) <=>
       EVERY (every_prog (loop_nb stub)) ps
Proof
  Induct \\ gvs [every_prog_def,loopLangTheory.nested_seq_def,loop_nb_def]
QED

Theorem loop_nb_compile_exp:
  (!ctxt n ns e.
     EVERY (every_prog (loop_nb stub)) (FST $ crep_to_loop$compile_exp ctxt n ns e)) /\
  (!ctxt n ns es.
     EVERY (every_prog (loop_nb stub)) (FST $ crep_to_loop$compile_exps ctxt n ns es))
Proof
  ho_match_mp_tac crep_to_loopTheory.compile_exp_ind \\ rpt conj_tac \\ rpt gen_tac
  \\ rpt (disch_then strip_assume_tac)
  \\ once_rewrite_tac [crep_to_loopTheory.compile_exp_def]
  \\ gvs [every_prog_def,loop_nb_def,prog_if_def]
  \\ every_case_tac \\ gvs []
  \\ rpt (pairarg_tac \\ gvs [])
  \\ gvs [every_prog_def,loop_nb_def,prog_if_def]
  \\ gvs [oneline crep_to_loopTheory.compile_crepop_def,AllCaseEqs(),
          every_prog_def,loop_nb_def]
  \\ rw [EVERY_MEM,MEM_MAPi] \\ rw [every_prog_def,loop_nb_def]
QED

Theorem loop_nb_compile:
  !ctxt ns body.
    (!f. find_lab ctxt f <> stub) ==>
    every_prog (loop_nb stub) (crep_to_loop$compile ctxt ns body)
Proof
  ho_match_mp_tac crep_to_loopTheory.compile_ind \\ rpt conj_tac \\ rpt gen_tac
  \\ rpt (disch_then strip_assume_tac)
  \\ fs [crep_to_loopTheory.compile_def,find_lab_def,every_prog_def,loop_nb_def]
  \\ rpt (pairarg_tac \\ gvs [])
  \\ gvs [every_prog_def,loop_nb_def,loop_nb_nested_seq,find_lab_def]
  \\ TRY (imp_res_tac (METIS_PROVE [loop_nb_compile_exp,FST]
         ``crep_to_loop$compile_exp ctxt n ns e = (p,r) ==> EVERY (every_prog (loop_nb stub)) p``))
  \\ TRY (imp_res_tac (METIS_PROVE [loop_nb_compile_exp,FST]
         ``crep_to_loop$compile_exps ctxt n ns e = (p,r) ==> EVERY (every_prog (loop_nb stub)) p``))
  \\ every_case_tac
  \\ gvs [every_prog_def,loop_nb_def,loop_nb_nested_seq,find_lab_def]
  \\ rw [EVERY_MEM,MEM_MAP,MEM_EL,EL_MAP2]
  \\ gvs [every_prog_def,loop_nb_def,EL_MAP2]
QED

Theorem find_lab_make_funcs:
  stub < first_name /\ stub <> 0 ==>
  find_lab (mk_ctxt target vmap (crep_to_loop$make_funcs prog) vmax) f <> stub
Proof
  rw [find_lab_def,mk_ctxt_def] \\ every_case_tac \\ gvs []
  \\ CCONTR_TAC \\ gvs [crep_to_loopTheory.make_funcs_def]
  \\ drule ALOOKUP_MEM
  \\ simp [MEM_EL,EL_MAP2] \\ rpt strip_tac
  \\ gvs [LENGTH_MAP2,EL_MAP2,EL_MAP]
QED

Theorem loop_nb_compile_prog:
  stub < first_name /\ stub <> 0 ==>
  EVERY (\(name,params,body). name <> stub /\ every_prog (loop_nb stub) body)
    (crep_to_loop$compile_prog isa crep_code)
Proof
  rw [crep_to_loopTheory.compile_prog_def,EVERY_EL,EL_MAP2]
  \\ rpt (pairarg_tac \\ gvs [])
  \\ irule loop_nb_optimise \\ simp [comp_func_def]
  \\ irule loop_nb_compile \\ simp [find_lab_make_funcs]
QED

(* wordLang *)
Definition word_nb_P_def:
  word_nb_P stub (p:wordLang$prog) <=>
    case p of
    | Alloc _ _ => F
    | StoreConsts _ _ _ _ _ => F
    | Install _ _ _ _ _ _ => F
    | DataBufferWrite _ _ => F
    | Get _ name => ~bitmap_slot name
    | Set name _ => ~bitmap_slot name
    | LocValue _ l => l <> stub
    | Call _ dest _ h =>
        dest <> SOME stub /\ (case h of SOME (_,_,l1,_) => l1 <> stub | NONE => T)
    | _ => T
End

Theorem word_nb_comp_exp[local,simp]:
  !ctxt e. not_created_exp (word_nb_P stub) (comp_exp ctxt e)
Proof
  ho_match_mp_tac loop_to_wordTheory.comp_exp_ind
  \\ rw [loop_to_wordTheory.comp_exp_def,not_created_exp_def,word_nb_P_def,
         bitmap_slot_def,EVERY_MAP,EVERY_MEM]
QED

Theorem loop_nb_word_comp:
  !ctxt prog l wprog l2.
    loop_to_word$comp ctxt prog l = (wprog,l2) /\
    every_prog (loop_nb stub) prog /\ FST l <> stub ==>
    not_created_subprogs (word_nb_P stub) wprog /\ FST l2 = FST l
Proof
  recInduct loop_to_wordTheory.comp_ind
  \\ rpt conj_tac \\ rpt gen_tac \\ rpt (disch_then strip_assume_tac) \\ rpt gen_tac
  \\ strip_tac
  \\ fs [loop_to_wordTheory.comp_def,every_prog_def,loop_nb_def]
  \\ rpt (pairarg_tac \\ gvs [])
  \\ gvs [not_created_subprogs_def,word_nb_P_def,stack_no_bitmapsProofTheory.bitmap_slot_def]
  \\ every_case_tac \\ rpt (pairarg_tac \\ gvs [])
  \\ gvs [not_created_subprogs_def,word_nb_P_def,stack_no_bitmapsProofTheory.bitmap_slot_def]
  \\ rpt (CASE_TAC \\ gvs [])
QED

Theorem loop_nb_word_compile:
  EVERY (\(name,params,body). name <> stub /\ every_prog (loop_nb stub) body) prog ==>
  EVERY (\(name,n,body). not_created_subprogs (word_nb_P stub) body)
    (loop_to_word$compile prog)
Proof
  rw [loop_to_wordTheory.compile_def,loop_to_wordTheory.compile_prog_def,EVERY_MAP]
  \\ fs [EVERY_MEM,FORALL_PROD] \\ rw [] \\ res_tac
  \\ simp [loop_to_wordTheory.comp_func_def]
  \\ qmatch_goalsub_abbrev_tac `FST cc` \\ Cases_on `cc` \\ fs [markerTheory.Abbrev_def]
  \\ pop_assum (assume_tac o GSYM)
  \\ drule loop_nb_word_comp \\ disch_then drule \\ simp []
QED

Theorem pan_to_word_compile_prog_nb:
  stub < first_name /\ stub <> 0 ==>
  EVERY (\(name,n,body). not_created_subprogs (word_nb_P stub) body)
    (pan_to_word$compile_prog isa pan_code)
Proof
  rw [pan_to_wordTheory.compile_prog_def]
  \\ irule loop_nb_word_compile \\ irule loop_nb_compile_prog \\ simp []
QED

(*** wordLang to stackLang ***)

(* stackLang programs that do not use the bitmaps, and do not contain the
   code address of the stub *)
Definition stack_nb_def:
  stack_nb stub p <=>
    no_bitmaps p /\ (stub,0n) NOTIN get_code_labels p /\
    (stub,1) NOTIN get_code_labels p
End

Theorem stack_nb_simps[simp]:
  (stack_nb stub (stackLang$Seq p1 p2) <=> stack_nb stub p1 /\ stack_nb stub p2) /\
  (stack_nb stub (stackLang$If c r ri p1 p2) <=> stack_nb stub p1 /\ stack_nb stub p2) /\
  (stack_nb stub (stackLang$Loop p1) <=> stack_nb stub p1) /\
  (stack_nb stub (stackLang$Call ret dest h live) <=>
     (case dest of INL n => n <> stub | _ => T) /\
     (case ret of NONE => T | SOME (q,_,_,l2) => stack_nb stub q /\ l2 <> 0) /\
     (case h of NONE => T | SOME (q,_) => stack_nb stub q)) /\
  (stack_nb stub stackLang$Skip <=> T) /\ (stack_nb stub stackLang$Tick <=> T) /\
  (stack_nb stub (stackLang$Inst i) <=> T) /\ (stack_nb stub (stackLang$Halt w) <=> T) /\
  (stack_nb stub (stackLang$Return r live) <=> T) /\ (stack_nb stub (stackLang$Raise r live) <=> T) /\
  (stack_nb stub (stackLang$Break m) <=> T) /\ (stack_nb stub (stackLang$Continue m) <=> T) /\
  (stack_nb stub (stackLang$StackAlloc n) <=> T) /\ (stack_nb stub (stackLang$StackFree n) <=> T) /\
  (stack_nb stub (stackLang$StackStore n m) <=> T) /\ (stack_nb stub (stackLang$StackLoad n m) <=> T) /\
  (stack_nb stub (stackLang$StackStoreAny n m) <=> T) /\
  (stack_nb stub (stackLang$StackLoadAny n m) <=> T) /\
  (stack_nb stub (stackLang$StackGetSize n) <=> T) /\ (stack_nb stub (stackLang$StackSetSize n) <=> T) /\
  (stack_nb stub (stackLang$OpCurrHeap b n m) <=> T) /\
  (stack_nb stub (stackLang$FFI f n1 n2 n3 n4 n5) <=> T) /\
  (stack_nb stub (stackLang$ShMemOp op n a) <=> T) /\
  (stack_nb stub (stackLang$Get r name) <=> ~bitmap_slot name) /\
  (stack_nb stub (stackLang$Set name r) <=> ~bitmap_slot name) /\
  (stack_nb stub (stackLang$LocValue r l1 l2) <=> ~(l1 = stub /\ (l2 = 0 \/ l2 = 1)))
Proof
  rw [stack_nb_def,no_bitmaps_def] \\ every_case_tac \\ gvs [] \\ metis_tac []
QED

(* wordLang programs that compile to such stackLang programs *)
Definition word_nb_def:
  (word_nb stub (wordLang$MustTerminate p) <=> word_nb stub p) /\
  (word_nb stub (wordLang$Seq p1 p2) <=> word_nb stub p1 /\ word_nb stub p2) /\
  (word_nb stub (wordLang$If _ _ _ p1 p2) <=> word_nb stub p1 /\ word_nb stub p2) /\
  (word_nb stub (wordLang$Loop _ p _) <=> word_nb stub p) /\
  (word_nb stub (wordLang$Call ret dest _ h) <=>
     dest <> SOME stub /\
     (case ret of NONE => T
      | SOME (_,_,p,l1,l2) =>
          word_nb stub p /\ l2 <> 0n /\
          (case h of NONE => T
           | SOME (_,p,l1,l2) => word_nb stub p /\ l1 <> stub))) /\
  (word_nb stub (wordLang$Alloc _ _) <=> F) /\
  (word_nb stub (wordLang$StoreConsts _ _ _ _ _) <=> F) /\
  (word_nb stub (wordLang$Install _ _ _ _ _ _) <=> F) /\
  (word_nb stub (wordLang$DataBufferWrite _ _) <=> F) /\
  (word_nb stub (wordLang$Get _ name) <=> ~bitmap_slot name) /\
  (word_nb stub (wordLang$Set name _) <=> ~bitmap_slot name) /\
  (word_nb stub (wordLang$LocValue _ l) <=> l <> stub) /\
  (word_nb stub _ <=> T)
End

Theorem stack_nb_wMoveAux[local,simp]:
  !xs kf. stack_nb stub (wMoveAux xs kf)
Proof
  ho_match_mp_tac wMoveAux_ind
  \\ rw [wMoveAux_def] \\ rw [oneline wMoveSingle_def]
  \\ rpt (TOP_CASE_TAC \\ gvs [])
QED

Theorem stack_nb_wStackLoad[local,simp]:
  !l prog. stack_nb stub (wStackLoad l prog) <=> stack_nb stub prog
Proof
  ho_match_mp_tac wStackLoad_ind \\ rw [wStackLoad_def]
QED

Theorem stack_nb_wRegWrite1[local]:
  (!reg. stack_nb stub (prog reg)) ==> stack_nb stub (wRegWrite1 prog r kf)
Proof
  PairCases_on `kf` \\ rw [wRegWrite1_def]
QED

Theorem stack_nb_wRegWrite2[local]:
  (!reg. stack_nb stub (prog reg)) ==> stack_nb stub (wRegWrite2 prog r kf)
Proof
  PairCases_on `kf` \\ rw [wRegWrite2_def]
QED

Theorem stack_nb_wLive[local,simp]:
  stack_nb stub (FST (wLive bits live bs kf))
Proof
  simp [oneline wLive_def] \\ rpt (TOP_CASE_TAC \\ gvs [])
  \\ pairarg_tac \\ gvs []
QED

Theorem stack_nb_stack_move[local,simp]:
  !n start offset i p. stack_nb stub (stack_move n start offset i p) <=> stack_nb stub p
Proof
  Induct \\ gvs [stack_move_def]
QED

Theorem stack_nb_copy_ret_aux[local,simp]:
  !k f n. stack_nb stub (copy_ret_aux k f n)
Proof
  ho_match_mp_tac copy_ret_aux_ind
  \\ rw [] \\ simp [Once copy_ret_aux_def] \\ rw []
  \\ fs [stackLangTheory.list_Seq_def]
QED

Theorem stack_nb_copy_ret[local,simp]:
  stack_nb stub (copy_ret perf b kf vs kont) <=> stack_nb stub kont
Proof
  PairCases_on `kf` \\ rw [copy_ret_def,SeqStackFree_def]
QED

Theorem Handler_slot[local,simp]:
  ~bitmap_slot Handler
Proof
  EVAL_TAC
QED

Theorem comp_stack_nb:
  !ac perf prog bs kf.
    word_nb stub prog /\ perf = F /\ stub <> raise_stub_location ==>
    stack_nb stub (FST (comp ac perf prog bs kf))
Proof
  ho_match_mp_tac comp_ind \\ rpt conj_tac
  \\ simp [comp_def,word_nb_def] \\ rpt strip_tac
  \\ rpt (pairarg_tac \\ gvs [])
  \\ TRY (PairCases_on `kf`)
  \\ gvs [word_nb_def]
  \\ rw [SeqStackFree_def,oneline wMove_def,oneline wInst_def,oneline wShareInst_def]
  \\ rpt (TOP_CASE_TAC
          \\ gvs [ELIM_UNCURRY,AllCaseEqs(),oneline call_dest_def,StackArgs_def,
                  StackHandlerArgs_F,PushHandler_F,PopHandler_F])
  \\ rpt (irule stack_nb_wRegWrite2 \\ rw [])
  \\ rpt (irule stack_nb_wRegWrite1 \\ rw [])
  \\ metis_tac [FST_EQ_EQUIV,SND_EQ_EQUIV]
QED

Theorem compile_word_to_stack_nb:
  !ac perf k prog bs prog' fs' bs'.
    EVERY (\(n,m,pp,md). word_nb stub pp) prog /\ stub <> raise_stub_location /\
    compile_word_to_stack ac perf k prog bs = (prog',fs',bs') /\ perf = F ==>
    EVERY (\(n,p,md). stack_nb stub p) prog'
Proof
  ho_match_mp_tac compile_word_to_stack_ind \\ rw []
  \\ gvs [compile_word_to_stack_def] \\ rpt (pairarg_tac \\ gvs [])
  \\ gvs [word_to_stackTheory.compile_prog_def] \\ rpt (pairarg_tac \\ gvs [])
  \\ rename [`comp ac F p0 bs0 kf = (q1,bs1)`]
  \\ qspecl_then [`ac`,`F`,`p0`,`bs0`,`kf`] mp_tac comp_stack_nb
  \\ simp []
QED

Theorem word_to_stack_compile_nb:
  word_to_stack$compile ac F prog = (bm,c,fs,p) /\
  EVERY (\(n,m,pp,md). word_nb store_consts_stub_location pp) prog ==>
  EVERY (\(n,p,md). n <> store_consts_stub_location ==>
                    stack_nb store_consts_stub_location p) p
Proof
  rw [word_to_stackTheory.compile_def] \\ pairarg_tac \\ gvs []
  \\ drule_at (Pat `compile_word_to_stack _ _ _ _ _ = _`) compile_word_to_stack_nb
  \\ disch_then (qspec_then `store_consts_stub_location` mp_tac)
  \\ impl_tac >- (simp [] \\ EVAL_TAC)
  \\ strip_tac
  \\ conj_tac >- simp [raise_stub_F]
  \\ fs [EVERY_MEM,FORALL_PROD] \\ metis_tac []
QED

(* stack_rawcall *)

Theorem stack_nb_rawcall_comp[local]:
  !i p. stack_nb stub p ==> stack_nb stub (stack_rawcall$comp i p)
Proof
  ho_match_mp_tac stack_rawcallTheory.comp_ind \\ rw []
  \\ simp [Once stack_rawcallTheory.comp_def]
  \\ every_case_tac \\ gvs []
  \\ rw [stack_rawcallTheory.comp_seq_def,stack_rawcallTheory.dest_case_def]
  \\ every_case_tac \\ gvs []
  \\ gvs [stack_nb_def,no_bitmaps_def]
QED

Theorem stack_nb_rawcall_compile:
  EVERY (\(n,p,md). n <> stub ==> stack_nb stub p) prog ==>
  EVERY (\(n,p,md). n <> stub ==> stack_nb stub p) (stack_rawcall$compile prog)
Proof
  rw [stack_rawcallTheory.compile_def,EVERY_MAP]
  \\ fs [EVERY_MEM,FORALL_PROD] \\ rw [] \\ res_tac \\ gvs []
  \\ rw [stack_rawcallTheory.comp_top_def]
  \\ every_case_tac \\ gvs [] \\ rpt conj_tac
  \\ irule stack_nb_rawcall_comp \\ gvs []
QED

(* stack_alloc *)

Theorem stack_nb_alloc_comp[local]:
  !n m p. stack_nb stub p /\ m <> 0 ==>
          stack_nb stub (FST (stack_alloc$comp n m p)) /\
          SND (stack_alloc$comp n m p) <> 0
Proof
  ho_match_mp_tac stack_allocTheory.comp_ind \\ rpt gen_tac
  \\ strip_tac \\ strip_tac
  \\ once_rewrite_tac [stack_allocTheory.comp_def]
  \\ Cases_on `p`
  \\ TRY (gvs [stack_nb_def,no_bitmaps_def] \\ NO_TAC)
  \\ gvs []
  \\ rpt (pairarg_tac \\ gvs [])
  \\ every_case_tac \\ gvs []
  \\ rpt (pairarg_tac \\ gvs [])
QED

Theorem stack_nb_alloc_compile:
  EVERY (\(n,p,md). n <> stub ==> stack_nb stub p) prog /\ dc.gc_kind = None ==>
  EVERY (\(n,p,md). n <> stub ==> stack_nb stub p) (stack_alloc$compile aw dc prog)
Proof
  rw [stack_allocTheory.compile_def,EVERY_MAP]
  >- simp [stack_allocTheory.stubs_def,stack_allocTheory.word_gc_code_def,
           stackLangTheory.list_Seq_def,bitmap_slot_def]
  \\ fs [EVERY_MEM,FORALL_PROD,stack_allocTheory.prog_comp_def] \\ rw []
  \\ irule (cj 1 stack_nb_alloc_comp)
  \\ conj_tac >- (once_rewrite_tac [stack_allocProofTheory.next_lab_EQ_MAX] \\ simp [MAX_DEF])
  \\ res_tac
QED

Theorem EVERY_no_bitmaps_code:
  EVERY (\(n,p,md). n <> stub ==> stack_nb stub p) prog ==>
  no_bitmaps_code stub (fromAList prog)
Proof
  rw [no_bitmaps_code_def,lookup_fromAList,GSYM stack_nb_def]
  \\ imp_res_tac ALOOKUP_MEM
  \\ fs [EVERY_MEM,FORALL_PROD,stack_nb_def] \\ res_tac \\ fs []
QED

(* all the passes from wordLang *)
Theorem word_nb_IMP_no_bitmaps_code:
  word_to_stack$compile ac F prog = (bm,c,fs,p) /\
  EVERY (\(n,m,pp,md). word_nb store_consts_stub_location pp) prog /\
  dc.gc_kind = None ==>
  no_bitmaps_code store_consts_stub_location
    (fromAList (stack_alloc$compile aw dc (stack_rawcall$compile p)))
Proof
  rw [] \\ irule EVERY_no_bitmaps_code
  \\ irule stack_nb_alloc_compile \\ simp []
  \\ irule stack_nb_rawcall_compile
  \\ drule_all word_to_stack_compile_nb \\ simp []
QED

(*** wordLang to wordLang ***)

Theorem remove_must_terminate_nb[local]:
  !p. not_created_subprogs (word_nb_P stub) p ==>
      not_created_subprogs (word_nb_P stub) (remove_must_terminate p)
Proof
  ho_match_mp_tac word_removeTheory.remove_must_terminate_ind
  \\ rw [word_removeTheory.remove_must_terminate_def,not_created_subprogs_def]
  \\ every_case_tac \\ gvs [not_created_subprogs_def]
QED

Theorem full_compile_single_nb[local]:
  not_created_subprogs (word_nb_P stub) (FST (SND (SND (FST x)))) ==>
  not_created_subprogs (word_nb_P stub)
    (FST (SND (SND (full_compile_single b t r a c x))))
Proof
  rw [word_to_wordTheory.full_compile_single_def]
  \\ pairarg_tac \\ simp []
  \\ irule remove_must_terminate_nb
  \\ drule compile_single_not_created_subprogs
  \\ disch_then (qspecl_then [`t`,`r`,`c`,`b`,`a`] mp_tac)
  \\ simp []
QED

Theorem word_to_word_compile_nb:
  word_to_word$compile wc ac progs = (col,wprog) /\
  EVERY (\(n,m,p,md). not_created_subprogs (word_nb_P stub) p) progs ==>
  EVERY (\(n,m,p,md). not_created_subprogs (word_nb_P stub) p) wprog
Proof
  rw [word_to_wordTheory.compile_def]
  \\ pairarg_tac \\ gvs []
  \\ `LENGTH n_oracles = LENGTH progs` by
    (fs [word_to_wordTheory.next_n_oracle_def] \\ every_case_tac \\ gvs [])
  \\ fs [EVERY_EL,EL_MAP,EL_ZIP,ELIM_UNCURRY] \\ rw []
  \\ irule full_compile_single_nb \\ simp []
QED

Theorem not_created_subprogs_IMP_word_nb:
  !stub p.
    not_created_subprogs (word_nb_P stub) p /\
    EVERY (\(l1,l2). l2 <> 0) (wordConvs$extract_labels p) ==>
    word_nb stub p
Proof
  ho_match_mp_tac word_nb_ind
  \\ rw [word_nb_def,not_created_subprogs_def,word_nb_P_def,wordConvsTheory.extract_labels_def]
  \\ every_case_tac \\ gvs [wordConvsTheory.extract_labels_def]
QED

(*** the whole chain ***)

Theorem pan_to_stack_no_bitmaps_code:
  word_to_word$compile wc ac
    (add_metadata md (pan_to_word$compile_prog isa pan_code)) = (col,wprog) /\
  EVERY (\(n,m,p,md). EVERY (\(l1,l2). l2 <> 0) (wordConvs$extract_labels p)) wprog /\
  word_to_stack$compile ac F wprog = (bm,c,fs,p) /\ dc.gc_kind = None ==>
  no_bitmaps_code store_consts_stub_location
    (fromAList (stack_alloc$compile aw dc (stack_rawcall$compile p)))
Proof
  strip_tac
  \\ drule word_nb_IMP_no_bitmaps_code \\ disch_then irule \\ simp []
  \\ qspecl_then [`store_consts_stub_location`] mp_tac (GEN_ALL pan_to_word_compile_prog_nb)
  \\ impl_tac >- EVAL_TAC
  \\ strip_tac
  \\ drule word_to_word_compile_nb
  \\ disch_then (qspec_then `store_consts_stub_location` mp_tac)
  \\ impl_tac >- (
    pop_assum (qspecl_then [`pan_code`,`isa`] mp_tac)
    \\ simp [EVERY_MEM,FORALL_PROD,backend_commonTheory.add_metadata_def,MEM_MAP,
             PULL_EXISTS,EXISTS_PROD])
  \\ fs [EVERY_MEM,FORALL_PROD] \\ rw []
  \\ irule not_created_subprogs_IMP_word_nb
  \\ fs [EVERY_MEM,FORALL_PROD] \\ metis_tac []
QED
