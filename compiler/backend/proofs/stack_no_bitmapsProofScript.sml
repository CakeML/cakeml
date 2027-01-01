(*
  A swap lemma for stackLang: a program that does not use the bitmaps and the
  code and data buffers does not depend on them, and does not depend on the
  store slots with their addresses
*)
Theory stack_no_bitmapsProof
Libs
  preamble
Ancestors
  stackSem stackProps

Definition bitmap_slot_def:
  bitmap_slot name <=>
    MEM name [BitmapBase; BitmapBuffer; BitmapBufferEnd; CodeBuffer; CodeBufferEnd]
End

(* no use of the bitmaps, of the code and data buffers, and of the store
   slots that hold their addresses *)
Definition no_bitmaps_def:
  (no_bitmaps (Get r name) <=> ~bitmap_slot name) /\
  (no_bitmaps (Set name r) <=> ~bitmap_slot name) /\
  (no_bitmaps (Alloc n) <=> F) /\
  (no_bitmaps (StoreConsts r1 r2 stub) <=> F) /\
  (no_bitmaps (Install r1 r2 r3 r4 r5 r6) <=> F) /\
  (no_bitmaps (DataBufferWrite r1 r2) <=> F) /\
  (no_bitmaps (BitmapLoad r1 r2) <=> F) /\
  (no_bitmaps (Seq p1 p2) <=> no_bitmaps p1 /\ no_bitmaps p2) /\
  (no_bitmaps (If cmp r ri p1 p2) <=> no_bitmaps p1 /\ no_bitmaps p2) /\
  (no_bitmaps (Loop p) <=> no_bitmaps p) /\
  (no_bitmaps (Call ret dest handler live) <=>
     (case ret of NONE => T | SOME (p,_,_,l2) => no_bitmaps p /\ l2 <> 0n) /\
     (case handler of NONE => T | SOME (p,_) => no_bitmaps p)) /\
  (no_bitmaps (p:stackLang$prog) <=> T)
End

Definition bitmaps_rel_def:
  bitmaps_rel (s:('a,'c,'ffi) stackSem$state) t <=>
    (?b cb db st. t = s with <| bitmaps := b; code_buffer := cb;
                                data_buffer := db; store := st |>) /\
    !name. ~bitmap_slot name ==> FLOOKUP t.store name = FLOOKUP s.store name
End

Theorem bitmaps_rel_imp:
  bitmaps_rel s t ==>
  t.regs = s.regs /\ t.fp_regs = s.fp_regs /\ t.stack = s.stack /\
  t.stack_space = s.stack_space /\ t.memory = s.memory /\
  t.mdomain = s.mdomain /\ t.sh_mdomain = s.sh_mdomain /\
  t.compile = s.compile /\ t.compile_oracle = s.compile_oracle /\
  t.gc_fun = s.gc_fun /\ t.use_stack = s.use_stack /\
  t.use_store = s.use_store /\ t.use_alloc = s.use_alloc /\
  t.clock = s.clock /\ t.code = s.code /\ t.ffi = s.ffi /\
  t.ffi_save_regs = s.ffi_save_regs /\ t.be = s.be /\
  t.malloc_oracle = s.malloc_oracle /\ t.malloc_state = s.malloc_state /\
  t.malloc_arena = s.malloc_arena /\
  FLOOKUP t.store CurrHeap = FLOOKUP s.store CurrHeap
Proof
  rw [bitmaps_rel_def] \\ gvs [] \\ first_x_assum irule \\ EVAL_TAC
QED

val upd_tac =
  rw [bitmaps_rel_def] \\ gvs []
  \\ fs [set_var_def,set_fp_var_def,dec_clock_def,empty_env_def,set_store_def,
         FLOOKUP_UPDATE]
  \\ simp [state_component_equality] \\ rw [] \\ gvs [];

Theorem bitmaps_rel_upd:
  bitmaps_rel s t ==>
  bitmaps_rel (set_var v x s) (set_var v x t) /\
  bitmaps_rel (set_fp_var v y s) (set_fp_var v y t) /\
  bitmaps_rel (dec_clock s) (dec_clock t) /\
  bitmaps_rel (empty_env s) (empty_env t) /\
  bitmaps_rel (set_store n x s) (set_store n x t) /\
  (!r. bitmaps_rel (s with regs := r) (t with regs := r)) /\
  (!r. bitmaps_rel (s with fp_regs := r) (t with fp_regs := r)) /\
  (!r. bitmaps_rel (s with memory := r) (t with memory := r)) /\
  (!r. bitmaps_rel (s with mdomain := r) (t with mdomain := r)) /\
  (!r. bitmaps_rel (s with stack := r) (t with stack := r)) /\
  (!r. bitmaps_rel (s with stack_space := r) (t with stack_space := r)) /\
  (!r. bitmaps_rel (s with clock := r) (t with clock := r)) /\
  (!r. bitmaps_rel (s with ffi := r) (t with ffi := r)) /\
  (!r. bitmaps_rel (s with malloc_oracle := r) (t with malloc_oracle := r)) /\
  (!r. bitmaps_rel (s with malloc_state := r) (t with malloc_state := r))
Proof
  strip_tac \\ rpt conj_tac \\ rpt gen_tac \\ pop_assum mp_tac \\ upd_tac
QED

Theorem get_var_bitmaps_rel:
  bitmaps_rel s t ==>
  (!v. get_var v t = get_var v s) /\ (!v. get_var_imm v t = get_var_imm v s) /\
  (!v. get_fp_var v t = get_fp_var v s)
Proof
  strip_tac \\ imp_res_tac bitmaps_rel_imp
  \\ rpt conj_tac \\ rpt gen_tac
  \\ TRY (Cases_on `v`) \\ simp [get_var_def,get_var_imm_def,get_fp_var_def]
QED

Theorem mem_bitmaps_rel:
  bitmaps_rel s t ==>
  (!a. mem_load a t = mem_load a s) /\ (!a. mem_load_32 t.memory t.mdomain t.be a = mem_load_32 s.memory s.mdomain s.be a) /\
  (!a w. OPTREL bitmaps_rel (mem_store a w s) (mem_store a w t))
Proof
  strip_tac \\ imp_res_tac bitmaps_rel_imp
  \\ rw [mem_load_def,mem_store_def]
  \\ simp [bitmaps_rel_upd]
QED

Theorem word_exp_rel_simps:
  bitmaps_rel s t ==>
  (!i. word_exp t (Const i) = word_exp s (Const i)) /\
  (!i. word_exp t (Var i) = word_exp s (Var i)) /\
  (word_exp t (Lookup CurrHeap) = word_exp s (Lookup CurrHeap)) /\
  (!b x y. word_exp t (Op b [Var x; Var y]) = word_exp s (Op b [Var x; Var y])) /\
  (!b x y. word_exp t (Op b [Var x; Const y]) = word_exp s (Op b [Var x; Const y])) /\
  (!b x. word_exp t (Op b [Var x; Lookup CurrHeap]) = word_exp s (Op b [Var x; Lookup CurrHeap])) /\
  (!b x y. word_exp t (Shift b (Var x) (Var y)) = word_exp s (Shift b (Var x) (Var y))) /\
  (!b x y. word_exp t (Shift b (Var x) (Const y)) = word_exp s (Shift b (Var x) (Const y)))
Proof
  strip_tac \\ imp_res_tac bitmaps_rel_imp
  \\ rw [word_exp_def]
QED

Theorem get_vars_bitmaps_rel:
  !vs s t. bitmaps_rel s t ==> get_vars vs t = get_vars vs s
Proof
  Induct \\ rw [get_vars_def] \\ imp_res_tac get_var_bitmaps_rel \\ gvs []
  \\ first_x_assum drule \\ simp []
QED

Theorem inst_bitmaps_rel:
  bitmaps_rel s t /\ inst i s = SOME s1 ==>
  ?t1. inst i t = SOME t1 /\ bitmaps_rel s1 t1
Proof
  strip_tac
  \\ imp_res_tac bitmaps_rel_imp
  \\ imp_res_tac get_var_bitmaps_rel
  \\ imp_res_tac get_vars_bitmaps_rel
  \\ imp_res_tac word_exp_rel_simps
  \\ imp_res_tac mem_bitmaps_rel
  \\ Cases_on `i`
  \\ TRY (rename [`Arith a`] \\ Cases_on `a`
      \\ TRY (rename [`Binop b n1 n2 ri`] \\ Cases_on `ri`)
      \\ TRY (rename [`asm$Shift b n1 n2 ri`] \\ Cases_on `ri`))
  \\ TRY (rename [`Mem m r a`] \\ Cases_on `a` \\ Cases_on `m`)
  \\ TRY (rename [`FP f`] \\ Cases_on `f`)
  \\ gvs [inst_def,assign_def,AllCaseEqs(),bitmaps_rel_upd,PULL_EXISTS]
  >- (qexists_tac `set_var n1 (Word w) t` \\ simp [bitmaps_rel_upd])
  >- (rename [`mem_store a w s`]
      \\ first_x_assum (qspecl_then [`w`,`a`] mp_tac)
      \\ simp [OPTREL_def])
  \\ rename [`ODD n`] \\ Cases_on `ODD n` \\ gvs [bitmaps_rel_upd]
QED

Theorem sh_mem_op_bitmaps_rel:
  bitmaps_rel s t /\ sh_mem_op op r a s = (res,s1) ==>
  ?t1. sh_mem_op op r a t = (res,t1) /\ bitmaps_rel s1 t1
Proof
  strip_tac
  \\ imp_res_tac bitmaps_rel_imp
  \\ imp_res_tac get_var_bitmaps_rel
  \\ Cases_on `op`
  \\ fs [sh_mem_op_def,sh_mem_load_def,sh_mem_store_def,
         sh_mem_load_byte_def,sh_mem_store_byte_def,
         sh_mem_load16_def,sh_mem_store16_def,
         sh_mem_load32_def,sh_mem_store32_def]
  \\ gvs [AllCaseEqs()] \\ simp [bitmaps_rel_upd]
QED

(* the code address of a stub that the program never uses *)
Definition no_loc_def:
  no_loc stub (s:('a,'c,'ffi) stackSem$state) <=>
    (!v. FLOOKUP s.regs v <> SOME (Loc stub 0)) /\
    (!v. FLOOKUP s.store v <> SOME (Loc stub 0)) /\
    (!a. s.memory a <> Loc stub 0) /\
    ~MEM (Loc stub 0) s.stack
End

Definition no_bitmaps_code_def:
  no_bitmaps_code stub code <=>
    !n p md. lookup n code = SOME (p,md) /\ n <> stub ==>
             no_bitmaps p /\ (stub,0) NOTIN get_code_labels p /\
             (stub,1) NOTIN get_code_labels p
End

Theorem no_loc_upd:
  no_loc stub s ==>
  (x <> Loc stub 0 ==> no_loc stub (set_var v x s)) /\
  no_loc stub (set_var v (Word w) s) /\
  no_loc stub (set_fp_var v y s) /\
  no_loc stub (dec_clock s) /\
  no_loc stub (empty_env s) /\
  (x <> Loc stub 0 ==> no_loc stub (set_store n x s)) /\
  (!c. no_loc stub (s with clock := c)) /\
  (!c. no_loc stub (s with stack_space := c)) /\
  (!r. no_loc stub (s with regs := DRESTRICT s.regs r))
Proof
  rw [no_loc_def,set_var_def,set_fp_var_def,dec_clock_def,empty_env_def,
      set_store_def,FLOOKUP_UPDATE,FLOOKUP_DRESTRICT]
  \\ rw [] \\ CCONTR_TAC \\ gvs []
QED

Theorem no_loc_byte:
  (!a. m a <> Loc stub 0) /\ mem_store_byte_aux m dm be a b = SOME m1 ==>
  !a. m1 a <> Loc stub 0
Proof
  rw [wordSemTheory.mem_store_byte_aux_def]
  \\ gvs [AllCaseEqs(),APPLY_UPDATE_THM] \\ rw []
QED

Theorem no_loc_store_32:
  (!a. m a <> Loc stub 0) /\ mem_store_32 m dm be a b = SOME m1 ==>
  !a. m1 a <> Loc stub 0
Proof
  rw [wordSemTheory.mem_store_32_def]
  \\ gvs [AllCaseEqs(),APPLY_UPDATE_THM] \\ rw []
QED

Theorem no_loc_write_bytearray:
  !bs a m. (!a. m a <> Loc stub 0) ==>
           !x. write_bytearray a bs m dm be x <> Loc stub 0
Proof
  Induct \\ rw [wordSemTheory.write_bytearray_def]
  \\ CASE_TAC \\ simp []
  \\ drule_at (Pos last) no_loc_byte \\ simp []
QED

Theorem get_var_no_loc:
  no_loc stub s ==> get_var v s <> SOME (Loc stub 0)
Proof
  rw [no_loc_def,get_var_def]
QED

Theorem mem_load_no_loc:
  no_loc stub s ==> mem_load a s <> SOME (Loc stub 0)
Proof
  rw [no_loc_def,mem_load_def]
QED

Theorem inst_no_loc:
  no_loc stub s /\ inst i s = SOME s1 ==> no_loc stub s1
Proof
  strip_tac
  \\ imp_res_tac get_var_no_loc
  \\ imp_res_tac mem_load_no_loc
  \\ `!v. FLOOKUP s.regs v <> SOME (Loc stub 0)` by fs [no_loc_def]
  \\ Cases_on `i`
  \\ TRY (rename [`Arith a`] \\ Cases_on `a`)
  \\ TRY (rename [`Mem m r a`] \\ Cases_on `a` \\ Cases_on `m`)
  \\ TRY (rename [`FP f`] \\ Cases_on `f`)
  \\ gvs [inst_def,assign_def,AllCaseEqs(),no_loc_upd]
  \\ TRY (drule_then irule (cj 1 no_loc_upd) \\ strip_tac \\ gvs []
          \\ res_tac \\ fs [] \\ NO_TAC)
  \\ TRY (imp_res_tac no_loc_byte \\ imp_res_tac no_loc_store_32
          \\ gvs [mem_store_def] \\ fs [no_loc_def,APPLY_UPDATE_THM]
          \\ rw [] \\ CCONTR_TAC \\ gvs [] \\ NO_TAC)
  \\ rename [`ODD n`] \\ Cases_on `ODD n` \\ gvs [no_loc_upd]
QED

Theorem sh_mem_op_no_loc:
  no_loc stub s /\ sh_mem_op op r a s = (res,s1) ==> no_loc stub s1
Proof
  Cases_on `op`
  \\ rw [sh_mem_op_def,sh_mem_load_def,sh_mem_store_def,
         sh_mem_load_byte_def,sh_mem_store_byte_def,
         sh_mem_load16_def,sh_mem_store16_def,
         sh_mem_load32_def,sh_mem_store32_def]
  \\ gvs [AllCaseEqs()] \\ fs [no_loc_def,FLOOKUP_UPDATE] \\ rw []
QED

Theorem find_code_no_bitmaps:
  find_code dest regs code = SOME p /\ no_bitmaps_code stub code /\
  (!n. dest = INL n ==> n <> stub) /\
  (!v. FLOOKUP regs v <> SOME (Loc stub 0)) ==>
  no_bitmaps p /\ (stub,0) NOTIN get_code_labels p /\ (stub,1) NOTIN get_code_labels p
Proof
  Cases_on `dest` \\ rw [find_code_def,no_bitmaps_code_def]
  \\ gvs [AllCaseEqs()]
  \\ rename [`FST z`] \\ Cases_on `z` \\ gvs []
  \\ first_x_assum drule \\ simp []
  \\ impl_tac \\ simp [] \\ strip_tac \\ gvs []
QED

Theorem dest_Seq_no_bitmaps:
  dest_Seq p = SOME (p1,p2) /\ no_bitmaps p /\ (stub,0) NOTIN get_code_labels p /\
  (stub,1) NOTIN get_code_labels p ==>
  no_bitmaps p2 /\ (stub,0) NOTIN get_code_labels p2 /\ (stub,1) NOTIN get_code_labels p2
Proof
  Cases_on `p` \\ rw [dest_Seq_def,no_bitmaps_def,get_code_labels_def] \\ gvs []
QED

Theorem no_bitmaps_code_lookup:
  no_bitmaps_code stub code /\ lookup n code = SOME (p,md) /\ n <> stub ==>
  no_bitmaps p /\ (stub,0) NOTIN get_code_labels p /\ (stub,1) NOTIN get_code_labels p
Proof
  rw [no_bitmaps_code_def] \\ res_tac
QED

Theorem fix_clock_evaluate[local]:
  fix_clock s (evaluate (p,s)) = evaluate (p,s)
Proof
  Cases_on `evaluate (p,s)` \\ imp_res_tac evaluate_clock
  \\ simp [fix_clock_def,state_component_equality,MIN_DEF]
QED

Theorem call_code[local]:
  (dec_clock s).code = s.code /\ (set_var n x s).code = s.code /\
  (empty_env s).code = s.code
Proof
  EVAL_TAC
QED

Theorem no_loc_call[local]:
  no_loc stub s ==>
  no_loc stub (dec_clock (s with regs := DRESTRICT s.regs r)) /\
  (l2 <> 0 ==>
   no_loc stub (dec_clock (set_var n (Loc l1 l2) (s with regs := DRESTRICT s.regs r))))
Proof
  rw [no_loc_upd]
QED

Theorem no_loc_regs:
  no_loc stub s ==>
  (!v. FLOOKUP s.regs v <> SOME (Loc stub 0)) /\
  (!r v. FLOOKUP (s.regs \\ r) v <> SOME (Loc stub 0))
Proof
  rw [no_loc_def,DOMSUB_FLOOKUP_THM]
QED

val simple_tac =
  rpt strip_tac
  \\ fs [no_bitmaps_def]
  \\ qpat_x_assum `evaluate _ = _` mp_tac
  \\ simp [evaluate_def,fix_clock_evaluate]
  \\ strip_tac \\ gvs [AllCaseEqs(),UNCURRY_EQ,fix_clock_evaluate,call_code,no_loc_upd];

val leaf_tac =
  imp_res_tac get_var_no_loc
  \\ imp_res_tac inst_no_loc \\ imp_res_tac inst_const
  \\ TRY (`no_loc stub (dec_clock s)` by simp [no_loc_upd]
          \\ imp_res_tac sh_mem_op_no_loc \\ imp_res_tac sh_mem_op_const
          \\ gvs [call_code] \\ NO_TAC)
  \\ gvs [call_code]
  \\ TRY (fs [no_loc_def,set_var_def,set_store_def,FLOOKUP_UPDATE,FLOOKUP_DRESTRICT]
          \\ rw [] \\ CCONTR_TAC \\ gvs [EL_MEM,MEM_LUPDATE]
          \\ imp_res_tac EL_MEM \\ gvs [] \\ NO_TAC)
  \\ TRY (fs [no_loc_def,FLOOKUP_DRESTRICT] \\ rw [] \\ irule no_loc_write_bytearray \\ simp [] \\ NO_TAC);

fun known th = (* th : A ==> !stub. B stub ==> C *)
  first_x_assum (fn a => mp_tac (MATCH_MP th a) THEN assume_tac a)
  \\ disch_then (qspec_then `stub` mp_tac)
  \\ (impl_tac >- (rw [no_loc_regs,call_code] \\ gvs [] \\ NO_TAC))
  \\ strip_tac;

val find_code_known = prove(
  ``find_code dest regs code = SOME p ==>
    !stub. no_bitmaps_code stub code /\ (!n. dest = INL n ==> n <> stub) /\
           (!v. FLOOKUP regs v <> SOME (Loc stub 0)) ==>
      no_bitmaps p /\ (stub,0) NOTIN get_code_labels p /\ (stub,1) NOTIN get_code_labels p``,
  rpt strip_tac \\ drule_all find_code_no_bitmaps \\ simp []);
val lookup_known = prove(
  ``lookup n code = SOME (p,md) ==>
    !stub. no_bitmaps_code stub code /\ n <> stub ==>
      no_bitmaps p /\ (stub,0) NOTIN get_code_labels p /\ (stub,1) NOTIN get_code_labels p``,
  rpt strip_tac \\ drule_all no_bitmaps_code_lookup \\ simp []);
val dest_Seq_known = prove(
  ``dest_Seq p = SOME (p1,p2) ==>
    !stub. no_bitmaps p /\ (stub,0) NOTIN get_code_labels p /\ (stub,1) NOTIN get_code_labels p ==>
      no_bitmaps p2 /\ (stub,0) NOTIN get_code_labels p2 /\ (stub,1) NOTIN get_code_labels p2``,
  rpt strip_tac \\ drule_all dest_Seq_no_bitmaps \\ simp []);

val rec_tac =
  TRY (known find_code_known) \\ TRY (known lookup_known) \\ TRY (known dest_Seq_known)
  \\ gvs [call_code,no_loc_call,no_loc_upd,STOP_def,no_bitmaps_def]
  \\ gvs [call_code,no_loc_call,no_loc_upd,STOP_def,no_bitmaps_def];

val ss = srw_ss();
val dst_tac = simp_tac ss [] \\ Cases_on `dest` \\ simp_tac ss [] \\ rpt strip_tac \\ rveq;
val drop_ihs = MAP_EVERY (fn n => TRY (markerLib.unhide_x_assum n kall_tac)) ["i1","i2","i3","i4"];
fun code_tac q =
  first_assum (fn a => mp_tac (MATCH_MP find_code_known a))
  \\ disch_then (qspec_then `stub` mp_tac)
  \\ (impl_tac >- (drop_ihs \\ rpt conj_tac \\ TRY (first_assum ACCEPT_TAC)
        \\ TRY (imp_res_tac no_loc_regs \\ asm_simp_tac ss [] \\ NO_TAC)
        \\ rpt strip_tac \\ rveq \\ full_simp_tac ss []))
  \\ strip_tac;

val done_tac = drop_ihs \\ asm_simp_tac ss [] \\ rpt strip_tac \\ full_simp_tac ss []
  \\ rveq \\ asm_simp_tac ss [no_loc_upd,call_code] \\ NO_TAC;
fun use_ih nm (ttac:thm_tactic) = markerLib.use_hidden_assum nm ttac;
fun intro_tac pat k =
  disch_then (fn ihs => let val [i4,i3,i2,i1] = CONJUNCTS ihs in
    markerLib.hide_tac "i1" i1 \\ markerLib.hide_tac "i2" i2
    \\ markerLib.hide_tac "i3" i3 \\ markerLib.hide_tac "i4" i4 end)
    \\ rpt gen_tac
    \\ disch_then (fn th => MAP_EVERY assume_tac (rev (CONJUNCTS th)))
    \\ qmatch_assum_rename_tac pat
    \\ qpat_x_assum `evaluate _ = _` mp_tac
    \\ full_simp_tac ss [no_bitmaps_def]
    \\ simp_tac ss [evaluate_def,fix_clock_evaluate]
    \\ k ("i1","i2","i3","i4");

fun ret_tac (i1,i2,i3,i4) exn_tac =
  Cases_on `find_code dest (s.regs \\ x1) s.code` \\ asm_simp_tac ss []
  >- done_tac
  \\ qmatch_assum_rename_tac `find_code _ _ _ = SOME prog`
  \\ code_tac ()
  \\ Cases_on `s.clock = 0` \\ asm_simp_tac ss []
  >- done_tac
  \\ Cases_on `evaluate (prog,dec_clock (set_var x1 (Loc x2 x3)
                 (s with regs := DRESTRICT s.regs (domain live))))`
  \\ qmatch_assum_rename_tac `evaluate _ = (q,s2)`
  \\ use_ih i2 (qspecl_then [`(x0,x1,x2,x3)`,`x0`,`(x1,x2,x3)`,`x1`,`(x2,x3)`,`x2`,`x3`,`prog`] mp_tac)
  \\ asm_simp_tac ss [no_loc_call,call_code]
  \\ strip_tac
  \\ Cases_on `q`
  >- done_tac
  \\ qmatch_assum_rename_tac `evaluate _ = (SOME q,s2)` \\ Cases_on `q` \\ asm_simp_tac ss []
  \\ TRY done_tac
  >- (
    IF_CASES_TAC >- done_tac
    \\ full_simp_tac ss [] \\ rveq
    \\ use_ih i3 (qspecl_then [`(x0,x1,x2,x3)`,`x0`,`(x1,x2,x3)`,`x1`,`(x2,x3)`,`x2`,`x3`,`prog`,
         `SOME (Result (Loc x2 x3))`,`s2`,`Result (Loc x2 x3)`,`Loc x2 x3`] mp_tac)
    \\ asm_simp_tac ss []
    \\ rpt strip_tac \\ res_tac \\ asm_rewrite_tac [])
  \\ exn_tac (i1,i2,i3,i4);

(* Call, by the four cases for the return and exception handlers: b1, b2, b3, b4 *)
val b1 = (intro_tac `evaluate (Call NONE dest NONE live,s) = (r,s1)` (fn (i1,i2,i3,i4) =>
      Cases_on `find_code dest s.regs s.code` \\ asm_simp_tac ss []
      >- done_tac
      \\ qmatch_assum_rename_tac `find_code _ _ _ = SOME prog`
      \\ code_tac ()
      \\ Cases_on `s.clock = 0` \\ asm_simp_tac ss []
      >- done_tac
      \\ Cases_on `evaluate (prog,dec_clock (s with regs := DRESTRICT s.regs (domain live)))`
      \\ use_ih i1 (qspec_then `prog` mp_tac)
      \\ asm_simp_tac ss [no_loc_call,call_code]
      \\ strip_tac \\ Cases_on `bad_fun_return q` \\ done_tac));
val b2 = intro_tac `evaluate (Call NONE dest (SOME hh) live,s) = (r,s1)` (fn _ =>
      Cases_on `find_code dest s.regs s.code` \\ asm_simp_tac ss [] \\ done_tac);
val b3 = (intro_tac `evaluate (Call (SOME (x0,x1,x2,x3)) dest NONE live,s) = (r,s1)` (fn ihs => ret_tac ihs (fn _ => done_tac)));
val b4 = intro_tac `evaluate (Call (SOME (x0,x1,x2,x3)) dest (SOME (x0',x1',x2')) live,s) = (r,s1)` (fn ihs => ret_tac ihs (fn (i1,i2,i3,i4) =>
    IF_CASES_TAC >- done_tac
    \\ full_simp_tac ss [] \\ rveq
    \\ use_ih i4 (qspecl_then [`(x0,x1,x2,x3)`,`x0`,`(x1,x2,x3)`,`x1`,`(x2,x3)`,`x2`,`x3`,`prog`,
         `SOME (Exception (Loc x1' x2'))`,`s2`,`Exception (Loc x1' x2')`,`Loc x1' x2'`,
         `(x0',x1',x2')`,`x0'`,`(x1',x2')`,`x1'`,`x2'`] mp_tac)
    \\ asm_simp_tac ss []
    \\ rpt strip_tac \\ res_tac \\ asm_rewrite_tac []));

val call_tac =
  rpt gen_tac
  \\ Cases_on `ret`
  >- (Cases_on `handler` >- b1 \\ b2)
  \\ PairCases_on `x`
  \\ Cases_on `handler` >- b3
  \\ PairCases_on `x` \\ b4;

Theorem evaluate_no_loc:
  !p s r s1.
    evaluate (p,s) = (r,s1) /\ no_loc stub s /\ no_bitmaps p /\
    (stub,0) NOTIN get_code_labels p /\ (stub,1) NOTIN get_code_labels p /\
    no_bitmaps_code stub s.code ==>
    no_loc stub s1 /\ s1.code = s.code
Proof
  recInduct evaluate_ind \\ rpt conj_tac
  >~ [`Call`] >- call_tac
  \\ TRY (simp [no_bitmaps_def] \\ NO_TAC)
  \\ simple_tac \\ TRY (rec_tac \\ NO_TAC) \\ leaf_tac
QED

Theorem bitmaps_rel_sym:
  bitmaps_rel s t ==> bitmaps_rel t s
Proof
  rw [bitmaps_rel_def] \\ gvs [] \\ simp [state_component_equality]
QED

Theorem bitmaps_rel_call[local]:
  bitmaps_rel s t ==>
  bitmaps_rel (dec_clock (s with regs := r)) (dec_clock (t with regs := r)) /\
  bitmaps_rel (dec_clock (set_var n x (s with regs := r)))
              (dec_clock (set_var n x (t with regs := r)))
Proof
  rw [bitmaps_rel_upd]
QED

val simple2_tac =
  rpt strip_tac
  \\ imp_res_tac bitmaps_rel_imp
  \\ imp_res_tac get_var_bitmaps_rel
  \\ imp_res_tac word_exp_rel_simps
  \\ fs [no_bitmaps_def]
  \\ qpat_x_assum `evaluate _ = _` mp_tac
  \\ simp [evaluate_def,fix_clock_evaluate]
  \\ strip_tac \\ gvs [AllCaseEqs(),UNCURRY_EQ,fix_clock_evaluate]
  \\ simp [bitmaps_rel_upd,call_code];

val leaf2_tac =
  TRY (Cases_on `inst i t`
       >- simp []
       \\ imp_res_tac bitmaps_rel_sym
       \\ imp_res_tac inst_bitmaps_rel \\ gvs [] \\ NO_TAC)
  \\ TRY (imp_res_tac inst_bitmaps_rel \\ imp_res_tac inst_const \\ gvs [] \\ NO_TAC)
  \\ TRY (`FLOOKUP t.store name = FLOOKUP s.store name` by fs [bitmaps_rel_def]
          \\ gvs [bitmaps_rel_upd] \\ NO_TAC)
  \\ TRY (fs [bitmaps_rel_def] \\ gvs [] \\ simp [state_component_equality]
          \\ NO_TAC)
  \\ TRY (`bitmaps_rel (dec_clock s) (dec_clock t)` by simp [bitmaps_rel_upd]
          \\ drule_all sh_mem_op_bitmaps_rel \\ strip_tac
          \\ imp_res_tac sh_mem_op_const \\ gvs [call_code] \\ NO_TAC);

val use2_tac =
  (impl_tac >- (simp [bitmaps_rel_call,bitmaps_rel_upd,call_code,STOP_def,no_bitmaps_def,
                      no_loc_call,no_loc_upd]
                \\ NO_TAC))
  \\ strip_tac \\ gvs [call_code,STOP_def];

(* evaluate_no_loc applied to the first evaluation from s *)
val no_loc_step_tac =
  qpat_assum `evaluate (_,s) = (_,_)` (fn a =>
    mp_then (Pos hd) (qspec_then `stub` mp_tac) evaluate_no_loc a)
  \\ (impl_tac >- (simp [] \\ NO_TAC)) \\ strip_tac;

val rec2_tac =
  TRY (known find_code_known) \\ TRY (known lookup_known) \\ TRY (known dest_Seq_known)
  \\ TRY no_loc_step_tac
  \\ fs [call_code]
  \\ rpt (FIRST
      [first_x_assum (qspec_then
         `dec_clock (t with regs := DRESTRICT s.regs (domain live))` mp_tac)
       \\ use2_tac,
       first_x_assum (qspec_then `dec_clock t1` mp_tac) \\ use2_tac,
       first_x_assum (qspec_then `t1` mp_tac) \\ use2_tac,
       first_x_assum (qspec_then `t` mp_tac) \\ use2_tac])
  \\ imp_res_tac bitmaps_rel_imp
  \\ gvs [bitmaps_rel_upd,call_code,STOP_def];

val done2_tac = drop_ihs \\ asm_simp_tac ss [] \\ rpt strip_tac \\ full_simp_tac ss []
  \\ rveq \\ asm_simp_tac ss [bitmaps_rel_upd] \\ NO_TAC;

fun intro2_tac pat k =
  disch_then (fn ihs => let val [i4,i3,i2,i1] = CONJUNCTS ihs in
    markerLib.hide_tac "i1" i1 \\ markerLib.hide_tac "i2" i2
    \\ markerLib.hide_tac "i3" i3 \\ markerLib.hide_tac "i4" i4 end)
    \\ rpt gen_tac
    \\ disch_then (fn th => MAP_EVERY assume_tac (rev (CONJUNCTS th)))
    \\ qmatch_assum_rename_tac pat
    \\ qpat_x_assum `evaluate _ = _` mp_tac
    \\ full_simp_tac ss [no_bitmaps_def]
    \\ `t.regs = s.regs /\ t.code = s.code /\ t.clock = s.clock` by
         (drule bitmaps_rel_imp \\ simp_tac ss [])
    \\ simp_tac ss [evaluate_def,fix_clock_evaluate]
    \\ asm_simp_tac ss []
    \\ k ("i1","i2","i3","i4");

(* the theorem for the callee, by evaluate_no_loc *)
val callee_no_loc_tac =
  qpat_assum `evaluate (prog,_) = _` (fn a =>
    mp_then (Pos hd) (qspec_then `stub` mp_tac) evaluate_no_loc a)
  \\ (impl_tac >- (drop_ihs \\ asm_simp_tac ss [no_loc_call,call_code] \\ NO_TAC))
  \\ strip_tac;

fun ret2_tac (i1,i2,i3,i4) exn_tac =
  Cases_on `find_code dest (s.regs \\ x1) s.code` \\ asm_simp_tac ss []
  >- done2_tac
  \\ qmatch_assum_rename_tac `find_code _ _ _ = SOME prog`
  \\ code_tac ()
  \\ Cases_on `s.clock = 0` \\ asm_simp_tac ss []
  >- done2_tac
  \\ Cases_on `evaluate (prog,dec_clock (set_var x1 (Loc x2 x3)
                 (s with regs := DRESTRICT s.regs (domain live))))`
  \\ qmatch_assum_rename_tac `evaluate _ = (q,s2)`
  \\ callee_no_loc_tac
  \\ use_ih i2 (qspecl_then [`(x0,x1,x2,x3)`,`x0`,`(x1,x2,x3)`,`x1`,`(x2,x3)`,`x2`,`x3`,`prog`] mp_tac)
  \\ asm_simp_tac ss [no_loc_call,call_code]
  \\ disch_then (qspec_then `dec_clock (set_var x1 (Loc x2 x3)
                 (t with regs := DRESTRICT s.regs (domain live)))` mp_tac)
  \\ asm_simp_tac ss [bitmaps_rel_call]
  \\ strip_tac \\ asm_simp_tac ss []
  \\ qmatch_assum_rename_tac `bitmaps_rel s2 t2`
  \\ Cases_on `q`
  >- done2_tac
  \\ qmatch_assum_rename_tac `evaluate (prog,dec_clock (set_var _ _ (s with regs := _))) = (SOME q,s2)`
  \\ Cases_on `q` \\ asm_simp_tac ss []
  \\ TRY done2_tac
  >- (
    IF_CASES_TAC >- done2_tac
    \\ full_simp_tac ss [] \\ rveq
    \\ use_ih i3 (qspecl_then [`(x0,x1,x2,x3)`,`x0`,`(x1,x2,x3)`,`x1`,`(x2,x3)`,`x2`,`x3`,`prog`,
         `SOME (Result (Loc x2 x3))`,`s2`,`Result (Loc x2 x3)`,`Loc x2 x3`] mp_tac)
    \\ asm_simp_tac ss []
    \\ rpt strip_tac \\ first_x_assum drule_all \\ asm_rewrite_tac [])
  \\ exn_tac (i1,i2,i3,i4);

(* Call, by the four cases for the return and exception handlers: c1, c2, c3, c4 *)
val c1 = (intro2_tac `evaluate (Call NONE dest NONE live,s) = (r,s1)` (fn (i1,i2,i3,i4) =>
      Cases_on `find_code dest s.regs s.code` \\ asm_simp_tac ss []
      >- done2_tac
      \\ qmatch_assum_rename_tac `find_code _ _ _ = SOME prog`
      \\ code_tac ()
      \\ Cases_on `s.clock = 0` \\ asm_simp_tac ss []
      >- done2_tac
      \\ Cases_on `evaluate (prog,dec_clock (s with regs := DRESTRICT s.regs (domain live)))`
      \\ use_ih i1 (qspec_then `prog` mp_tac)
      \\ asm_simp_tac ss [no_loc_call,call_code]
      \\ disch_then (qspec_then `dec_clock (t with regs := DRESTRICT s.regs (domain live))` mp_tac)
      \\ asm_simp_tac ss [bitmaps_rel_call]
      \\ strip_tac \\ asm_simp_tac ss [] \\ Cases_on `bad_fun_return q` \\ done2_tac));
val c2 = intro2_tac `evaluate (Call NONE dest (SOME hh) live,s) = (r,s1)` (fn _ =>
      Cases_on `find_code dest s.regs s.code` \\ asm_simp_tac ss [] \\ done2_tac);
val c3 = (intro2_tac `evaluate (Call (SOME (x0,x1,x2,x3)) dest NONE live,s) = (r,s1)`
            (fn ihs => ret2_tac ihs (fn _ => done2_tac)));
val c4 = intro2_tac `evaluate (Call (SOME (x0,x1,x2,x3)) dest (SOME (x0',x1',x2')) live,s) = (r,s1)`
  (fn ihs => ret2_tac ihs (fn (i1,i2,i3,i4) =>
    IF_CASES_TAC >- done2_tac
    \\ full_simp_tac ss [] \\ rveq
    \\ use_ih i4 (qspecl_then [`(x0,x1,x2,x3)`,`x0`,`(x1,x2,x3)`,`x1`,`(x2,x3)`,`x2`,`x3`,`prog`,
         `SOME (Exception (Loc x1' x2'))`,`s2`,`Exception (Loc x1' x2')`,`Loc x1' x2'`,
         `(x0',x1',x2')`,`x0'`,`(x1',x2')`,`x1'`,`x2'`] mp_tac)
    \\ asm_simp_tac ss []
    \\ rpt strip_tac \\ first_x_assum drule_all \\ asm_rewrite_tac []));

val call2_tac =
  rpt gen_tac
  \\ Cases_on `ret`
  >- (Cases_on `handler` >- c1 \\ c2)
  \\ PairCases_on `x`
  \\ Cases_on `handler` >- c3
  \\ PairCases_on `x` \\ c4;

Theorem evaluate_bitmaps_rel:
  !p s r s1 t.
    evaluate (p,s) = (r,s1) /\ bitmaps_rel s t /\ no_bitmaps p /\
    (stub,0) NOTIN get_code_labels p /\ (stub,1) NOTIN get_code_labels p /\
    no_bitmaps_code stub s.code /\ no_loc stub s ==>
    ?t1. evaluate (p,t) = (r,t1) /\ bitmaps_rel s1 t1
Proof
  recInduct evaluate_ind \\ rpt conj_tac
  >~ [`Call`] >- call2_tac
  \\ TRY (simp [no_bitmaps_def] \\ NO_TAC)
  \\ simple2_tac \\ leaf2_tac \\ TRY (rec2_tac \\ NO_TAC)
QED

Theorem semantics_bitmaps_rel:
  bitmaps_rel s t /\ no_bitmaps_code stub s.code /\ no_loc stub s /\ start <> stub ==>
  semantics live start t = semantics live start s
Proof
  strip_tac
  \\ `!k. ?r s1 t1.
        evaluate (Call NONE (INL start) NONE live, s with clock := k) = (r,s1) /\
        evaluate (Call NONE (INL start) NONE live, t with clock := k) = (r,t1) /\
        s1.ffi = t1.ffi` by
   (gen_tac
    \\ Cases_on `evaluate (Call NONE (INL start) NONE live, s with clock := k)`
    \\ drule evaluate_bitmaps_rel
    \\ disch_then (qspecl_then [`stub`,`t with clock := k`] mp_tac)
    \\ simp [bitmaps_rel_upd,no_bitmaps_def,no_loc_upd]
    \\ strip_tac \\ imp_res_tac bitmaps_rel_imp \\ simp [])
  \\ fs [SKOLEM_THM]
  \\ simp [semantics_def]
QED
