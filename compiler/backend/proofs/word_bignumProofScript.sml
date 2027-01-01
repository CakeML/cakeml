(*
  Correctness proof for word_bignum
*)
Theory word_bignumProof
Libs
  preamble helperLib
Ancestors
  mllist ast wordLang wordSem wordProps tailrec mc_multiword
  backend_common set_sep word_bignum

val good_dimindex_def = miscTheory.good_dimindex_def;
val env_to_list_lookup_equiv = wordPropsTheory.env_to_list_lookup_equiv;

val _ = temp_delsimps ["NORMEQ_CONV"]

val _ = augment_srw_ss [rewrites [integer_wordTheory.i2w_pos,
                                  integer_wordTheory.i2w_minus_1]]

val shift_def = backend_commonTheory.word_shift_def


(* semantics of the little language *)

Datatype:
  state = <| regs : num |-> 'a word
           ; arrays : address -> ('a word) list
           ; clock : num
           |>
End

Definition eval_exp_def:
  eval_exp s (Const w) = i2w w /\
  eval_exp s (Var v) = s.regs ' v /\
  eval_exp s (Op Add [x1;x2]) = eval_exp s x1 + eval_exp s x2 /\
  eval_exp s (Op Sub [x1;x2]) = eval_exp s x1 - eval_exp s x2 /\
  eval_exp s (Op And [x1;x2]) = word_and (eval_exp s x1) (eval_exp s x2) /\
  eval_exp s (Op Or [x1;x2]) = word_or (eval_exp s x1) (eval_exp s x2) /\
  eval_exp s (Op Xor [x1;x2]) = word_xor (eval_exp s x1) (eval_exp s x2) /\
  eval_exp s (Shift Lsl x1 x2) = eval_exp s x1 << (w2n (eval_exp s x2)) /\
  eval_exp s (Shift Asr x1 x2) = eval_exp s x1 >> (w2n (eval_exp s x2)) /\
  eval_exp s (Shift Lsr x1 x2) = eval_exp s x1 >>> (w2n (eval_exp s x2)) /\
  eval_exp s (Shift Ror x1 x2) = word_ror (eval_exp s x1) (w2n (eval_exp s x2))
End

Definition eval_exp_pre_def:
  (eval_exp_pre s (Const w) <=> T) /\
  (eval_exp_pre s (Var v) <=> v IN FDOM s.regs) /\
  (eval_exp_pre s (Op _ [x;y]) <=> eval_exp_pre s x /\ eval_exp_pre s y) /\
  (eval_exp_pre s (Shift sh x1 x2) <=>
     eval_exp_pre s x1 /\ eval_exp_pre s x2 ∧ (w2n (eval_exp s x2) < 32)) /\
  (eval_exp_pre s _ <=> F)
End

Definition eval_ri_pre_def:
(eval_ri_pre s (Reg r) <=> eval_exp_pre (s:'a state) (Var r)) /\
  (eval_ri_pre s (Imm (w:int)) <=> T)
End

Definition eval_ri_def:
  eval_ri s (Reg r) = eval_exp s (Var r) /\
  eval_ri s (Imm w) = i2w w
End

Definition dec_clock_def:
  dec_clock s = s with clock := s.clock - 1
End

Definition reg_write_def:
  reg_write v NONE (s:'a state) = s with regs := s.regs \\ v /\
  reg_write n (SOME v) s = s with regs := s.regs |+ (n,v)
End

Definition delete_vars_def:
  delete_vars [] s = s /\
  delete_vars (v::vs) s = reg_write v NONE (delete_vars vs s)
End

Definition array_write_def:
  array_write n v s = s with arrays := (n =+ v) s.arrays
End

Definition clock_write_def:
  clock_write l s = s with clock := l
End

Definition copy_vars_def:
  (copy_vars [] s t = SOME t) /\
  (copy_vars (n::ns) s t =
     case FLOOKUP s n of
     | NONE => NONE
     | SOME x => copy_vars ns s (reg_write n (SOME x) t))
End

Inductive eval:
  (!r s. Eval r s Skip (INR (s:'a state))) /\
  (!r s. Eval r s Continue (INL s)) /\
  (!r vs s. Eval r s (Delete vs) (INR (delete_vars vs (s:'a state)))) /\
  (!r s x n.
     eval_exp_pre s x ==>
     Eval r s (Assign n x) (INR (reg_write n (SOME (eval_exp s x)) s))) /\
  (!r s1 s2 s3 p1 p2.
     Eval r s1 p1 (INR s2) /\ Eval r s2 p2 s3 ==>
     Eval r s1 (Seq p1 p2) s3) /\
  (!rec s1 c r ri p1 p2 s2.
     r IN FDOM s1.regs /\ eval_ri_pre s1 ri /\
     Eval rec s1 (if word_cmp c (eval_exp s1 (Var r)) (eval_ri s1 ri)
              then p1 else p2) s2 ==>
     Eval rec s1 (If c r ri p1 p2) s2) /\
  (!rec s r i a w.
     (FLOOKUP s.regs i = SOME w) /\
     w2n w < LENGTH (s.arrays a) ==>
     Eval rec s (Load r i a) (INR (reg_write r (SOME (EL (w2n w) (s.arrays a))) s))) /\
  (!rec s r i w wr.
     (FLOOKUP s.regs i = SOME w) /\ (FLOOKUP s.regs r = SOME wr) /\
     w2n w < LENGTH (s.arrays Out) ==>
     Eval rec s (Store r i) (INR (array_write Out (LUPDATE wr (w2n w) (s.arrays Out)) s))) /\
  (!r s.
     Eval r s Swap (INR (array_write In1 (s.arrays In2)
                      (array_write In2 (s.arrays In1) s)))) /\
  (!r s r1 r2.
     n3 IN FDOM s.regs /\ eval_ri_pre s n4 /\ eval_ri_pre s n5 /\
     (eval_ri s n5 <> 0w ==> eval_ri s n5 = 1w) /\ n1 <> n2 /\
     (single_add_word (s.regs ' n3) (eval_ri s n4) (eval_ri s n5) = (r1,r2)) ==>
     Eval r s (Add n1 n2 n3 n4 n5)
      (INR (reg_write n1 (SOME r1) (reg_write n2 (SOME r2) s)))) /\
  (!r s n1 n2 n3 n4 n5 r1 r2.
     n3 IN FDOM s.regs /\ eval_ri_pre s n4 /\ eval_ri_pre s n5 /\
     (eval_ri s n5 <> 0w ==> eval_ri s n5 = 1w) /\ n1 <> n2 /\
     (single_sub_word (s.regs ' n3) (eval_ri s n4) (eval_ri s n5) = (r1,r2)) ==>
     Eval r s (Sub n1 n2 n3 n4 n5)
      (INR (reg_write n1 (SOME r1) (reg_write n2 (SOME r2) s)))) /\
  (!r s n1 n2 n3 n4.
     n3 IN FDOM s.regs /\ n4 IN FDOM s.regs /\ n1 <> n2 ==>
     Eval r s (Mul n1 n2 n3 n4)
      (INR (reg_write n1 (SOME (FST (single_mul (s.regs ' n3) (s.regs ' n4) 0w)))
           (reg_write n2 (SOME (SND (single_mul (s.regs ' n3) (s.regs ' n4) 0w))) s)))) /\
  (!r s n1 n2 n3 n4 n5.
     n3 IN FDOM s.regs /\ n4 IN FDOM s.regs /\ n5 IN FDOM s.regs /\ n1 <> n2 /\
     single_div_pre (s.regs ' n3) (s.regs ' n4) (s.regs ' n5) ==>
     Eval r s (Div n1 n2 n3 n4 n5)
      (INR (reg_write n1 (SOME (FST (single_div (s.regs ' n3) (s.regs ' n4) (s.regs ' n5))))
           (reg_write n2 (SOME (SND (single_div (s.regs ' n3) (s.regs ' n4) (s.regs ' n5)))) s)))) /\
  (!r s1 p vs s2 rec.
     Eval (if rec then SOME p else NONE) (delete_vars vs (dec_clock s1))
       (LoopBody p) (INR s2) /\ s1.clock <> 0 ==>
     Eval r s1 (Loop rec vs p) (INR s2)) /\
  (!s1 save_regs vs p s2 s3.
     Eval (SOME p) (delete_vars vs (dec_clock s1)) (LoopBody p) (INR s2) /\
     copy_vars save_regs s1.regs s2 = SOME s3 /\
     s1.clock <> 0 ==>
     Eval (SOME p) s1 (Rec save_regs vs) (INR s3)) /\
  (!r s1 p s2.
     Eval r s1 p (INR s2) ==>
     Eval r s1 (LoopBody p) (INR s2)) /\
  (!r s1 s2 s3 p.
     Eval r s1 p (INL s2) /\ s2.clock <> 0 /\
     Eval r (dec_clock s2) (LoopBody p) (INR s3) ==>
     Eval r s1 (LoopBody p) (INR s3))
End

val raw_eval_cases = eval_cases;

val eval_cases =
  map (SIMP_CONV (srw_ss()) [Once raw_eval_cases])
    [``Eval rec s1 Skip s2``,
     ``Eval rec s1 Continue s2``,
     ``Eval rec s1 (Delete vs) s2``,
     ``Eval rec s1 (Seq p1 p2) s2``,
     ``Eval rec s1 (Assign n x) s2``,
     ``Eval rec s1 (If c r ri p1 p2) s2``,
     ``Eval rec s1 (Load r i a) s2``,
     ``Eval rec s1 (Store r i) s2``,
     ``Eval rec s1 Swap s2``,
     ``Eval rec s1 (Add r1 r2 r3 r4 r5) s2``,
     ``Eval rec s1 (Sub r1 r2 r3 r4 r5) s2``,
     ``Eval rec s1 (Mul r1 r2 r3 r4) s2``,
     ``Eval rec s1 (Div r1 r2 r3 r4 r5) s2``,
     ``Eval rec s1 (Rec save_regs vs) s2``,
     ``Eval rec s1 (Loop r vs p) s2``,
     ``Eval rec s1 (LoopBody p) s2``] |> LIST_CONJ;

Theorem Eval_NONE_IMP:
   !s1 c s2 p. Eval NONE s1 c s2 ==> Eval (SOME p) s1 c s2
Proof
  qsuff_tac
    `!r s1 c s2. Eval r s1 c s2 ==>
                 Eval r s1 c s2 /\
                !p. r = NONE ==> Eval (SOME p) s1 c s2`
  THEN1 metis_tac []
  \\ ho_match_mp_tac eval_ind \\ rw []
  \\ once_rewrite_tac [eval_cases] \\ fs [] \\ metis_tac []
QED


(* verification of compiler to wordLang *)

Definition array_rel_def:
  array_rel arr v1 v2 v3 m dm frame =
    ?a1 a2 a3 rest1 rest2.
      v1 = SOME (Word a1) /\
      v2 = SOME (Word a2) /\
      v3 = SOME (Word a3) /\
      (word_list a1 (MAP Word (arr In1)) *
       word_list a3 (MAP Word (arr Out)) * rest1) (fun2set (m,dm)) /\
      (word_list a2 (MAP Word (arr In2)) *
       word_list a3 (MAP Word (arr Out)) * rest2) (fun2set (m,dm)) /\
      (word_list a3 (MAP Word (arr Out)) * frame) (fun2set (m,dm))
End

Definition code_subset_def:
  code_subset (n1,cs1) (n2,cs2) <=>
    !n v. ALOOKUP cs1 n = SOME v ==> ALOOKUP cs2 n = SOME v
End

Definition code_rel_def:
  code_rel bits cs code <=>
    !prog n p2.
       ALOOKUP (SND cs) prog = SOME (n,p2) ==>
       ?cs1 l2 i2 cs2.
         compile bits n 2 1 cs1 prog = (p2,l2,i2,cs2) /\
         (?md. lookup n code = SOME (1n,Seq p2 (Return 0 [0]),md)) /\
         code_subset cs2 cs
End

Definition div_code_assum_def:
  div_code_assum (:'a) (:'ffi) (:'c) code =
    !(t1:('a,'c,'ffi) wordSem$state) n l i0 i1 i2 i3 i4 w3 w4 w5 ret_val.
      0 < i0 /\ 0 < i1 /\ 0 < i2 /\ 0 < i3 /\ 0 < i4 /\
      ALL_DISTINCT [i0;i1;i2;i3;i4] /\
      t1.code = code /\ t1.termdep <> 0 /\
      get_var 0 t1 = SOME ret_val /\ single_div_pre w3 w4 w5 ==>
      ?max.
        evaluate
          (DivCode n l i0 i1 i2 i3 i4,
           t1 with locals :=
                insert i2 (Word w3) (insert i3 (Word w4) (insert i4 (Word w5)
                  t1.locals))) =
        (NONE,
          let (w1,w2) = single_div w3 w4 w5 in
            (set_var 0 ret_val o set_var i1 (Word w2) o
             set_var i0 (Word w1) o set_store (Temp 28w) (Word w2)) (t1
            with <| permute := (λn. t1.permute (n + 1)) ;
                    locals := LN;
                    stack_max := max |> ))
End

Overload max_var_name[local] = ``25n``

Definition state_rel_def:
  state_rel s (t:('a,'c,'ffi) wordSem$state) cs t0 frame <=>
    (* clock related *)
    s.clock = t.clock /\
    (* array related *)
    array_rel s.arrays (FLOOKUP t.store TempIn1)
                       (FLOOKUP t.store TempIn2)
                       (FLOOKUP t.store TempOut) t.memory t.mdomain frame /\
    (* regs related *)
    (!a v.
       FLOOKUP s.regs a = SOME v ==>
       a < 25 /\
       FLOOKUP t.store (Temp (n2w a)) = SOME (Word v)) /\
    (* code assumption *)
    code_rel (dimindex(:'a)) cs t.code /\
    div_code_assum (:'a) (:'ffi) (:'c) t.code /\
    t.termdep <> 0 /\
    (* rest same as original *)
    t0.gc_fun = t.gc_fun /\
    t0.handler = t.handler /\
    t0.termdep = t.termdep /\
    t0.code = t.code /\
    t0.be = t.be /\
    t0.heap_grow = t.heap_grow /\
    t.mdomain = t0.mdomain /\
    t.malloc_arena = t0.malloc_arena /\
    t.malloc_state = t0.malloc_state /\
    t0.ffi = t.ffi /\
    t0.compile = t.compile /\
    t0.compile_oracle = t.compile_oracle /\
    t0.code_buffer = t.code_buffer /\
    t0.data_buffer = t.data_buffer /\
    (* t0.locals_size = t.locals_size /\
    t0.stack_max = t.stack_max /\ *)
    t0.stack_limit = t.stack_limit /\
    t0.stack_size = t.stack_size  /\
    FLOOKUP t.store TempOut = FLOOKUP t0.store TempOut /\
    (!n. (!r. n <> Temp r) ==> FLOOKUP t.store n = FLOOKUP t0.store n)
End

Theorem state_rel_delete_vars[local]:
    s1.arrays = s2.arrays /\ s1.clock = s2.clock /\
    s2.regs SUBMAP s1.regs ==>
    state_rel s1 t1 cs t0 frame ==>
    state_rel s2 t1 cs t0 frame
Proof
  fs [state_rel_def] \\ rw []
  \\ fs [SUBMAP_DEF,FLOOKUP_DEF]
  \\ metis_tac []
QED

Theorem state_rel_delete_vars[local]:
    !vs. state_rel s1 t1 cs t0 frame ==>
         state_rel (delete_vars vs s1) t1 cs t0 frame
Proof
  strip_tac
  \\ match_mp_tac state_rel_delete_vars
  \\ Induct_on `vs` \\ fs [delete_vars_def,reg_write_def]
  \\ fs [SUBMAP_DEF,FDOM_DOMSUB,DOMSUB_FAPPLY_THM]
QED

Definition exp_ok_def:
  (exp_ok (Const _) <=> T) /\
  (exp_ok (Var i) <=> i < max_var_name) /\
  (exp_ok (Op _ [x;y]) <=> exp_ok x /\ exp_ok y) /\
  (exp_ok (Shift sh e n) <=> exp_ok e) /\
  (exp_ok _ <=> F)
End

Definition syntax_ok_aux_def:
  syntax_ok_aux (Loop r vs body) = syntax_ok_aux body /\
  syntax_ok_aux (LoopBody body) = F /\
  (syntax_ok_aux (Seq p1 p2) <=> syntax_ok_aux p1 /\ syntax_ok_aux p2) /\
  (syntax_ok_aux (Assign t1 e) <=> t1 < max_var_name /\ exp_ok e) /\
  (syntax_ok_aux (Load t1 t2 _) <=> t1 < max_var_name /\ t2 < max_var_name) /\
  (syntax_ok_aux (Store t1 t2) <=> t1 < max_var_name /\ t2 < max_var_name) /\
  (syntax_ok_aux (If t1 t2 t3 p1 p2) <=>
     t2 < max_var_name /\ (!r. t3 = Reg r ==> r < max_var_name) /\
     syntax_ok_aux p1 /\ syntax_ok_aux p2) /\
  (syntax_ok_aux (Add n1 n2 n3 n4 n5) <=>
     n1 < max_var_name /\ n2 < max_var_name /\ n3 < max_var_name /\
     (!r. n4 = Reg r ==> r < max_var_name) /\
     (!r. n5 = Reg r ==> r < max_var_name)) /\
  (syntax_ok_aux (Sub n1 n2 n3 n4 n5) <=>
     n1 < max_var_name /\ n2 < max_var_name /\ n3 < max_var_name /\
     (!r. n4 = Reg r ==> r < max_var_name) /\
     (!r. n5 = Reg r ==> r < max_var_name)) /\
  (syntax_ok_aux (Mul n1 n2 n3 n4) <=>
     n1 < max_var_name /\ n2 < max_var_name /\
     n3 < max_var_name /\ n4 < max_var_name) /\
  (syntax_ok_aux (Div n1 n2 n3 n4 n5) <=>
     n1 < max_var_name /\ n2 < max_var_name /\
     n3 < max_var_name /\ n4 < max_var_name /\ n5 < max_var_name) /\
  (syntax_ok_aux (Rec save_regs _) <=>
     EVERY (\n. n < max_var_name) save_regs /\ ALL_DISTINCT save_regs) /\
  syntax_ok_aux _ = T
End

Definition syntax_ok_def:
  syntax_ok (LoopBody body) = syntax_ok_aux body /\
  syntax_ok p = syntax_ok_aux p
End

Theorem evaluate_Seq_Seq:
   !p1 p2 p3 t1.
      wordSem$evaluate (Seq p1 (Seq p2 p3),t1) = evaluate (Seq (Seq p1 p2) p3,t1)
Proof
  Induct
  \\ fs [evaluate_def] \\ rw []
  \\ every_case_tac \\ fs []
  \\ pairarg_tac \\ fs []
  \\ rw []
QED

Theorem env_to_list_insert_0_LN[local]:
    env_to_list (insert 0 ret_val LN) p = ([0,ret_val],(\n. p (n+1)))
Proof
  fs [env_to_list_def,toAList_def,Once insert_def,foldi_def]
  \\ fs [sort_def,
         mergesortTheory.mergesort_tail_def,
         Once $ mergesortTheory.mergesortN_tail_def
        ]
  \\ fs [list_rearrange_def] \\ rw []
  \\ fs [BIJ_DEF,EVAL ``count 1``,INJ_DEF,SURJ_DEF]
QED

Theorem code_subset_refl[local]:
    !c1. code_subset c1 c1
Proof
  fs [code_subset_def,FORALL_PROD]
QED

Theorem code_subset_trans[local]:
    !c1 c2 c3. code_subset c1 c2 /\ code_subset c2 c3 ==> code_subset c1 c3
Proof
  fs [code_subset_def,FORALL_PROD]
QED

Theorem compile_IMP_code_subset[local]:
    !prog bits n l i cs p1 l1 i1 cs1.
      compile bits n l i cs prog = (p1,l1,i1,cs1) ==> code_subset cs cs1 /\ i <= i1
Proof
  Induct
  \\ TRY (fs [compile_def,code_subset_refl] \\ NO_TAC)
  \\ fs [compile_def]
  \\ rw []
  \\ rpt (pairarg_tac \\ fs [] \\ rw [])
  \\ res_tac
  \\ imp_res_tac code_subset_trans
  \\ every_case_tac \\ fs [code_subset_refl]
  \\ pairarg_tac \\ fs []
  \\ Cases_on `cs`
  \\ fs [has_compiled_def]
  \\ every_case_tac \\ fs []
  \\ res_tac \\ fs [code_acc_next_def] \\ rveq
  \\ Cases_on `cs'` \\ fs [code_subset_def,install_def]
  \\ rw [] \\ fs []
QED

Theorem has_compiled_lemma[local]:
    state_rel s1 (t1:('a,'c,'ffi) wordSem$state) cs2 t0 frame ∧
    has_compiled p cs = INL x /\ code_subset cs cs2 ==>
    ?cs0 p1 l1 i1 cs' cs1.
      compile (dimindex(:'a)) x 2 1 cs' p = (p1,l1,i1,cs1) /\ code_subset cs1 cs2 /\
      (?md. lookup x t1.code = SOME (1,Seq p1 (Return 0 [0]),md))
Proof
  Cases_on `cs`
  \\ Cases_on `cs2`
  \\ fs [state_rel_def,code_rel_def,has_compiled_def]
  \\ rw []
  \\ rename1 `code_subset (q1,r1) (q2,r2)`
  \\ Cases_on `ALOOKUP r1 p` \\ fs []
  \\ every_case_tac \\ fs [] \\ rveq
  \\ fs [code_subset_def]
  \\ res_tac \\ res_tac
  \\ asm_exists_tac \\ fs []
QED

Theorem state_rel_IN_FDOM[local]:
    state_rel s1 t1 cs2 t0 frame /\ r ∈ FDOM s1.regs ==>
    Temp (n2w r) ∈ FDOM t1.store /\
    t1.store ' (Temp (n2w r)) = Word (s1.regs ' r)
Proof
  fs [state_rel_def] \\ rw [] \\ fs [FLOOKUP_DEF]
QED


Theorem compile_exp_thm[local]:
  state_rel (s1:α state) t1 cs2 t0 frame /\ eval_exp_pre s1 x /\ good_dimindex (:α) ==>
  word_exp t1 (compile_exp x) = SOME (Word (eval_exp s1 x))
Proof
  completeInduct_on `wordLang$exp_size x`
  \\ rw [] \\ fs [PULL_FORALL]
  \\ Cases_on `x`
  \\ fs [word_exp_def,eval_exp_def,eval_exp_pre_def,compile_exp_def]
  THEN1 (imp_res_tac state_rel_IN_FDOM \\ fs [get_store_def,FLOOKUP_DEF])
  THEN1
   (Cases_on `l` \\ fs [eval_exp_pre_def]
    \\ Cases_on `t` \\ fs [eval_exp_pre_def]
    \\ Cases_on `t'` \\ fs [eval_exp_pre_def]
    \\ fs [word_exp_def,eval_exp_def,eval_exp_pre_def,compile_exp_def]
    \\ fs [exp_size_def]
    \\ qabbrev_tac `l = binop_size b + (exp_size h + (exp_size h' + 3))`
    \\ `exp_size h < l /\ exp_size h' < l` by
         (unabbrev_all_tac \\ decide_tac)
    \\ fs [the_words_def]
    \\ Cases_on `b` \\ fs [word_op_def,eval_exp_def])
  \\ simp [word_sh_def]
  \\ CASE_TAC
  \\ fs [eval_exp_def, good_dimindex_def]
QED

Theorem evaluate_SeqTemp[local]:
    evaluate (SeqTemp i r p,t) =
    if Temp (n2w r) IN FDOM t.store then
       evaluate (p,set_var i (t.store ' (Temp (n2w r))) t)
    else evaluate (SeqTemp i r p,t)
Proof
  rw [] \\ fs [SeqTemp_def,evaluate_def,word_exp_def,get_store_def,FLOOKUP_DEF]
QED

Theorem evaluate_SeqTempImm[local]:
    evaluate (SeqTempImm i ri p,t) =
    if !r. ri = Reg r ==> Temp (n2w r) IN FDOM t.store then
       evaluate (p,set_var i (case ri of Imm w => Word (i2w w)
                              | Reg r => t.store ' (Temp (n2w r))) t)
    else evaluate (SeqTempImm i ri p,t)
Proof
  Cases_on `ri` \\ fs [SeqTempImm_def]
  \\ once_rewrite_tac [evaluate_SeqTemp]
  \\ fs [] \\ rw [] \\ fs []
  \\ fs [SeqTemp_def,evaluate_def,word_exp_def,FLOOKUP_DEF]
QED

Theorem i2w_not[local]:
  i2w (-i - 1) = ~(i2w i:'a word)
Proof
  `-i - 1 = -1 * i + -1` by intLib.ARITH_TAC
  \\ pop_assum SUBST1_TAC
  \\ simp [GSYM integer_wordTheory.word_i2w_add,
           GSYM integer_wordTheory.word_i2w_mul,
           integer_wordTheory.i2w_minus_1,WORD_NEG_LMUL,WORD_NOT,word_sub_def]
QED

Theorem evaluate_SeqTempImmNot[local]:
    evaluate (SeqTempImmNot i ri p,t) =
    if !r. ri = Reg r ==> Temp (n2w r) IN FDOM t.store /\
                          ?w. t.store ' (Temp (n2w r)) = Word w then
       evaluate (p,set_var i (case ri of Imm w => Word (~(i2w w))
                              | Reg r => case t.store ' (Temp (n2w r)) of
                                         | Word w => Word (~w)) t)
    else evaluate (SeqTempImmNot i ri p,t)
Proof
  Cases_on `ri` \\ fs [SeqTempImmNot_def]
  \\ fs [SeqTemp_def,evaluate_def,word_exp_def,get_store_def,FLOOKUP_DEF]
  \\ rw [] \\ fs [set_var_def,get_var_def,the_words_def,word_op_def]
  \\ fs [insert_shadow,integer_wordTheory.i2w_minus_1,i2w_not]
QED

Theorem LESS_LENGTH_IMP_APPEND[local]:
    !xs n. n < LENGTH xs ==>
           ?ys z zs. xs = ys ++ z::zs /\ LENGTH ys = n
Proof
  Induct \\ fs [] \\ Cases_on `n` \\ fs [LENGTH_NIL]
  \\ rw [] \\ res_tac \\ fs [] \\ qexists_tac `h::ys` \\ fs []
QED

Theorem word_list_APPEND:
   !xs ys a. word_list a (xs ++ ys) =
              word_list a xs * word_list (a + n2w (LENGTH xs) * bytes_in_word) ys
Proof
  Induct \\ full_simp_tac(srw_ss())[word_list_def,SEP_CLAUSES,STAR_ASSOC,ADD1,
                GSYM word_add_n2w,WORD_LEFT_ADD_DISTRIB]
QED

Theorem shift_eq_bytes_in_word[local]:
    good_dimindex (:α) ==>
    (w << (shift (dimindex (:α)) MOD dimword (:α)) = w * bytes_in_word:α word)
Proof
  fs [shift_def,good_dimindex_def] \\ rw []
  \\ fs [WORD_MUL_LSL,bytes_in_word_def,dimword_def]
QED

Theorem b2w_if[local]:
    b2w b = if b then 1w else 0w
Proof
  Cases_on `b` \\ EVAL_TAC
QED

Theorem b2n_if[local]:
    b2n b = if ~b then 0 else 1
Proof
  Cases_on `b` \\ EVAL_TAC
QED
(*Is this worth the hassle*)
Definition list_update_def:
  list_update [] ys t = t /\
  list_update (x::xs) (y::ys) t = insert x y (list_update xs ys t) /\
  list_update (x::xs) [] t = insert x ARB (list_update xs [] t)
End

Theorem list_update_alist_insert:
  !xs ys t.
  LENGTH xs = LENGTH ys ==>
  list_update xs ys t = alist_insert xs ys t
Proof
  recInduct list_update_ind >>
  fs[list_update_def,alist_insert_def]
QED

Theorem evaluate_LoadRegs[local]:
    !save_regs vals t1.
      state_rel s1 t1 cs2 t0 frame /\
      EVERY (λn. n < max_var_name) save_regs /\ ALL_DISTINCT save_regs /\
      EVERY2 (\n v. FLOOKUP s1.regs n = SOME v) save_regs vals ==>
      evaluate (LoadRegs save_regs p, t1) =
      evaluate (p, t1 with locals :=
           list_update (MAP (\n. n+2) save_regs) (MAP Word vals) t1.locals)
Proof
  Induct \\ fs [LoadRegs_def,list_update_def]
  \\ rw [] \\ fs [evaluate_def]
  \\ qpat_assum `state_rel _ _ _ _ _` (mp_tac o REWRITE_RULE [state_rel_def])
  \\ strip_tac
  \\ first_x_assum drule \\ strip_tac \\ fs []
  \\ `state_rel s1 (set_var (h + 2) (Word v) t1) cs2 t0 frame` by
        fs [state_rel_def,set_var_def]
  \\ first_x_assum drule
  \\ disch_then drule
  \\ fs [get_store_def] \\ rw [] \\ AP_TERM_TAC \\ fs []
  \\ fs [set_var_def,list_update_def]
  \\ rpt (AP_THM_TAC ORELSE AP_TERM_TAC) \\ fs []
  \\ imp_res_tac LIST_REL_LENGTH \\ pop_assum mp_tac
  \\ qpat_x_assum `¬MEM h save_regs` mp_tac
  \\ qpat_x_assum `EVERY _ _` mp_tac
  \\ qpat_x_assum `_ < _:num` mp_tac
  \\ rpt (pop_assum kall_tac)
  \\ qspec_tac (`ys`,`ys`)
  \\ qspec_tac (`save_regs`,`xs`)
  \\ Induct \\ Cases_on `ys` \\ fs [list_update_def]
  \\ simp [Once insert_insert]
QED

Theorem domain_list_update[local]:
    ∀xs ys x t. x ∈ domain (list_update xs ys t) ⇔ MEM x xs ∨ x ∈ domain t
Proof
  Induct \\ Cases_on `ys` \\ fs [list_update_def] \\ metis_tac []
QED

Definition list_store_def:
  list_store [] ys s = s /\
  list_store (x::xs) ys s = (list_store xs (TL ys) s) |+ (Temp (n2w x),HD ys)
End

Theorem list_store_FUPDATE[local]:
    !save_regs st ys.
      ¬MEM h save_regs /\ h < max_var_name /\
      EVERY (λn. n < max_var_name) save_regs ==>
      list_store save_regs ys (st |+ (Temp (n2w h),Word v)) =
      list_store save_regs ys st |+ (Temp (n2w h),Word v)
Proof
  Induct \\ fs [list_store_def] \\ rpt strip_tac
  \\ match_mp_tac FUPDATE_COMMUTES \\ fs [] \\ metis_tac []
QED

Theorem evaluate_SaveRegs[local]:
    !save_regs t7 vals.
      LIST_REL (λn v. lookup (n + 2) t7.locals = SOME (Word v)) save_regs vals /\
      ALL_DISTINCT save_regs /\ EVERY (\n. n < max_var_name) save_regs ==>
      evaluate (SaveRegs save_regs,t7) =
        (NONE,t7 with store := list_store save_regs (MAP Word vals) t7.store)
Proof
  Induct \\ fs [list_store_def,SaveRegs_def]
  THEN1 (simp [Once evaluate_def,wordSemTheory.state_component_equality])
  \\ fs [PULL_EXISTS]
  \\ fs [evaluate_def,word_exp_def,get_var_def]
  \\ rpt strip_tac \\ fs []
  \\ qmatch_goalsub_abbrev_tac `evaluate (_,t99)`
  \\ first_x_assum (qspecl_then [`t99`,`ys`] mp_tac)
  \\ impl_tac THEN1 (unabbrev_all_tac \\ fs [])
  \\ fs [] \\ unabbrev_all_tac \\ fs []
  \\ fs [wordSemTheory.state_component_equality]
  \\ rpt strip_tac \\ fs[set_store_def]
  \\ match_mp_tac list_store_FUPDATE \\ fs []
QED

Theorem FLOOKUP_list_store_ignore[local]:
    !save_regs vals st.
    EVERY (λn. n < max_var_name) save_regs ==>
    FLOOKUP (list_store save_regs vals st) TempIn1 = FLOOKUP st TempIn1 /\
    FLOOKUP (list_store save_regs vals st) TempIn2 = FLOOKUP st TempIn2 /\
    FLOOKUP (list_store save_regs vals st) TempOut = FLOOKUP st TempOut /\
    !n. (!r. n <> Temp r) ==>
        FLOOKUP (list_store save_regs vals st) n = FLOOKUP st n
Proof
  Induct \\ Cases_on `vals`
  \\ fs [list_store_def,FLOOKUP_UPDATE,
         TempIn1_def,TempIn2_def,TempOut_def]
QED

Theorem copy_vars_const[local]:
    !save_regs s2 s3.
      copy_vars save_regs s1.regs s2 = SOME s3 ==>
      s3.clock = s2.clock /\ s3.arrays = s2.arrays
Proof
  Induct \\ fs [copy_vars_def] \\ rpt strip_tac \\ FULL_CASE_TAC \\ fs []
  \\ res_tac \\ fs [reg_write_def]
QED

Theorem lookup_list_update_ADD_2[local]:
    !save_regs ws.
      lookup 0 (list_update (MAP (λn. n + 2) save_regs) ws l) = lookup 0 l
Proof
  Induct \\ Cases_on `ws` \\ fs [list_update_def,lookup_insert]
QED

Theorem copy_vars_ignore[local]:
    !save_regs regs s2 s3.
      copy_vars save_regs regs s2 = SOME s3 /\
      ~MEM a save_regs /\ a < max_var_name /\
      EVERY (λn. n < max_var_name) save_regs ==>
      s3.regs ' a = s2.regs ' a
Proof
  Induct \\ fs [copy_vars_def] \\ rpt strip_tac \\ FULL_CASE_TAC \\ fs []
  \\ res_tac \\ rfs [reg_write_def,FAPPLY_FUPDATE_THM]
QED

Theorem copy_vars_IMP[local]:
    !save_regs s2 s3.
      copy_vars save_regs s1.regs s2 = SOME s3 ==>
      ?vals. EVERY2 (\n v. FLOOKUP s1.regs n = SOME v) save_regs vals
Proof
  Induct \\ fs [copy_vars_def] \\ rw [] \\ FULL_CASE_TAC
  \\ fs [] \\ res_tac \\ metis_tac []
QED

Theorem LIST_REL_lemma[local]:
    !xs ys.
      (!x y. MEM x xs /\ MEM y ys ==> P x y ==> Q x y) ==>
      LIST_REL P xs ys ==>
      LIST_REL Q xs ys
Proof
  Induct \\ fs [] \\ rpt strip_tac \\ rveq \\ fs []
QED

fun uncurry_case_rand x = x
                         |> TypeBase.case_rand_of
                         |> ISPEC ``(UNCURRY (A:'uniquea -> 'uniqueb -> 'uniquec))``
                         |> GEN ``(A:'uniquea -> 'uniqueb -> 'uniquec)``;

Theorem compile_thm:
   !rec s1 prog s2.
      Eval rec s1 prog s2 ==>
      !n l i cs p1 l1 i1 cs1 cs2 t1 (ret_val:'a word_loc) p9.
        compile (dimindex(:'a)) n l i cs prog = (p1,l1,i1,cs1) /\
        state_rel s1 t1 cs2 t0 frame /\ 0 < i /\
        syntax_ok prog /\ code_subset cs1 cs2 /\
        (!body. rec = SOME body ==>
                ?l i cs p1 l1 i1 cs1.
                  compile (dimindex(:'a)) n l i cs body = (p1,l1,i1,cs1) /\
                  0 < i ∧ syntax_ok_aux body ∧ code_subset cs1 cs2 /\
                  (?md. lookup n t1.code = SOME (1,Seq p1 (Return 0 [0]),md))) /\
        (!body. prog = LoopBody body ==>
                p9 = Return 0 [0] /\
                (?md. lookup n t1.code = SOME (1,Seq p1 (Return 0 [0]),md))) /\
        get_var 0 t1 = SOME ret_val /\ good_dimindex (:'a) ==>
        ?t2 res.
          (evaluate (Seq p1 p9,t1) = res) /\
          case s2 of
          | INR s => res = evaluate (p9,t2) /\
                     0 < i1 /\
                     t2.stack = t1.stack /\
                     get_var 0 t2 = SOME ret_val /\
                     state_rel s t2 cs2 t0 frame /\ t2.code = t1.code
          | INL s => res = evaluate (Call NONE (SOME n) [0] NONE,t2) /\
                     0 < i1 /\
                     t2.stack = t1.stack /\
                     get_var 0 t2 = SOME ret_val /\
                     state_rel s t2 cs2 t0 frame /\ t2.code = t1.code
Proof
  ho_match_mp_tac eval_ind \\ rpt strip_tac
  THEN1 (* Skip *)
    (fs [compile_def] \\ rveq \\ fs [evaluate_def]
     \\ (irule_at (Pos hd) EQ_REFL) \\ fs[])
  THEN1 (* Continue *)
    (fs [compile_def] \\ rveq \\ fs [evaluate_def, bad_fun_return_def]
     \\ fs $ map uncurry_case_rand [``:'a option``,``:bool``,``:'a # 'b``]
     \\ qexists_tac `t1` \\ fs []
     \\ rpt (TOP_CASE_TAC \\ fs [])
     \\ Cases_on `q` \\ fs [] \\ Cases_on `x` \\ fs [bad_fun_return_def])
  THEN1 (* Delete *)
    (fs [compile_def] \\ rveq \\ fs [evaluate_def]
     \\ (irule_at (Pos hd) EQ_REFL) \\ fs [state_rel_delete_vars])
  THEN1 (* Assign *)
    (fs [compile_def] \\ rveq \\ fs [evaluate_def]
     \\ fs $ map uncurry_case_rand [``:'a option``,``:bool``]
     (*contextual simplifier fails due to types*)
     \\ drule_all compile_exp_thm \\ fs [] \\ strip_tac
     \\ fs [word_exp_def,get_var_def,set_var_def]
     \\ (irule_at (Pos hd) EQ_REFL) \\ fs[]
     \\ fs[set_store_def]
     \\ fs [get_var_def,lookup_insert]
     \\ fs [state_rel_def]
     \\ fs [reg_write_def,FLOOKUP_UPDATE]
     \\ fs [syntax_ok_def,syntax_ok_aux_def]
     \\ fs [TempIn1_def,TempIn2_def,TempOut_def]
     \\ rw[] \\ res_tac \\ fs[])
  THEN1 (* Seq *)
    (fs [compile_def,UNCURRY_EQ] \\ rveq
     \\ rename1 `(Seq (Seq p1' p2') _)`
     \\ `syntax_ok prog /\ !b. prog <> LoopBody b` by
          (Cases_on `prog` \\ fs [syntax_ok_def,syntax_ok_aux_def] \\ NO_TAC)
     \\ `syntax_ok prog' /\ !b. prog' <> LoopBody b` by
          (Cases_on `prog'` \\ fs [syntax_ok_def,syntax_ok_aux_def] \\ NO_TAC)
     \\ fs [GSYM evaluate_Seq_Seq]
     \\ qpat_x_assum `!x. _` drule
     \\ qpat_x_assum `!x. _` drule
     \\ `code_subset cs' cs2` by metis_tac [code_subset_trans,compile_IMP_code_subset]
     \\ disch_then drule \\ fs[]
     \\ fs[] \\ disch_then (qspec_then `Seq p2' p9` assume_tac) \\ fs[]
     \\ fs[] \\ disch_then drule \\ fs[])
  THEN1 (* If *)
    (fs [compile_def]
     \\ `syntax_ok p1 /\ !b. p1 <> LoopBody b` by
          (Cases_on `p1` \\ fs [syntax_ok_def,syntax_ok_aux_def] \\ NO_TAC)
     \\ `syntax_ok p2 /\ !b. p2 <> LoopBody b` by
          (Cases_on `p2` \\ fs [syntax_ok_def,syntax_ok_aux_def] \\ NO_TAC)
    \\ Cases_on `ri` \\ fs [eval_ri_pre_def,eval_exp_pre_def]
     \\ rpt (pairarg_tac \\ fs [] \\ rveq)
     \\ simp [evaluate_def]
     \\ once_rewrite_tac [evaluate_SeqTemp] \\ fs []
     \\ once_rewrite_tac [evaluate_SeqTemp] \\ fs []
     \\ fs [set_var_def]
     \\ drule (GEN_ALL state_rel_IN_FDOM) \\ strip_tac \\ fs []
     \\ fs [evaluate_def,get_var_def,lookup_insert,get_var_imm_def]
     \\ IF_CASES_TAC \\ fs [eval_ri_def,eval_exp_def]
     \\ Q.MATCH_GOALSUB_ABBREV_TAC `wordSem$evaluate (_,t5)`
     \\ qpat_assum `!v1 v2. _` drule
     \\ `state_rel s1 t5 cs2 t0 frame` by
          (unabbrev_all_tac \\ fs [state_rel_def] \\ fs [] \\ NO_TAC)
     \\ disch_then drule
     \\ imp_res_tac compile_IMP_code_subset
     \\ imp_res_tac code_subset_trans
     \\ `lookup 0 t5.locals = SOME ret_val` by
          (unabbrev_all_tac \\ fs [lookup_insert] \\ NO_TAC)
     \\ `t5.code = t1.code` by fs [Abbr `t5`]
     \\ fs []
     \\ disch_then (qspec_then `p9` mp_tac)
     \\ strip_tac \\ fs []
     \\ Cases_on `s2 ` \\ fs []
     \\ qexists_tac `t2` \\ fs []
     \\ unabbrev_all_tac \\ fs [])
  THEN1 (* Load *)
   (fs [compile_def] \\ rveq \\ fs [FLOOKUP_DEF]
    \\ drule_all state_rel_IN_FDOM
    \\ qpat_assum `state_rel s1 t1 cs2 t0 frame`
         (fn th => assume_tac (REWRITE_RULE [state_rel_def] th))
    \\ fs [SeqIndex_def,evaluate_def,array_rel_def]
    \\ Cases_on `a`
    \\ fs [word_exp_def,get_store_def,FLOOKUP_DEF,word_sh_def]
    \\ `shift (dimindex (:α)) MOD dimword (:α) < dimindex (:α)` by
          (fs [good_dimindex_def,shift_def,dimword_def])
    \\ fs [the_words_def,word_op_def,get_var_def,set_var_def,lookup_insert,
           mem_load_def]
    \\ imp_res_tac LESS_LENGTH_IMP_APPEND
    \\ fs [word_list_def,word_list_APPEND,shift_eq_bytes_in_word]
    \\ SEP_R_TAC \\ fs []
    \\ pop_assum (fn th => fs [GSYM th])
    \\ full_simp_tac std_ss [EL_LENGTH_APPEND,NULL_DEF,GSYM APPEND_ASSOC,APPEND,HD]
    \\ qmatch_goalsub_abbrev_tac `evaluate (p9, s4)`
    \\ qexists_tac `s4` \\ fs []
    \\ unabbrev_all_tac \\ fs [set_store_def,get_var_def,lookup_insert]
    \\ fs [state_rel_def,reg_write_def,FLOOKUP_UPDATE]
    \\ res_tac \\ fs [TempIn1_def,TempIn2_def,TempOut_def]
    \\ fs [syntax_ok_def,syntax_ok_aux_def]
    \\ strip_tac \\ Cases_on `r = a` \\ fs []
    \\ rpt strip_tac \\ fs [FLOOKUP_DEF]
    \\ res_tac \\ fs[])
  THEN1 (* Store *)
   (fs [compile_def] \\ rveq \\ fs [FLOOKUP_DEF]
    \\ imp_res_tac state_rel_IN_FDOM
    \\ qpat_assum `state_rel s1 t1 cs2 t0 frame`
         (fn th => assume_tac (REWRITE_RULE [state_rel_def] th))
    \\ fs [SeqIndex_def,evaluate_def,array_rel_def]
    \\ once_rewrite_tac [evaluate_SeqTemp] \\ fs [evaluate_def]
    \\ fs [word_exp_def,get_store_def,FLOOKUP_DEF,word_sh_def,set_var_def]
    \\ `shift (dimindex (:α)) MOD dimword (:α) < dimindex (:α)` by
          (fs [good_dimindex_def,shift_def,dimword_def])
    \\ fs [the_words_def,word_op_def,set_var_def,lookup_insert,get_var_def,
           mem_store_def]
    \\ imp_res_tac LESS_LENGTH_IMP_APPEND
    \\ fs [word_list_def,word_list_APPEND,shift_eq_bytes_in_word,SEP_CLAUSES]
    \\ SEP_R_TAC \\ fs []
    \\ pop_assum (fn th => fs [GSYM th] THEN assume_tac th)
    \\ fs [lupdate_append2]
    \\ Q.MATCH_GOALSUB_ABBREV_TAC `(p9,t5)`
    \\ qexists_tac `t5` \\ fs []
    \\ unabbrev_all_tac \\ fs [get_var_def,lookup_insert]
    \\ fs [state_rel_def,array_write_def,FLOOKUP_UPDATE]
    \\ simp [array_rel_def]
    \\ fs [APPLY_UPDATE_THM,word_list_APPEND,word_list_def]
    \\ fs [SEP_CLAUSES]
    \\ fs [FLOOKUP_DEF]
    \\ qexists_tac `rest1`
    \\ qexists_tac `rest2`
    \\ rpt strip_tac
    \\ qabbrev_tac `m = t1.memory`
    \\ qabbrev_tac `dm = t1.mdomain`
    \\ SEP_WRITE_TAC)
  THEN1 (* Swap *)
   (fs [compile_def] \\ rveq
    \\ fs [evaluate_def,word_exp_def,state_rel_def,array_rel_def,array_write_def,
           TempIn1_def,TempIn2_def,TempOut_def,set_var_def,get_store_def,set_store_def,
           FLOOKUP_UPDATE,APPLY_UPDATE_THM,get_var_def,lookup_insert]
    \\ Q.MATCH_GOALSUB_ABBREV_TAC `(p9,t5)`
    \\ qexists_tac `t5` \\ unabbrev_all_tac \\ fs []
    \\ fs [evaluate_def,word_exp_def,state_rel_def,array_rel_def,array_write_def,
           TempIn1_def,TempIn2_def,TempOut_def,set_var_def,get_store_def,set_store_def,
           FLOOKUP_UPDATE,APPLY_UPDATE_THM,get_var_def,lookup_insert]
    \\ rpt strip_tac
    \\ res_tac \\ fs []
    \\ rpt (asm_exists_tac \\ fs []))
  THEN1 (* Add *)
   (fs [compile_def] \\ rveq
    \\ fs [evaluate_def]
    \\ imp_res_tac state_rel_IN_FDOM
    \\ once_rewrite_tac [evaluate_SeqTempImm]
    \\ reverse IF_CASES_TAC THEN1
     (fs [] \\ rveq \\ fs []
      \\ fs [eval_ri_pre_def,eval_exp_pre_def]
      \\ imp_res_tac state_rel_IN_FDOM)
    \\ fs [set_var_def]
    \\ once_rewrite_tac [evaluate_SeqTempImm]
    \\ reverse IF_CASES_TAC THEN1
     (fs [] \\ rveq \\ fs []
      \\ fs [eval_ri_pre_def,eval_exp_pre_def]
      \\ imp_res_tac state_rel_IN_FDOM)
    \\ fs [set_var_def]
    \\ once_rewrite_tac [evaluate_SeqTemp] \\ fs [set_var_def]
    \\ fs [evaluate_def,inst_def,get_vars_def,get_var_def,lookup_insert,
           set_var_def,word_exp_def,set_store_def]
    \\ Cases_on `n4` \\ fs []
    \\ Cases_on `n5` \\ fs []
    \\ fs [eval_ri_pre_def,eval_exp_pre_def]
    \\ imp_res_tac state_rel_IN_FDOM
    \\ fs [lookup_insert, word_add_carry_def]
    \\ Q.MATCH_GOALSUB_ABBREV_TAC `(p9,t5)`
    \\ qexists_tac `t5` \\ unabbrev_all_tac \\ fs []
    \\ fs [lookup_insert]
    \\ fs [evaluate_def,word_exp_def,state_rel_def,reg_write_def,
           TempIn1_def,TempIn2_def,TempOut_def,set_var_def,set_store_def,
           FLOOKUP_UPDATE,APPLY_UPDATE_THM,get_var_def,lookup_insert]
    \\ fs [FLOOKUP_DEF]
    \\ res_tac \\ fs [syntax_ok_def,syntax_ok_aux_def]
    \\ strip_tac
    \\ fs [single_add_word_def,multiwordTheory.single_add_def] \\ rveq
    \\ fs [b2w_if,eval_ri_def,eval_exp_def,b2n_if]
    \\ fs [GSYM word_add_n2w]
    \\ rpt (IF_CASES_TAC \\ fs [])
    \\ rpt strip_tac \\ res_tac \\ fs [])
  THEN1 (* Sub *)
   (fs [compile_def] \\ rveq
    \\ fs [evaluate_def]
    \\ imp_res_tac state_rel_IN_FDOM
    \\ once_rewrite_tac [evaluate_SeqTempImm]
    \\ reverse IF_CASES_TAC THEN1
     (fs [] \\ rveq \\ fs []
      \\ fs [eval_ri_pre_def,eval_exp_pre_def]
      \\ imp_res_tac state_rel_IN_FDOM)
    \\ fs [set_var_def]
    \\ once_rewrite_tac [evaluate_SeqTempImmNot]
    \\ reverse IF_CASES_TAC THEN1
     (sg `F` \\ pop_assum mp_tac \\ fs []
      \\ Cases_on `n4` \\ fs []
      \\ fs [eval_ri_pre_def,eval_exp_pre_def]
      \\ imp_res_tac state_rel_IN_FDOM \\ fs [])
    \\ fs [set_var_def]
    \\ once_rewrite_tac [evaluate_SeqTemp] \\ fs [set_var_def]
    \\ fs [evaluate_def,inst_def,get_vars_def,get_var_def,lookup_insert,
           set_var_def,word_exp_def,set_store_def]
    \\ Cases_on `n4` \\ fs []
    \\ Cases_on `n5` \\ fs []
    \\ fs [eval_ri_pre_def,eval_exp_pre_def]
    \\ imp_res_tac state_rel_IN_FDOM
    \\ fs [lookup_insert, word_add_carry_def]
    \\ Q.MATCH_GOALSUB_ABBREV_TAC `(p9,t5)`
    \\ qexists_tac `t5` \\ unabbrev_all_tac \\ fs []
    \\ fs [lookup_insert]
    \\ fs [evaluate_def,word_exp_def,state_rel_def,reg_write_def,
           TempIn1_def,TempIn2_def,TempOut_def,set_var_def,set_store_def,
           FLOOKUP_UPDATE,APPLY_UPDATE_THM,get_var_def,lookup_insert]
    \\ fs [FLOOKUP_DEF]
    \\ res_tac \\ fs [syntax_ok_def,syntax_ok_aux_def]
    \\ strip_tac
    \\ fs [single_sub_word_def,multiwordTheory.single_add_def,
           multiwordTheory.single_sub_def] \\ rveq
    \\ fs [b2w_if,eval_ri_def,eval_exp_def,b2n_if]
    \\ fs [GSYM word_add_n2w]
    \\ rpt (IF_CASES_TAC \\ fs [])
    \\ rpt strip_tac \\ res_tac \\ fs [])
  THEN1 (* Mul *)
   (fs [compile_def] \\ rveq
    \\ fs [evaluate_def]
    \\ fs [FLOOKUP_DEF]
    \\ imp_res_tac state_rel_IN_FDOM
    \\ once_rewrite_tac [evaluate_SeqTemp] \\ fs [set_var_def]
    \\ once_rewrite_tac [evaluate_SeqTemp] \\ fs [set_var_def]
    \\ fs [evaluate_def,inst_def,get_vars_def,get_var_def,lookup_insert,
           set_var_def,word_exp_def,set_store_def]
    \\ Q.MATCH_GOALSUB_ABBREV_TAC `(p9,t5)`
    \\ qexists_tac `t5` \\ unabbrev_all_tac \\ fs []
    \\ fs [lookup_insert]
    \\ fs [evaluate_def,word_exp_def,state_rel_def,reg_write_def,
           TempIn1_def,TempIn2_def,TempOut_def,set_var_def,set_store_def,
           FLOOKUP_UPDATE,APPLY_UPDATE_THM,get_var_def,lookup_insert]
    \\ fs [FLOOKUP_DEF]
    \\ res_tac \\ fs [syntax_ok_def,syntax_ok_aux_def]
    \\ strip_tac
    \\ Cases_on `a = n1` \\ fs []
    THEN1 (fs [multiwordTheory.single_mul_def,GSYM word_mul_n2w])
    \\ Cases_on `a = n2` \\ fs []
    THEN1 (fs [multiwordTheory.single_mul_def,GSYM word_mul_n2w])
    \\ strip_tac \\ res_tac \\ fs [])
  THEN1 (* Div *)
   (fs [compile_def] \\ rveq
    \\ fs [evaluate_def]
    \\ fs [FLOOKUP_DEF]
    \\ imp_res_tac state_rel_IN_FDOM
    \\ once_rewrite_tac [evaluate_SeqTemp] \\ fs [set_var_def]
    \\ once_rewrite_tac [evaluate_SeqTemp] \\ fs [set_var_def]
    \\ once_rewrite_tac [evaluate_SeqTemp] \\ fs [set_var_def]
    \\ fs [evaluate_def,inst_def,get_vars_def,get_var_def,lookup_insert,
           set_var_def,word_exp_def,set_store_def,single_div_pre_def]
    \\ `div_code_assum (:'a) (:'d) (:'c) t1.code` by fs [state_rel_def]
    \\ pop_assum mp_tac
    \\ fs [div_code_assum_def]
    \\ disch_then (qspecl_then [`t1`,`n`,`l`,`i+0`,`i+1`,`i+2`,`i+3`,`i+4`,
         `s1.regs ' n3`,`s1.regs ' n4`,`s1.regs ' n5`,`ret_val`]
            (mp_tac o CONV_RULE (DEPTH_CONV PairRules.PBETA_CONV)))
    \\ impl_tac
    THEN1 fs [get_var_def,mc_multiwordTheory.single_div_pre_def,state_rel_def]
    \\ strip_tac \\ fs []
    \\ fs [evaluate_def,inst_def,get_vars_def,get_var_def,lookup_insert,
           set_var_def,word_exp_def,set_store_def,single_div_pre_def]
    \\ Q.MATCH_GOALSUB_ABBREV_TAC `(p9,t5)`
    \\ qexists_tac `t5` \\ unabbrev_all_tac \\ fs []
    \\ fs [evaluate_def,word_exp_def,state_rel_def,reg_write_def,
           TempIn1_def,TempIn2_def,TempOut_def,set_var_def,set_store_def,
           FLOOKUP_UPDATE,APPLY_UPDATE_THM,get_var_def,lookup_insert]
    \\ fs [FLOOKUP_DEF]
    \\ res_tac \\ fs [syntax_ok_def,syntax_ok_aux_def]
    \\ strip_tac
    \\ Cases_on `a = n1` \\ fs []
    \\ Cases_on `a = n2` \\ fs []
    \\ strip_tac \\ res_tac \\ fs [])

  THEN1 (* Loop *)
   (fs [compile_def]
    \\ fs [syntax_ok_def,syntax_ok_aux_def]
    \\ Cases_on `has_compiled p cs` \\ fs [] \\ rveq
    THEN1
     (simp [Once evaluate_def] \\ simp [Once evaluate_def]
      \\ `t1.clock <> 0` by fs [state_rel_def]
      \\ simp [get_vars_def,bad_dest_args_def,add_ret_loc_def,find_code_def]
      \\ `wordSem$cut_envs (FEMPTY |+ (0,()),FEMPTY) t1.locals = SOME (insert 0 ret_val LN,LN)` by
       (fs [wordSemTheory.cut_envs_def,cut_names_def,
            domain_lookup,get_var_def]
       \\ fs [spt_eq_thm,wf_insert,wf_def,lookup_insert,
               lookup_def,lookup_inter_alt] \\ NO_TAC) \\ fs []
      \\ drule (GEN_ALL has_compiled_lemma)
      \\ disch_then drule
      \\ fs [] \\ strip_tac \\ fs []
      \\ Q.MATCH_GOALSUB_ABBREV_TAC `(Seq p1 (Return 0 [0]),t5)`
      \\ first_x_assum drule
      \\ disch_then (qspecl_then [`cs2`,`t5`] mp_tac)
      \\ `get_var 0 t5 = SOME (Loc n l)` by (unabbrev_all_tac \\ EVAL_TAC \\ NO_TAC)
      \\ fs []
      \\ impl_tac THEN1
       (unabbrev_all_tac
        \\ fs [call_env_def, flush_state_def,push_env_def,env_to_list_insert_0_LN,
               wordSemTheory.dec_clock_def,get_store_def, stack_size_def, get_var_def]
        \\ fs[env_to_list_def]
        \\ reverse conj_tac
        THEN1 (rw[] \\ fs [] \\ metis_tac [EVAL ``0<1n``])
        \\ match_mp_tac state_rel_delete_vars
        (* locals, permute and stack are irrelevant *)
        (* to consult Magnus *)
        \\ fs [dec_clock_def,wordSemTheory.dec_clock_def]
        \\ fs [state_rel_def] \\ fs []
)
      \\ strip_tac \\ fs []
      \\ fs [evaluate_def]
      \\ unabbrev_all_tac
      \\ fs [pop_env_def,call_env_def, flush_state_def,push_env_def, stack_size_def, get_vars_def]
      \\ fs [env_to_list_insert_0_LN,EVAL ``domain (fromAList [(0,ret_val)])``]
      \\ fs [env_to_list_def]
      \\ fs [set_vars_def,alist_insert_def,fromAList_def,wordSemTheory.dec_clock_def]
      \\ DEP_REWRITE_TAC [fromAList_toAList]
      \\ CONJ_TAC >- (irule wf_insert \\ fs[])
      \\ fs[domain_fromAList]
      \\ fs[toAList_def,foldi_def]
      \\ fs[list_rearrange_def]
      \\ Q.MATCH_GOALSUB_ABBREV_TAC `(p9,t8)`
      \\ qexists_tac `t8` \\ fs []
      \\ unabbrev_all_tac \\ fs [get_var_def,lookup_insert]
      \\ fs [state_rel_def] \\ fs [])
    \\ pairarg_tac \\ fs [] \\ rveq
    \\ qabbrev_tac `cs1 = install (p,y,new_code) cs'`
    \\ `has_compiled p cs1 = INL y` by
     (fs [has_compiled_def,Abbr`cs1`]
      \\ Cases_on `cs'` \\ Cases_on `cs` \\ fs []
      \\ fs [install_def,has_compiled_def])
    \\ simp [Once evaluate_def] \\ simp [Once evaluate_def]
    \\ `t1.clock <> 0` by fs [state_rel_def]
    \\ simp [get_vars_def,bad_dest_args_def,add_ret_loc_def,find_code_def]
    \\ `wordSem$cut_envs (FEMPTY |+ (0,()),FEMPTY) t1.locals = SOME (insert 0 ret_val LN,LN)` by
     (fs [wordSemTheory.cut_envs_def,cut_names_def,domain_lookup,get_var_def]
      \\ fs [spt_eq_thm,wf_insert,wf_def,lookup_insert,
             lookup_def,lookup_inter_alt] \\ NO_TAC) \\ fs []
    \\ drule (GEN_ALL has_compiled_lemma)
    \\ disch_then drule
    \\ fs [] \\ strip_tac \\ fs []
    \\ Q.MATCH_GOALSUB_ABBREV_TAC `(Seq p1 (Return 0 [0]),t5)`
    \\ first_x_assum drule
    \\ disch_then (qspecl_then [`cs2`,`t5`] mp_tac)
    \\ `get_var 0 t5 = SOME (Loc n l)` by (unabbrev_all_tac \\ EVAL_TAC \\ NO_TAC)
    \\ fs []
    \\ impl_tac THEN1
     (unabbrev_all_tac
      \\ fs [call_env_def, flush_state_def,push_env_def,env_to_list_insert_0_LN,
             wordSemTheory.dec_clock_def]
      \\ fs [env_to_list_def]
      \\ reverse conj_tac
      THEN1 (rw [] \\ fs [] \\ metis_tac [EVAL ``0<1n``])
      \\ match_mp_tac state_rel_delete_vars
      \\ fs [dec_clock_def,wordSemTheory.dec_clock_def]
      \\ fs [state_rel_def] \\ fs [])
    \\ strip_tac \\ fs []
    \\ fs [evaluate_def]
    \\ fs [get_vars_def]
    \\ unabbrev_all_tac
    \\ fs [pop_env_def,call_env_def, flush_state_def,push_env_def]
    \\ fs [env_to_list_insert_0_LN,EVAL ``domain (fromAList [(0,ret_val)])``]
    \\ fs [set_vars_def,fromAList_def,wordSemTheory.dec_clock_def]
    \\ fs [env_to_list_def]
    \\ DEP_REWRITE_TAC [fromAList_toAList]
    \\ CONJ_TAC >- (irule wf_insert \\ fs[])
    \\ fs[domain_fromAList]
    \\ fs[toAList_def,foldi_def]
    \\ fs[list_rearrange_def]
    \\ Q.MATCH_GOALSUB_ABBREV_TAC `(p9,t8)`
    \\ qexists_tac `t8` \\ fs []
    \\ unabbrev_all_tac \\ fs [get_var_def,alist_insert_def,lookup_insert]
    \\ fs [state_rel_def] \\ fs [])
  THEN1 (* Rec *)
   (fs [compile_def] \\ rveq
    \\ fs [compile_def,syntax_ok_def,syntax_ok_aux_def] \\ rfs []
    \\ simp [Once evaluate_def]
    \\ drule copy_vars_IMP \\ strip_tac
    \\ drule (GEN_ALL evaluate_LoadRegs)
    \\ rpt (disch_then drule) \\ fs []
    \\ disch_then kall_tac
    \\ simp [Once evaluate_def,find_code_def,bad_dest_args_def,add_ret_loc_def,
         get_vars_def]
    \\ TOP_CASE_TAC >-(
      fs[cut_envs_def,cut_names_def]
      \\ fs [domain_list_update,SUBSET_DEF,domain_list_insert,MEM_MAP,domain_lookup]
      \\ gvs[get_var_def])
    \\ `t1.clock <> 0` by fs [state_rel_def] \\ fs []
    \\ qmatch_goalsub_abbrev_tac `evaluate (_,t6)`
    \\ first_x_assum drule \\ fs []
    \\ disch_then (qspecl_then [`cs2`,`t6`,`Loc n l`] mp_tac)
    \\ impl_tac THEN1
      (irule_at Any state_rel_delete_vars \\
       unabbrev_all_tac \\
       fs[state_rel_def,delete_vars_def] \\
       fs[dec_clock_def,wordSemTheory.dec_clock_def] \\
       first_x_assum (irule_at (Pos hd)) \\
       fs[call_env_def,push_env_def,env_to_list_def] \\
       full_simp_tac (bool_ss) [GSYM state_fupdcanon] \\
       fs[] \\ simp[get_var_def,fromList2_def])
    \\ disch_tac \\ fs []
    \\ simp [Once evaluate_def,get_vars_def]
    \\ qunabbrev_tac `t6` \\ fs []
    \\ simp [pop_env_def,flush_state_def,push_env_def]
    \\ Cases_on `env_to_list (SND x) t1.permute` \\ fs []
    \\ reverse IF_CASES_TAC THEN1
     (sg `F` \\ fs [] \\ pop_assum mp_tac
      \\ imp_res_tac env_to_list_lookup_equiv
      \\ gvs[cut_envs_def,cut_names_def,AllCaseEqs()]
      \\ fs [EXTENSION,domain_lookup,ALOOKUP_toAList,
          lookup_fromAList,lookup_inter,FLOOKUP_fmap_list_insert]
      \\ gvs[AllCaseEqs()] \\
      rpt gen_tac \\ EQ_TAC \\ rpt strip_tac
      \\ gvs[lookup_def,lookup_insert])
    \\ qmatch_goalsub_abbrev_tac `evaluate (_,t7)`
    \\ `EVERY2 (λn v. lookup (n+2) t7.locals = SOME (Word v)) save_regs vals` by
     (fs [cut_env_def] \\ rveq \\ unabbrev_all_tac
      \\ fs [lookup_insert,lookup_fromAList]
      \\ imp_res_tac env_to_list_lookup_equiv
      \\ fs [lookup_inter_alt,domain_list_insert]
      \\ fs[set_vars_def,alist_insert_def,lookup_insert,lookup_union,lookup_fromAList,
       ALOOKUP_toAList]
      \\ gvs[cut_envs_def,cut_names_def,AllCaseEqs()]
      \\ fs[lookup_inter_alt,domain_list_insert,MEM_MAP]
      \\ imp_res_tac EVERY2_LENGTH
      \\ DEP_REWRITE_TAC[list_update_alist_insert]
      \\ conj_asm1_tac >- fs[]
      \\ simp[lookup_alist_insert]
      \\ simp[ALOOKUP_ZIP_MAP_SND]
      \\ simp[AllCaseEqs()]
      \\ simp[ALOOKUP_ZIP_FAIL]
      \\ simp[MEM_MAP]
      \\ `ALL_DISTINCT (MAP FST (ZIP (MAP (λn. n + 2) save_regs,vals)))`
         by
         (simp[MAP_ZIP] >>
         irule ALL_DISTINCT_MAP_INJ >>
         simp[])
      \\ simp[GSYM MEM_ALOOKUP]
      \\ simp[MEM_MAP]
      \\ simp[Once LIST_REL_MEM]
      \\ simp[GSYM LIST_REL_MEM]
      \\ simp[LIST_REL_EL_EQN]
      \\ simp[MEM_ZIP]
      \\ rw[] \\ gvs[]
      \\ HINT_EXISTS_TAC \\ gvs[EL_MAP])
    \\ drule (GEN_ALL evaluate_SaveRegs) \\ fs []
    \\ disch_then kall_tac \\ qunabbrev_tac `t7`
    \\ Q.MATCH_GOALSUB_ABBREV_TAC `(p9,t8)`
    \\ qexists_tac `t8` \\ fs []
    \\ unabbrev_all_tac \\ fs []
    \\ fs[get_var_def,set_vars_def,alist_insert_def,lookup_insert,
     lookup_union]
    \\ gvs[cut_envs_def,cut_names_def,AllCaseEqs()]
    \\ fs[lookup_fromAList_toAList,lookup_inter_alt]
    \\ imp_res_tac env_to_list_lookup_equiv
    \\ fs [lookup_fromAList,get_var_def,state_rel_def]
    \\ fs [lookup_inter_alt,domain_list_insert,MEM_MAP,lookup_list_update_ADD_2]
    \\ gvs[]
    \\ imp_res_tac copy_vars_const
    \\ gvs[]
    \\ fs [FLOOKUP_list_store_ignore]
    \\ qpat_x_assum `LIST_REL (λn v. FLOOKUP s1.regs n = SOME v) save_regs vals`
          mp_tac
    \\ qpat_x_assum `!x y. _` kall_tac
    \\ qpat_x_assum `!x y. _` mp_tac
    \\ qpat_x_assum `EVERY (λn. n < _) save_regs` mp_tac
    \\ qpat_x_assum `ALL_DISTINCT save_regs` mp_tac
    \\ qpat_x_assum `copy_vars save_regs s1.regs s2 = SOME s3` mp_tac
    \\ fs[]
    \\ rpt (pop_assum kall_tac)
    \\ qspec_tac (`t2.store`,`st`)
    \\ qspec_tac (`s1.regs`,`regs`)
    \\ qspec_tac (`vals`,`vals`)
    \\ qspec_tac (`s2`,`s2`)
    \\ qspec_tac (`s3`,`s3`)
    \\ qspec_tac (`save_regs`,`save_regs`)
    \\ Induct \\ fs [copy_vars_def,list_store_def,PULL_EXISTS]
    \\ simp_tac std_ss [PULL_FORALL,AND_IMP_INTRO]
    \\ rpt gen_tac \\ strip_tac
    \\ fs [GSYM PULL_FORALL]
    \\ Cases_on `FLOOKUP regs h` \\ fs [] \\ rveq \\ fs []
    \\ Cases_on `a = h` THEN1
     (rveq \\ fs [FLOOKUP_DEF,FAPPLY_FUPDATE_THM] \\ rveq
      \\ imp_res_tac copy_vars_ignore \\ fs [] \\ EVAL_TAC)
    \\ first_x_assum drule
    \\ disch_then (qspecl_then [`ys`,`st |+ (Temp (n2w h),Word v)`] mp_tac)
    \\ fs []
    \\ simp[GSYM PULL_FORALL, GSYM AND_IMP_INTRO]
    \\ impl_tac THEN1
     (fs [reg_write_def,FLOOKUP_DEF,FAPPLY_FUPDATE_THM] \\ ntac 2 strip_tac
      \\ rveq \\ fs [] \\ res_tac \\ fs [] \\ rw [])
    \\ disch_then drule \\ fs []
    \\ qsuff_tac
       `(list_store save_regs (MAP Word ys) (st |+ (Temp (n2w h),Word v))) =
        (list_store save_regs (MAP Word ys) st) |+ (Temp (n2w h),Word v)` \\ fs []
    \\ qpat_x_assum `EVERY _ _` mp_tac
    \\ qpat_x_assum `_ < _:num` mp_tac
    \\ qpat_x_assum `~(MEM _ _)` mp_tac
    \\ qspec_tac (`MAP Word ys`,`zs`)
    \\ qspec_tac (`st`,`st`)
    \\ rpt (pop_assum kall_tac)
    \\ Induct_on `save_regs` \\ fs [list_store_def]
    \\ rpt strip_tac \\ fs []
    \\ match_mp_tac FUPDATE_COMMUTES \\ fs [])
  THEN1 (* LoopBody ret *)
   (fs [syntax_ok_def,compile_def]
    \\ `syntax_ok prog /\ !r. prog <> LoopBody r` by
     (fs [syntax_ok_def] \\ Cases_on `prog`
      \\ fs [syntax_ok_aux_def,syntax_ok_def]) \\ fs []
    \\ first_x_assum match_mp_tac
    \\ asm_exists_tac \\ fs [])
  THEN1 (* LoopBody cont *)
   (fs [compile_def] \\ rveq
    \\ `syntax_ok prog /\ !r. prog <> LoopBody r` by
     (fs [syntax_ok_def] \\ Cases_on `prog`
      \\ fs [syntax_ok_aux_def,syntax_ok_def]) \\ fs []
    \\ qpat_x_assum `!v w._` mp_tac
    \\ first_x_assum drule
    \\ disch_then drule \\ fs []
    \\ disch_then (qspec_then `Return 0 [0]` strip_assume_tac) \\ fs []
    \\ disch_then drule \\ fs []
    \\ `state_rel (dec_clock s2) (call_env [ret_val] (lookup n t2.stack_size) (dec_clock t2)) cs2 t0 frame` by
      (fs [state_rel_def,call_env_def, flush_state_def,wordSemTheory.dec_clock_def,dec_clock_def]
       \\ fs [] \\ NO_TAC)
    \\ disch_then drule
    \\ `get_var 0 (call_env [ret_val] (lookup n t2.stack_size) (dec_clock t2)) = SOME ret_val` by
      (fs [get_var_def,call_env_def, flush_state_def,dec_clock_def,state_rel_def] \\ EVAL_TAC)
    \\ fs []
    \\ strip_tac \\ fs []
    \\ simp [Once evaluate_def,get_vars_def]
    \\ `t2.clock <> 0` by fs [state_rel_def] \\ fs []
    \\ fs [bad_dest_args_def,add_ret_loc_def,find_code_def]
    \\ `t2.code = t1.code` by fs [state_rel_def]
    \\ fs [] \\ qexists_tac `t2'` \\ fs []
    \\ fs [call_env_def, flush_state_def,wordSemTheory.dec_clock_def]
    \\ fs [evaluate_def]
    \\ every_case_tac \\ fs [bad_fun_return_def])
QED

Definition good_code_def:
  good_code bits cs3 =
    !prog n p2.
      MEM (prog,n,p2) (SND cs3) ==>
      ∃cs1 l2' i2 cs2.
        compile bits n 2 1 cs1 prog = (p2,l2',i2,cs2) ∧ code_subset cs2 cs3
End

Theorem compile_LESS_mini_size[local]:
    !bits k l1 l2 yy5 code xx1 xx2 xx3 xx5.
      compile bits k l1 l2 yy5 code = (xx1,xx2,xx3,xx5) ==>
      !x. MEM x (SND xx5) /\ ~MEM x (SND yy5) ==>
          mini_size (FST x) < mini_size code
Proof
  HO_MATCH_MP_TAC compile_ind \\ reverse (rpt strip_tac)
  \\ TRY (fs [compile_def] \\ rfs [] \\ res_tac \\ fs [mini_size_def] \\ NO_TAC)
  \\ fs [compile_def] \\ rfs []
  \\ TRY
   (pairarg_tac \\ fs [mini_size_def]
    \\ pairarg_tac \\ fs [mini_size_def]
    \\ every_case_tac \\ fs [] \\ rveq \\ fs []
    \\ res_tac \\ Cases_on `MEM x (SND cs')` \\ fs [] \\ NO_TAC)
  \\ every_case_tac \\ fs []
  \\ pairarg_tac \\ fs [mini_size_def] \\ rveq
  \\ Cases_on `cs'` \\ fs [install_def]
  \\ Cases_on `yy5` \\ fs [code_acc_next_def]
  \\ res_tac \\ fs []
QED

Theorem MEM_compile[local]:
    !bits k l1 l2 yy5 code xx1 xx2 xx3 xx5.
      good_code bits yy5 /\
      compile bits k l1 l2 yy5 code = (xx1,xx2,xx3,xx5) ==>
      good_code bits xx5
Proof
  HO_MATCH_MP_TAC compile_ind \\ reverse (rpt strip_tac)
  \\ TRY (fs [compile_def] \\ rfs [] \\ NO_TAC)
  THEN1
   (fs [compile_def]
    \\ pairarg_tac \\ fs []
    \\ pairarg_tac \\ fs []
    \\ every_case_tac \\ fs [] \\ rveq \\ rfs [])
  THEN1
   (fs [compile_def]
    \\ pairarg_tac \\ fs []
    \\ pairarg_tac \\ fs [])
  \\ fs [compile_def]
  \\ every_case_tac \\ fs []
  \\ pairarg_tac \\ fs []
  \\ rveq \\ fs []
  \\ Cases_on `yy5`
  \\ fs [has_compiled_def]
  \\ every_case_tac \\ fs [] \\ rveq
  \\ `good_code bits (code_acc_next (q,r))` by
    (fs [code_acc_next_def,good_code_def,
         code_subset_def,FORALL_PROD,EXISTS_PROD] \\ NO_TAC) \\ fs []
  \\ qpat_x_assum `good_code bits cs'` mp_tac
  \\ simp [good_code_def]
  \\ Cases_on `cs'`
  \\ `ALOOKUP r' code = NONE` by
   (fs [ALOOKUP_FAILS] \\ CCONTR_TAC \\ fs []
    \\ drule compile_LESS_mini_size
    \\ fs [code_acc_next_def]
    \\ asm_exists_tac \\ fs [] \\ NO_TAC)
  \\ fs [install_def]
  \\ reverse (rw []) \\ fs []
  \\ res_tac \\ fs []
  THEN1 (asm_exists_tac \\ fs []
         \\ Cases_on `cs2` \\ fs [code_subset_def]
         \\ rw [] \\ fs [] \\ res_tac \\ fs [])
  \\ qexists_tac `(code_acc_next (n,r))` \\ fs []
  \\ fs [code_subset_def]
  \\ rw [] \\ fs []
QED

Theorem compile_NIL_IMP =
  MEM_compile
  |> Q.SPECL [`bits`,`k`,`l1`,`l2`,`(l,[])`]
  |> SIMP_RULE std_ss [good_code_def,MEM]


(* correctenss judgement *)

val all_corrs = ref (tl [TRUTH]);

Definition Corr_def:
  Corr prog (s:'a state) s1 p <=>
    (p ==> Eval NONE s prog s1)
End

Theorem Corr_Skip[local]:
    Corr Skip s (INR s) T
Proof
  fs [Corr_def,eval_cases]
QED

Theorem Corr_Seq[local]:
    Corr p2 s1 s2 q2 ==>
    Corr p1 s (INR s1) q1 ==>
    Corr (Seq p1 p2) s s2 (q1 /\ q2)
Proof
  fs [Corr_def,eval_cases] \\ rw [] \\ fs []
  \\ asm_exists_tac \\ fs []
QED

Theorem Corr_Seq_alt[local]:
    (b ==> Corr p2 s1 s2 q2) ==>
    Corr p1 s (INR s1) q1 ==>
    b ==> Corr (Seq p1 p2) s s2 (q1 /\ q2)
Proof
  fs [Corr_def,eval_cases] \\ rw [] \\ fs []
  \\ asm_exists_tac \\ fs []
QED

Theorem Corr_Continue[local]:
    Corr Continue s (INL s) T
Proof
  fs [Corr_def,eval_cases]
QED

Theorem Corr_Assign[local]:
    Corr (Assign n x) s
      (INR (reg_write n (SOME (eval_exp s x)) s))
      (eval_exp_pre s x)
Proof
  fs [Corr_def,eval_cases]
QED

Theorem Corr_Delete[local]:
    Corr (Delete vs) s (INR (delete_vars vs s)) T
Proof
  fs [Corr_def,eval_cases,FLOOKUP_DEF]
QED

Theorem Corr_Load[local]:
    Corr (Load r i a) s
        (INR (reg_write r (SOME (EL (w2n (s.regs ' i)) (s.arrays a))) s))
        (i IN FDOM s.regs /\ w2n (s.regs ' i) < LENGTH (s.arrays a))
Proof
  fs [Corr_def,eval_cases,FLOOKUP_DEF]
QED

Theorem Corr_Store[local]:
    Corr (Store r i) s
        (INR (array_write Out (LUPDATE (s.regs ' r) (w2n (s.regs ' i))
                    (s.arrays Out)) s))
        (r IN FDOM s.regs /\ i IN FDOM s.regs /\
         w2n (s.regs ' i) < LENGTH (s.arrays Out))
Proof
  fs [Corr_def,eval_cases,FLOOKUP_DEF]
QED

Theorem Corr_Swap[local]:
    Corr Swap s
      (INR (array_write In1 (s.arrays In2) (array_write In2 (s.arrays In1) s))) T
Proof
  fs [Corr_def,eval_cases,FLOOKUP_DEF]
  \\ fs [fetch "-" "state_component_equality"]
  \\ rw [] \\ qexists_tac `s` \\ fs []
QED

Theorem Corr_Add[local]:
    Corr (Add n1 n2 n3 ri1 ri2) s
     (INR (reg_write n1
            (SOME (FST (single_add_word (s.regs ' n3) (eval_ri s ri1) (eval_ri s ri2))))
          (reg_write n2
            (SOME (SND (single_add_word (s.regs ' n3) (eval_ri s ri1) (eval_ri s ri2)))) s)))
     (n3 ∈ FDOM s.regs ∧ eval_ri_pre s ri1 ∧ eval_ri_pre s ri2 /\
      (eval_ri s ri2 ≠ 0w ==> eval_ri s ri2 = 1w) /\ n1 <> n2)
Proof
  fs [Corr_def,eval_cases]
  \\ fs [fetch "-" "state_component_equality"] \\ rw []
  \\ fs [single_add_word_def,multiwordTheory.single_add_def]
QED

Theorem Corr_Sub[local]:
    Corr (Sub n1 n2 n3 ri1 ri2) s
     (INR (reg_write n1
            (SOME (FST (single_sub_word (s.regs ' n3) (eval_ri s ri1) (eval_ri s ri2))))
          (reg_write n2
            (SOME (SND (single_sub_word (s.regs ' n3) (eval_ri s ri1) (eval_ri s ri2)))) s)))
     (n3 ∈ FDOM s.regs ∧ eval_ri_pre s ri1 ∧ eval_ri_pre s ri2 /\
      (eval_ri s ri2 ≠ 0w ==> eval_ri s ri2 = 1w) /\ n1 <> n2)
Proof
  fs [Corr_def,eval_cases]
  \\ fs [fetch "-" "state_component_equality"] \\ rw []
  \\ fs [single_sub_word_def,multiwordTheory.single_add_def,
         multiwordTheory.single_sub_def]
QED

Theorem Corr_Mul[local]:
    Corr (Mul n1 n2 n3 n4) s
     (INR (reg_write n1 (SOME (FST (single_mul (s.regs ' n3) (s.regs ' n4) 0w)))
          (reg_write n2 (SOME (SND (single_mul (s.regs ' n3) (s.regs ' n4) 0w))) s)))
     (n3 ∈ FDOM s.regs ∧ n4 ∈ FDOM s.regs /\ n1 <> n2)
Proof
  fs [Corr_def,eval_cases]
  \\ fs [fetch "-" "state_component_equality"] \\ rw []
QED

Theorem Corr_Div[local]:
    Corr (Div n1 n2 n3 n4 n5) s
     (INR (reg_write n1
             (SOME (FST (single_div (s.regs ' n3) (s.regs ' n4) (s.regs ' n5))))
          (reg_write n2
             (SOME (SND (single_div (s.regs ' n3) (s.regs ' n4) (s.regs ' n5)))) s)))
     (n3 ∈ FDOM s.regs ∧ n4 ∈ FDOM s.regs ∧ n5 ∈ FDOM s.regs /\ n1 <> n2 /\
      single_div_pre (s.regs ' n3) (s.regs ' n4) (s.regs ' n5))
Proof
  fs [Corr_def,eval_cases]
  \\ fs [fetch "-" "state_component_equality"] \\ rw []
QED

Theorem Corr_If[local]:
    Corr p1 s f1 q1 /\ Corr p2 s f2 q2 ==>
    Corr (If c r ri p1 p2) s
      (if word_cmp c (eval_exp s (Var r)) (eval_ri s ri) then f1 else f2)
      (r IN FDOM s.regs /\ eval_ri_pre s ri /\
       if word_cmp c (eval_exp s (Var r)) (eval_ri s ri) then q1 else q2)
Proof
  fs [Corr_def,eval_cases] \\ rw [] \\ fs []
  \\ asm_exists_tac \\ fs [] \\ rw [] \\ fs []
QED

Definition loop_app_def:
  loop_app f g x =
    case f x of
    | INL s => (INL (dec_clock s), g x /\ s.clock <> 0)
    | INR s => (INR s, g x)
End

Theorem Corr_LoopBody[local]:
    (!s. Corr p s (f s) (q s)) ==>
    !s. Corr (LoopBody p) s (INR (SHORT_TAILREC (loop_app f q) s))
                                 (SHORT_TAILREC_PRE (loop_app f q) s)
Proof
  fs [Corr_def,SHORT_TAILREC_PRE_def,SHORT_TAILREC_def] \\ strip_tac
  \\ ho_match_mp_tac TAILREC_PRE_INDUCT \\ reverse (rw [])
  \\ fs [loop_app_def]
  \\ once_rewrite_tac [eval_cases] THENL [disj1_tac,disj2_tac]
  \\ once_rewrite_tac [TAILREC_THM]
  \\ fs [] \\ res_tac \\ fs [loop_app_def]
  \\ Cases_on `f s` \\ fs []
  \\ qpat_x_assum `!x. _` imp_res_tac \\ rfs []
  \\ asm_exists_tac \\ fs []
QED

Definition tick_before_def:
  tick_before vs f s =
    if s.clock = 0 then (s,F) else f (delete_vars vs (dec_clock s))
End

Theorem Corr_Loop_lemma[local]:
    (!s. Corr (LoopBody p) s (INR (f s)) (q s)) ==>
    Corr (Loop F vs p) s (INR (f (delete_vars vs (dec_clock s))))
      (q (delete_vars vs (dec_clock s)) /\ s.clock <> 0)
Proof
  fs [Corr_def] \\ rw []
  \\ once_rewrite_tac [eval_cases] \\ fs []
  \\ qpat_x_assum `!x. _` imp_res_tac \\ rfs []
QED

val Corr_Loop = MATCH_MP Corr_Loop_lemma (Corr_LoopBody |> UNDISCH) |> DISCH_ALL;

Theorem Corr_STRENGTHEN_TERM[local]:
    Corr p s f q ==>
    !f' q'.
      (q' ==> (f = INR f') /\ q) ==>
      Corr p s (INR f') q'
Proof
  rw [Corr_def] \\ fs []
QED


(* derive Corr thm from AST *)

Theorem dec_clock_thm[local]:
    dec_clock s = clock_write (s.clock - 1) s
Proof
  EVAL_TAC
QED

Theorem array_write_cancel[simp]:
   array_write n (s.arrays n) s = s
Proof
  fs [array_write_def,fetch "-" "state_component_equality",
      APPLY_UPDATE_THM,FUN_EQ_THM]
QED

Theorem reg_write_cancel[simp]:
   (n IN FDOM s.regs ==> reg_write n (SOME (s.regs ' n)) s = s) /\
    (~(n IN FDOM s.regs) ==> reg_write n NONE s = s)
Proof
  fs [reg_write_def,fetch "-" "state_component_equality",
      FAPPLY_FUPDATE_THM,fmap_EXT,EXTENSION,DOMSUB_FAPPLY_THM]
  \\ rw[] \\ rw [] \\ fs [] \\ eq_tac \\ rw [] \\ fs []
  \\ strip_tac \\ fs []
QED

Theorem state_eq_lemma[local]:
    (s0 = s1) <=>
    s0.clock = s1.clock /\
    FDOM s0.regs = FDOM s1.regs /\
    (!n. n IN FDOM s0.regs ==> s0.regs ' n = s1.regs ' n) /\
    (!n. s0.arrays n = s1.arrays n)
Proof
  fs [fetch "-" "state_component_equality",fmap_EXT,FUN_EQ_THM]
  \\ rw [] \\ eq_tac \\ rw []
QED

Theorem clock_write_simp[simp]:
   (clock_write n s).regs = s.regs /\
    (clock_write n s).arrays = s.arrays /\
    (clock_write n s).clock = n
Proof
  fs [clock_write_def]
QED

Theorem dec_clock_write_simp[simp]:
   (dec_clock s).regs = s.regs /\
    (dec_clock s).arrays = s.arrays /\
    (dec_clock s).clock = s.clock - 1
Proof
  fs [dec_clock_def]
QED

Theorem reg_write_simp[simp]:
   (reg_write n NONE s).regs = s.regs \\ n /\
    (reg_write n (SOME w) s).regs = s.regs |+ (n,w) /\
    (reg_write n v s).arrays = s.arrays /\
    (reg_write n v s).clock = s.clock
Proof
  Cases_on `v` \\ fs [reg_write_def]
QED

Theorem reg_write_simp_alt:
   ((reg_write n NONE s).regs ' m = if n = m then FEMPTY ' m else s.regs ' m) /\
    ((reg_write n (SOME w) s).regs ' m = if n = m then w else s.regs ' m) /\
    (FDOM (reg_write n NONE s).regs = FDOM s.regs DELETE n) /\
    (FDOM (reg_write n (SOME w) s).regs = n INSERT FDOM s.regs)
Proof
  fs [reg_write_def,DOMSUB_FAPPLY_THM,FAPPLY_FUPDATE_THM] \\ rw []
QED

Theorem array_write_simp[simp]:
   (array_write n w s).regs = s.regs /\
    (array_write n w s).arrays = (n =+ w) s.arrays /\
    (array_write n w s).clock = s.clock
Proof
  fs [array_write_def]
QED

Theorem delete_vars_simp[simp]:
   !vs.
      (delete_vars vs s).clock = s.clock /\
      (delete_vars vs s).arrays = s.arrays /\
      (FLOOKUP (delete_vars vs s).regs n =
         if MEM n vs then NONE else FLOOKUP s.regs n) /\
      ((n IN FDOM (delete_vars vs s).regs) =
         if MEM n vs then F else (n IN FDOM s.regs))
Proof
  Induct \\ fs [delete_vars_def,FLOOKUP_DEF]
  \\ rw [DOMSUB_FAPPLY_THM] \\ fs []
  \\ eq_tac \\ rw []
QED

val write_simps = LIST_CONJ [array_write_simp, reg_write_simp,
  dec_clock_write_simp, clock_write_simp]

Theorem FLOOKUP_DOMSUB[simp]:
   FLOOKUP (f \\ n) m = if m = n then NONE else FLOOKUP f m
Proof
  fs [FLOOKUP_DEF] \\ rw [] \\ fs [DOMSUB_FAPPLY_THM]
QED

val s_var = Corr_def |> concl |> dest_forall |> snd |> dest_forall |> fst

fun find_ret_tuple tm =
  if is_var tm then
    tm
  else if pairSyntax.is_pair tm then
    tm
  else if is_let tm then
    pairSyntax.dest_anylet tm |> snd |> find_ret_tuple
  else if is_cond tm then let
    val (_,x1,x2) = dest_cond tm
    in find_ret_tuple x1 handle HOL_ERR _ =>
       find_ret_tuple x2 end
  else fail()

fun get_array_name a = let
  val a = a |> dest_var |> fst
  val a = if a = "xs" then ``In1`` else
          if a = "ys" then ``In2`` else
          if a = "zs" then ``Out`` else fail()
  in a end

fun get_pat th =
  th |> SPEC_ALL |> UNDISCH_ALL |> concl |> rator |> rator |> rator |> rand;

fun D th = let
  val th1 = th |> DISCH_ALL |> PURE_REWRITE_RULE [AND_IMP_INTRO,GSYM CONJ_ASSOC]
  in if th1 |> concl |> is_imp then th1 else DISCH T th end

val const_def = el 1 (all_code_defs |> CONJUNCTS |> rev)

val simp_var_assums_conv =
  SIMP_CONV (srw_ss()) [FLOOKUP_UPDATE,APPLY_UPDATE_THM]

(* order: clock then array then reg_write *)
val sort_lemma = prove(
  ``(clock_write l1 (clock_write l2 s) = clock_write l1 s) /\
    (* array_write move inwards *)
    (array_write a1 x1 (clock_write l s) = clock_write l (array_write a1 x1 s)) /\
    (array_write a1 x1 (array_write a1 x2 s) = array_write a1 x1 s) /\
    (array_write In2 x1 (array_write In1 x2 s) =
     array_write In1 x2 (array_write In2 x1 s)) /\
    (array_write Out x1 (array_write In1 x2 s) =
     array_write In1 x2 (array_write Out x1 s)) /\
    (array_write Out x1 (array_write In2 x2 s) =
     array_write In2 x2 (array_write Out x1 s)) /\
    (* reg_write move inwards *)
    (n2 < n1 ==>
     reg_write n1 w1 (reg_write n2 w2 s) = reg_write n2 w2 (reg_write n1 w1 s)) /\
    (reg_write n1 w1 (reg_write n1 w2 s) = reg_write n1 w1 s) /\
    (reg_write n1 w1 (clock_write l s) = clock_write l (reg_write n1 w1 s)) /\
    (reg_write n1 w1 (array_write a1 x1 s) = array_write a1 x1 (reg_write n1 w1 s))``,
  Cases_on `w1`
  \\ Cases_on `w2`
  \\ rw [state_eq_lemma,EXTENSION,FAPPLY_FUPDATE_THM,array_write_def,clock_write_def]
  \\ TRY eq_tac \\ rw [] \\ CCONTR_TAC \\ fs [DOMSUB_FAPPLY_THM]
  \\ rfs [FAPPLY_FUPDATE_THM,APPLY_UPDATE_THM]
  \\ rpt (pop_assum mp_tac) \\ rw []) |> CONJUNCTS |> map GEN_ALL |> LIST_CONJ;

val reg_write_pat = ``reg_write n v s``
val clock_write_pat = clock_write_def |> SPEC_ALL |> concl |> lhs
val array_write_pat = array_write_def |> SPEC_ALL |> concl |> lhs
val dec_clock_pat = dec_clock_def |> SPEC_ALL |> concl |> lhs
val delete_vars_pat = ``delete_vars vs s``

local val s = HolKernel.syntax_fns2 "word_bignumProof" in
  val (clock_write_tm,mk_clock_write,dest_clock_write,is_clock_write) = s "clock_write"
end
local val s = HolKernel.syntax_fns3 "word_bignumProof" in
  val (reg_write_tm,mk_reg_write,dest_reg_write,is_reg_write) = s "reg_write"
  val (array_write_tm,mk_array_write,dest_array_write,is_array_write) = s "array_write"
end

val sort_thms = let
  val xs = sort_lemma |> CONJUNCTS |> map SPEC_ALL
  val x = first (is_imp o concl) xs
  fun up_to 0 = []
    | up_to n = n-1 :: up_to (n-1)
  fun pairs 0 = []
    | pairs n = map (fn m => (n-1,m)) (up_to (n-1)) @ pairs (n-1)
  fun f (n1,n2) =
    x |> INST [``n1:num``|->numSyntax.term_of_int n1,
               ``n2:num``|->numSyntax.term_of_int n2]
      |> SIMP_RULE std_ss []
  val ys = filter (not o is_imp o concl) xs @
             map f (pairs 23) (* all variables have names < 23 *)
  in ys end

val all_goals = ref (tl [T]);

val sort_writes_conv = let
  val raw_sort_conv = QCONV (REWRITE_CONV sort_thms)
  val cc = REWRITE_CONV [delete_vars_def,dec_clock_thm,write_simps]
  fun do_it_conv tm = let
    fun dest_writes tm =
      let
        val (l,s) = dest_clock_write tm
      in rator (mk_clock_write(genvar(type_of l),s_var)) :: dest_writes s end
      handle HOL_ERR _ =>
      let
        val (a,x,s) = dest_array_write tm
      in rator (mk_array_write(a,genvar(type_of x),s_var)) :: dest_writes s end
      handle HOL_ERR _ =>
      let
        val (a,x,s) = dest_reg_write tm
      in rator (mk_reg_write(a,genvar(type_of x),s_var)) :: dest_writes s end
      handle HOL_ERR _ => []
    val xs = dest_writes tm
    fun make_term [] = s_var
      | make_term (x::xs) = mk_comb(x,make_term xs)
    val lemma = raw_sort_conv (make_term xs)
    in REWR_CONV lemma tm end
  fun is_inl_inr_conv tm =
    if can (match_term reg_write_pat) tm
       orelse can (match_term clock_write_pat) tm
       orelse can (match_term array_write_pat) tm
    then ALL_CONV tm else NO_CONV tm
  in cc THENC ONCE_DEPTH_CONV (is_inl_inr_conv THENC do_it_conv) end

(*
val th = (Corr_Skip |> INST [s_var |-> ret_tm])
*)

fun remove_write_from_init th = let
  val tm = concl th |> rator |> rator |> rand
  val del_pat = ``delete_vars vs ^s_var``
  val xs = find_terms (can (match_term del_pat)) tm |> map (rand o rator)
             |> map (fst o listSyntax.dest_list) |> Lib.flatten
  val del_assums = map (fn tm => ``~(^tm IN FDOM ^s_var.regs)``) xs
  val reg_pat = reg_write_def |> CONJUNCT2 |> SPEC_ALL |> concl |> lhs |> rator
  val xs = find_terms (can (match_term reg_pat)) tm
  val reg_assums =
    map (fn tm => ``FLOOKUP s.regs ^(tm |> rator |> rand) = ^(tm |> rand)``) xs
  val clock_pat = clock_write_def |> SPEC_ALL |> concl |> lhs |> rator
  val xs = find_terms (can (match_term clock_pat)) tm
  val clock_assums = map (fn tm => ``^(s_var).clock = ^(tm |> rand)``) xs
  val array_pat = array_write_def |> SPEC_ALL |> concl |> lhs |> rator
  val xs = find_terms (can (match_term array_pat)) tm
  val array_assums =
    map (fn tm => ``s.arrays ^(tm |> rator |> rand) = ^(tm |> rand)``) xs
  val goal = foldr mk_imp (mk_eq(tm,s_var)) (array_assums @ del_assums @
                reg_assums @ clock_assums)
  val lemma = prove(``^goal``,
    CONV_TAC sort_writes_conv
    \\ rw [] \\ fs [FLOOKUP_DEF] \\ rw []
    \\ fs [state_eq_lemma,clock_write_def]) |> UNDISCH_ALL
  in th |> CONV_RULE ((RATOR_CONV o RATOR_CONV o RAND_CONV) (REWR_CONV lemma)) end

Theorem reg_read_lemma1[local]:
    !v n. FLOOKUP s.regs n = SOME v ==> (n IN FDOM s.regs <=> T)
Proof
  fs [FLOOKUP_DEF]
QED

val reg_read_lemma1_pat =
  reg_read_lemma1 |> SPEC_ALL |> concl |> dest_imp |> snd |> lhs

Theorem reg_read_lemma2[local]:
    !v n. FLOOKUP s.regs n = SOME v ==> s.regs ' n = v
Proof
  fs [FLOOKUP_DEF]
QED

val reg_read_lemma2_pat =
  reg_read_lemma2 |> SPEC_ALL |> concl |> dest_imp |> snd |> lhs

Theorem array_read_lemma[local]:
    !v n. s.arrays n = v ==> s.arrays n = v
Proof
  fs []
QED

val array_read_lemma_pat =
  array_read_lemma |> SPEC_ALL |> concl |> dest_imp |> snd |> lhs

Theorem clock_read_lemma[local]:
    s.clock = l ==> s.clock = l
Proof
  fs []
QED

val clock_read_lemma_pat =
  clock_read_lemma |> SPEC_ALL |> concl |> dest_imp |> snd |> lhs

fun read_conv tm =
  if can (match_term reg_read_lemma1_pat) tm then let
    val n = tm |> rator |> rand
    val nn = "r" ^ int_to_string (numSyntax.int_of_term n)
    val lemma = reg_read_lemma1 |> SPECL [mk_var(nn,``:'a word``), n]
    in UNDISCH lemma end
  else if can (match_term reg_read_lemma2_pat) tm then let
    val n = tm |> rand
    val nn = "r" ^ int_to_string (numSyntax.int_of_term n)
    val lemma = reg_read_lemma2 |> SPECL [mk_var(nn,``:'a word``), n]
    in UNDISCH lemma end
  else if can (match_term clock_read_lemma_pat) tm then let
    val lemma = clock_read_lemma
    in UNDISCH lemma end
  else if can (match_term array_read_lemma_pat) tm then let
    val n = tm |> rand
    val nn = dest_const n |> fst
    val nn = if nn = "In1" then "xs" else
             if nn = "In2" then "ys" else "zs"
    val lemma = array_read_lemma |> SPECL [mk_var(nn,type_of tm), n]
    in UNDISCH lemma end
  else NO_CONV tm

fun make_new_vars th = let
  val vs = D th |> concl |> free_vars
  fun f v =
    if v ~~ s_var then s_var |-> s_var else let
      val (n,ty) = dest_var v
      in v |-> mk_var("new_" ^ n,ty) end
  in INST (map f vs) th end

fun remove_new_vars th = let
  val vs = D th |> concl |> free_vars
  fun f v = let
    val (n,ty) = dest_var v
    in if String.isPrefix "new_" n then
         v |-> mk_var(String.substring(n,4,size(n)-4),ty)
       else v |-> v end
  in INST (map f vs) th end

fun let_intro_conv v =
   UNBETA_CONV v THENC REWR_CONV (GSYM LET_THM);

fun list_let_intro_conv [] = ALL_CONV
  | list_let_intro_conv (v::vs) =
      let_intro_conv v THENC list_let_intro_conv vs

Theorem Corr_move_pre[local]:
    (b ==> Corr code s f p) <=> Corr code s f (b /\ p)
Proof
  fs [Corr_def] \\ Cases_on `b` \\ fs []
QED

Theorem loop_app_EQ[local]:
    (loop_app f g x = (INR t,T) <=> f x = INR t /\ g x) /\
    (loop_app f g x = (INL t,T) <=>
       ?x'. f x = INL x' /\ dec_clock x' = t /\ g x /\ x'.clock <> 0)
Proof
  fs [loop_app_def] \\ Cases_on `f x` \\ fs []
QED

Theorem true_pres[local]:
    mc_single_mul_pre (r0,r1,r2) /\
    mc_mul_by_single2_pre (r6,r7,r8) /\
    mc_cmp3_pre (r1,r2,r3,r9,r10,r11) /\
    mc_cmp_mul2_pre (r6,r7,r8,r9,r10,r11) /\
    mc_cmp2_pre (r0,r2,r10,r11) /\
    mc_adj_cmp_pre (r0,r3,r8) /\
    mc_idiv_mod_header_pre (r6,r11) /\
    mc_iadd1_pre (r1,r2,xs,ys) /\
    mc_iadd2_pre (r1,r2,r3,r4,xs,ys) /\
    mc_iadd3_pre (r1,xs,ys) /\
    mc_isub_flip_pre (r1,r2) /\
    mc_imul1_pre (r10,r11) /\
    mc_sub1_pre r6 /\ mc_cmp2_pre (r0,r2,r10,r11)
Proof
  fs [mc_single_mul_pre_def, mc_cmp3_pre_def, mc_cmp_mul2_pre_def,
      mc_cmp2_pre_def, mc_mul_by_single2_pre_def, mc_adj_cmp_pre_def,
      mc_sub1_pre_def, mc_cmp2_pre_def, mc_idiv_mod_header_pre_def,
      mc_iadd1_pre_def, mc_iadd2_pre_def, mc_iadd3_pre_def,
      mc_imul1_pre_def, mc_isub_flip_pre_def]
  \\ rpt (pairarg_tac \\ fs [])
QED

Theorem single_add_word_imp_0_1[local]:
    single_add_word x1 x2 x3 = (y1,y2) ==> y2 <> 0w ==> y2 = 1w
Proof
  fs [single_add_word_def,multiwordTheory.single_add_def] \\ rw []
  \\ fs [multiwordTheory.b2w_def]
QED

fun first_let_if_conv c tm =
  if is_cond tm then
    (RATOR_CONV o RATOR_CONV o RAND_CONV) c tm
  else if can pairSyntax.dest_anylet tm then
    (RAND_CONV) c tm
  else if is_var tm then ALL_CONV tm
  else if is_const tm then ALL_CONV tm
  else if is_abs tm then ABS_CONV (first_let_if_conv c) tm
  else if is_comb tm then
    (RATOR_CONV (first_let_if_conv c) THENC
     RAND_CONV (first_let_if_conv c)) tm
  else ALL_CONV tm

local val s = HolKernel.syntax_fns1 "word_bignum" in
  val (Delete_tm,mk_Delete,dest_Delete,is_Delete) = s "Delete"
end
local val s = HolKernel.syntax_fns2 "word_bignum" in
  val (Assign_tm,mk_Assign,dest_Assign,is_Assign) = s "Assign"
  val (Seq_tm,mk_Seq,dest_Seq,is_Seq) = s "Seq"
  val (Store_tm,mk_Store,dest_Store,is_Store) = s "Store"
end
local val s = HolKernel.syntax_fns3 "word_bignum" in
  val (Loop_tm,mk_Loop,dest_Loop,is_Loop) = s "Loop"
  val (Load_tm,mk_Load,dest_Load,is_Load) = s "Load"
end

local
  val word_ty = ``:'a word``
in
  fun dest_reg v = let
    val (n,ty) = dest_var v
    val _ = ty = word_ty orelse fail()
    val n = String.substring(n,1,String.size(n)-1) |> string_to_int
    val n = numSyntax.term_of_int n
    in n end handle Subscript => fail()
end;

val Skip_tm = ``Skip:word_bignum$mini``
val Swap_tm = ``Swap:word_bignum$mini``
val Continue_tm = ``Continue:word_bignum$mini``

val If_pat = ``word_bignum$If c r (ri:reg_imm) p1 p2``
fun dest_If tm = let
  val i = fst (match_term If_pat tm)
  fun list_dest f tm = let
    val (x,y) = f tm
    in list_dest f x @ list_dest f y end handle HOL_ERR _ => [tm]
  val ts = list_dest dest_comb If_pat
  in (subst i (el 2 ts),
      subst i (el 3 ts),
      subst i (el 4 ts),
      subst i (el 5 ts),
      subst i (el 6 ts)) end
fun mk_If (c,r,ri,p1,p2) = ``word_bignum$If ^c ^r ^ri ^p1 ^p2``;
fun is_If tm = can dest_If tm

(* val _ = diminish_srw_ss ["LET"]; *)

fun derive_corr_thm const_def = let

  (* look up definitions *)
  val (r,l) = const_def |> concl |> dest_eq
  val name = r |> dest_const |> fst
  val name = String.substring(name,0,size(name)-5)
  val def = fetch "mc_multiword" (name ^ "_def")
  val pre_def = fetch "mc_multiword" (name ^ "_pre_def")
  val def_tail = fetch "mc_multiword" (name)
  val pre_tail = fetch "mc_multiword" (name ^ "_pre")
  val _ = print ("derive_corr_thm " ^ name ^ " \t")
  (* compute ret and cont Corr thms *)
  val inp = def |> concl |> lhs |> rand
  val out = find_ret_tuple (def |> concl |> rhs)
  val is = helperLib.list_dest pairSyntax.dest_pair inp
  val os = helperLib.list_dest pairSyntax.dest_pair out
  fun add_all_writes ws dels tm = let
    val vs = map (fn v => dest_reg v handle HOL_ERR _ => s_var) ws
    fun add_extra_writes tm = mk_comb(``(delete_vars ^dels):α state -> α state``,tm)
    fun add_writes [] tm = tm
      | add_writes (v::vs) tm = let
          val n = dest_reg v
          in add_writes vs (``reg_write ^n (SOME ^v) ^tm``) end
        handle HOL_ERR _ => let
          val _ = type_of v = ``:num`` orelse fail()
          in add_writes vs (``clock_write ^v ^tm``) end
        handle HOL_ERR _ => let
          val n = get_array_name v
          in add_writes vs (``array_write ^n ^v ^tm``) end
        handle HOL_ERR _ => failwith("add_writes should not break")
    in add_extra_writes (add_writes ws tm) end
  val del_pat = ``Seq (Delete vs) Skip:mini``
  val dels = find_term (can (match_term del_pat)) l |> rator |> rand |> rand
             handle HOL_ERR _ => ``[]:num list``
  val ret_tm = add_all_writes (rev os) dels s_var
  val del_pat = ``Seq (Delete vs) Continue:mini``
  val dels = find_term (can (match_term del_pat)) l |> rator |> rand |> rand
             handle HOL_ERR _ => ``[]:num list``
  val cont_tm = add_all_writes (rev is) dels s_var
  val skip_thm = remove_write_from_init (Corr_Skip |> INST [s_var |-> ret_tm])
  val cont_thm = remove_write_from_init (Corr_Continue |> INST [s_var |-> cont_tm])
  fun close_corr th = let
      val th = th |> DISCH_ALL |> REWRITE_RULE [flookup_thm,GSYM AND_IMP_INTRO]
                  |> UNDISCH_ALL
      val ss = filter (can dest_eq) (hyp th)
      val th = INST (map (fn tm => rhs tm |-> lhs tm) ss) th
      val th = th |> DISCH_ALL |> REWRITE_RULE [AND_IMP_INTRO]
      val th = th |> REWRITE_RULE [Corr_move_pre]
      in th end

  fun get_corr tm =
    if tm ~~ Skip_tm then skip_thm else
    if tm ~~ Continue_tm then cont_thm else
    if is_If tm then let
      val i = fst (match_term (get_pat Corr_If) tm)
      val p1 = get_corr (tm |> rator |> rand)
      val p2 = get_corr (tm |> rand)
      val th = REWRITE_RULE [eval_exp_def,eval_exp_pre_def,asmTheory.word_cmp_def,
                 eval_ri_pre_def,eval_ri_def,integer_wordTheory.i2w_pos] (INST i Corr_If)
               |> CONV_RULE (DEPTH_CONV read_conv) |> REWRITE_RULE []
      in MATCH_MP th (CONJ p1 p2) end
    else if is_Seq tm then let
      val (p1,p2) = dest_Seq tm
      val th2 = get_corr p2
      val th2 = th2 |> D |> INST [s_var |-> mk_var("t",type_of s_var)]
      val lemmas = [Corr_Assign,Corr_Delete,
                    Corr_Load,Corr_Store,Corr_Swap,
                    Corr_Add,Corr_Sub,Corr_Mul,Corr_Div] @ (!all_corrs)
      val lemma = first (fn th => can (match_term (get_pat th)) p1) lemmas
      val i = fst (match_term (get_pat lemma) p1)
      val th1 = REWRITE_RULE [eval_exp_def,eval_exp_pre_def,
                  eval_ri_pre_def,eval_ri_def,integer_wordTheory.i2w_pos] (INST i lemma)
      val th1 = CONV_RULE (DEPTH_CONV read_conv) th1
      val th1 = make_new_vars th1
      val th = MATCH_MP (MATCH_MP Corr_Seq_alt th2) th1 |> REWRITE_RULE []
      val th = th |> CONV_RULE ((RATOR_CONV o RAND_CONV) simp_var_assums_conv)
      val th = th |> PURE_REWRITE_RULE [GSYM AND_IMP_INTRO] |> UNDISCH_ALL
      val th = CONV_RULE sort_writes_conv th
      val ss = filter (fn tm => not (tmem s_var (free_vars (lhs tm)))) (hyp th)
      val cc = list_let_intro_conv (map rhs ss)
      val th = th |> CONV_RULE (RAND_CONV cc THENC (RATOR_CONV o RAND_CONV) cc)
      val th = INST (map (fn tm => rhs tm |-> lhs tm) ss) th
      val th = DISCH_ALL th |> REWRITE_RULE [] |> UNDISCH_ALL
      val th = remove_new_vars th
      in th end
    else if can (match_term (get_pat Corr_Loop)) tm then let
      val i = fst (match_term (get_pat Corr_Loop) tm)
      val th = get_corr (tm |> rand)
      val th = th |> DISCH_ALL |> REWRITE_RULE [flookup_thm,GSYM AND_IMP_INTRO]
                  |> UNDISCH_ALL
      val ss = filter (can dest_eq) (hyp th)
      val th = INST (map (fn tm => rhs tm |-> lhs tm) ss) th
      val th = th |> DISCH_ALL |> REWRITE_RULE [AND_IMP_INTRO]
      val th = th |> REWRITE_RULE [Corr_move_pre]
      val th = th |> CONV_RULE
        (RAND_CONV (UNBETA_CONV s_var) THENC
         (RATOR_CONV o RAND_CONV) (UNBETA_CONV s_var)) |> GEN s_var
      in MATCH_MP Corr_Loop th |> INST i end
    else fail ()

  val raw_thm = get_corr l |> REWRITE_RULE [GSYM const_def] |> close_corr
  val LOOP_pat = loop_app_def |> SPEC_ALL |> concl |> lhs |> rator
  val r1 = raw_thm |> concl |> rator |> rand
  val r2 = raw_thm |> concl |> rand
  val (r1,is_rec) = (find_term (can (match_term LOOP_pat)) r1 |> rator |> rand, true)
                    handle HOL_ERR _ => (r1, false)
  val (r2,is_rec) = (find_term (can (match_term LOOP_pat)) r2 |> rand, true)
                    handle HOL_ERR _ => (r2, false)
  val v = mk_var(name ^ "_raw", type_of (mk_abs(s_var,r1)))
  val raw_def = new_definition(dest_var v |> fst, mk_eq(mk_comb(v,s_var),r1))
  val v = mk_var(name ^ "_raw_pre", type_of (mk_abs(s_var,r2)))
  val raw_pre_def = new_definition(dest_var v |> fst, mk_eq(mk_comb(v,s_var),r2))
  val corr = raw_thm |> REWRITE_RULE [GSYM raw_def,GSYM raw_pre_def]
  (* -- *)
  val inp = def |> concl |> lhs |> rand
  val out = find_ret_tuple (def |> concl |> rhs)
  val is = helperLib.list_dest pairSyntax.dest_pair inp
  val os = helperLib.list_dest pairSyntax.dest_pair out
  fun add_pres [] tm = tm
    | add_pres (v::vs) tm = let
          val n = dest_reg v
          in add_pres vs (mk_conj(``^n IN FDOM ^(s_var).regs``,tm)) end
        handle HOL_ERR _ => add_pres vs tm
  val pre_tm = add_pres (rev is) (pre_def |> concl |> lhs)
  val pre_tm = if is_rec then mk_conj(pre_tm,``(^s_var).clock <> 0``) else pre_tm
  val del_pat = ``Seq (Delete vs) Skip:mini``
  val dels = find_term (can (match_term del_pat)) l |> rator |> rand |> rand
             handle HOL_ERR _ => ``[]:num list``
  val cont_del_pat = ``Seq (Delete vs) Continue:mini``
  val cont_dels = find_term (can (match_term cont_del_pat)) l |> rator |> rand |> rand
                  handle HOL_ERR _ => ``[]:num list``
  val num_pair_pat = ``(n:num,w:'a word)``
  val reg_write_pat = ``reg_write n (w:'a word option):α state -> α state``
  fun add_all_writes ws dels tm = let
    val vs = map (fn v => dest_reg v handle HOL_ERR _ => s_var) ws
    fun add_extra_writes tm = mk_comb(``(delete_vars ^dels):α state -> α state``,tm)
    fun add_writes [] tm = tm
      | add_writes (v::vs) tm = let
          val n = dest_reg v
          in add_writes vs (``reg_write ^n (SOME ^v) ^tm``) end
        handle HOL_ERR _ => let
          val _ = type_of v = ``:num`` orelse fail()
          in add_writes vs (``clock_write ^v ^tm``) end
        handle HOL_ERR _ => let
          val n = get_array_name v
          in add_writes vs (``array_write ^n ^v ^tm``) end
        handle HOL_ERR _ => failwith("add_writes should not break")
    in add_extra_writes (add_writes ws tm) end
  val new_state =
    pairSyntax.mk_anylet ([(out,def |> concl |> lhs)],
      add_all_writes (rev os) dels s_var)
  fun let_inp [] tm = tm
    | let_inp (v::vs) tm = let
          val n = dest_reg v
          val tm = ``let ^v = (^s_var).regs ' ^n in ^tm``
          in let_inp vs tm end
        handle HOL_ERR _ => let
          val n = get_array_name v
          val tm = ``let ^v = (^s_var).arrays ^n in ^tm``
          in let_inp vs tm end
        handle HOL_ERR _ => let
          val _ = type_of v = ``:num`` orelse fail()
          val tm = ``let ^v = (^s_var).clock in ^tm``
          in let_inp vs tm end
        handle HOL_ERR _ => failwith("let_inp should not fail")
  val ii = if is_rec then subst [``l:num``|->``l-1n``] else I
  val new_post = let_inp (rev is) (ii new_state)
  val new_pre = let_inp (rev is) (ii pre_tm)
  val th = MATCH_MP Corr_STRENGTHEN_TERM corr |> SPECL [new_post,new_pre]
  val goal = th |> concl |> dest_imp |> fst

(*
  max_print_depth := 15
*)

  in
    if not is_rec then let
      val lemma = prove(``^goal``,
        CONV_TAC sort_writes_conv
        \\ full_simp_tac std_ss [def] \\ rw []
        \\ REV_FULL_SIMP_TAC std_ss [pre_def,LET_THM]
        \\ full_simp_tac std_ss [LET_THM]
        \\ REV_FULL_SIMP_TAC std_ss [pre_def,LET_THM]
        \\ rpt (pairarg_tac \\ FULL_SIMP_TAC std_ss [] \\ every_case_tac)
        \\ full_simp_tac std_ss [LET_THM] \\ rveq
        \\ REV_FULL_SIMP_TAC std_ss []
        \\ rpt (pairarg_tac \\ FULL_SIMP_TAC std_ss [] \\ every_case_tac)
        \\ asm_rewrite_tac [raw_def,INL_11,INR_11,delete_vars_def,raw_pre_def]
        \\ rpt (pop_assum mp_tac)
        \\ rpt (CHANGED_TAC
             (CONV_TAC (first_let_if_conv
               (SIMP_CONV (srw_ss())
                  [DOMSUB_FAPPLY_THM,FAPPLY_FUPDATE_THM,APPLY_UPDATE_THM]))
              \\ simp_tac std_ss []
              \\ CONV_TAC (first_let_if_conv
               (SIMP_CONV (srw_ss())
                  [DOMSUB_FAPPLY_THM,FAPPLY_FUPDATE_THM,APPLY_UPDATE_THM]))
              \\ simp_tac std_ss [Once LET_THM]))
        \\ fs [] \\ rw []
        \\ TRY (CHANGED_TAC (simp[oneline SND]) \\ TOP_CASE_TAC \\ fs[])
        \\ imp_res_tac single_add_word_imp_0_1
        \\ rw [] \\ TRY eq_tac \\ rw [] \\ fs [true_pres]
        \\ CONV_TAC sort_writes_conv \\ fs []
        \\ CONV_TAC sort_writes_conv \\ fs [true_pres])
      val raw_th = MP th lemma |> SIMP_RULE std_ss [LET_THM]
      val th = raw_th |> CONV_RULE (DEPTH_CONV PairRules.PBETA_CONV THENC
                                    sort_writes_conv)
      val _ = save_thm(name ^ "_corr_thm", raw_th)
      val _ = (all_corrs := th::(!all_corrs))
      in (def,raw_th) end
    else let

      val tm = add_all_writes (rev is) cont_dels ``s0:'a state``
      val r = pairSyntax.mk_pabs(inp,``\s. s = ^tm``)
      val tm = add_all_writes (rev os) dels ``s0:'a state``
      val p = pairSyntax.mk_pabs(out,``\s. s = ^tm``)
      val loop_app_tm = loop_app_def
        |> ISPEC (raw_def |> SPEC_ALL |> concl |> lhs)
        |> ISPEC (raw_pre_def |> SPEC_ALL |> concl |> lhs)
        |> SPEC_ALL |> concl |> lhs |> rator
      val th1 =
        SHORT_TAILREC_SIM
        |> ISPEC (def_tail |> concl |> rand |> rand)
        |> REWRITE_RULE [GSYM def_tail, GSYM pre_tail]
        |> ISPEC loop_app_tm |> SIMP_RULE std_ss [loop_app_EQ,PULL_EXISTS]
        |> SPEC r |> SPEC p
      val goal1 = th1 |> concl |> dest_imp |> fst

      val lemma1 = prove(``^goal1``,
        CONV_TAC sort_writes_conv
        \\ strip_tac \\ TRY (PairCases_on `x`) \\ fs [loop_app_EQ]
        \\ rpt (pairarg_tac \\ full_simp_tac std_ss []) \\ rveq
        \\ rpt TOP_CASE_TAC \\ rveq
        \\ simp_tac std_ss []
        \\ rewrite_tac [raw_def,raw_pre_def,delete_vars_def,dec_clock_thm]
        \\ simp_tac std_ss [PULL_EXISTS,write_simps,FDOM_FUPDATE,IN_INSERT,
                DOMSUB_FAPPLY_THM,FAPPLY_FUPDATE_THM,APPLY_UPDATE_THM,true_pres]
        \\ rpt (CHANGED_TAC
             (CONV_TAC (first_let_if_conv
               (SIMP_CONV (srw_ss())
                  [DOMSUB_FAPPLY_THM,FAPPLY_FUPDATE_THM,APPLY_UPDATE_THM]))
              \\ simp_tac std_ss []
              \\ CONV_TAC (first_let_if_conv
               (SIMP_CONV (srw_ss())
                  [DOMSUB_FAPPLY_THM,FAPPLY_FUPDATE_THM,APPLY_UPDATE_THM]))
              \\ simp_tac std_ss [Once LET_THM]))
        \\ simp_tac (srw_ss()) [DOMSUB_FAPPLY_THM,true_pres,
             FAPPLY_FUPDATE_THM,EXTENSION,APPLY_UPDATE_THM]
        \\ CONV_TAC sort_writes_conv \\ fs [true_pres]
        \\ CONV_TAC sort_writes_conv \\ fs [true_pres])

      val th1 = MP th1 lemma1
      val lemma = prove(``^goal``,
        fs [LET_DEF] \\ rpt strip_tac \\ rw [] \\ fs []
        \\ drule (GEN_ALL th1) \\ fs []
        \\ pairarg_tac \\ fs []
        \\ disch_then (qspecl_then [`s`,`s`] strip_assume_tac) \\ fs []
        \\ rfs [dec_clock_thm])
      val raw_th = MP th lemma |> SIMP_RULE std_ss [LET_THM]
      val th = raw_th |> CONV_RULE (DEPTH_CONV PairRules.PBETA_CONV THENC
                                    sort_writes_conv)
      val _ = save_thm(name ^ "_corr_thm", raw_th)
      val _ = (all_corrs := th::(!all_corrs))
      in (def,raw_th) end
  end;

val const_def = time (first (not o time (can derive_corr_thm)))
                     (all_code_defs |> CONJUNCTS |> rev)
                handle HOL_ERR _ => TRUTH;

val _ = (Teq (concl const_def)) orelse failwith "derive_corr_thm failed";

(*

val mc_fac_init_corr = snd (derive_corr_thm mc_fac_init_code_def);
val mc_fac_final_corr = snd (derive_corr_thm mc_fac_final_code_def);

Theorem mc_fac_corr:
   Corr mc_fac_code s
     (INR
        (let (l,r1) = mc_fac (s.clock-1,s.regs ' 1) in
           delete_vars [3;0;2] (clock_write l (reg_write 1 (SOME r1) s))))
     (1 ∈ FDOM s.regs ∧ mc_fac_pre (s.clock-1,s.regs ' 1) ∧ s.clock <> 0)
Proof
  all_tac
QED

val th = let
  val raw_th = mc_fac_corr |> SIMP_RULE std_ss [LET_THM]
  val th = raw_th |> CONV_RULE (DEPTH_CONV PairRules.PBETA_CONV THENC
                                sort_writes_conv)
  val _ = (all_corrs := th::(!all_corrs))
  in th end

val mc_use_fac_corr = snd (derive_corr_thm mc_use_fac_code_def);

*)

(* connecting all the theormes *)

val iop_lemma =
  mc_multiwordTheory.mc_iop_thm
    |> SIMP_RULE std_ss [GSYM PULL_EXISTS] |> UNDISCH_ALL

val lemma = METIS_PROVE [] ``b /\ c <=> b /\ (b ==> c)``

val lemma2 = multiwordTheory.mwi_op_thm |> Q.SPECL [`iop`,`i1`,`i2`]

Theorem i2mw_NOT_NIL[local]:
    SND (i2mw i2) ≠ [] <=> i2 <> 0
Proof
  fs [multiwordTheory.i2mw_def,Once multiwordTheory.n2mw_def]
  \\ rw [] \\ Cases_on `i2` \\ fs [] \\ intLib.COOPER_TAC
QED

Theorem mw_ok_SND_i2mw[local]:
    mw_ok (SND (i2mw fg))
Proof
  fs [multiwordTheory.i2mw_def,multiwordTheory.mw_ok_n2mw]
QED

Theorem code_subset_refl[local]:
    !cs. code_subset cs cs
Proof
  fs [code_subset_def,FORALL_PROD]
QED

val mc_iop_corr_thm = fetch "-" "mc_iop_corr_thm"

Theorem evaluate_mc_iop =
  mc_iop_corr_thm
  |> REWRITE_RULE [Corr_def] |> UNDISCH_ALL
  |> MATCH_MP compile_thm
  |> SIMP_RULE (srw_ss()) [SIMP_RULE std_ss [] (EVAL ``syntax_ok mc_iop_code``)]
  |> SPEC_ALL |> REWRITE_RULE [GSYM AND_IMP_INTRO]
  |> DISCH_ALL
  |> Q.GEN `s`
  |> Q.SPEC `<| clock := ck;
                regs := ((FEMPTY |+ (0,mc_header (s,xs)))
                                 |+ (1,mc_header (t,ys)))
                                 |+ (3,int_op_rep iop);
                arrays := (In1 =+ xs) ((In2 =+ ys) (K zs)) |>`
  |> Q.INST [`i`|->`1`,`i1`|->`i'`]
  |> SIMP_RULE (srw_ss()) [FAPPLY_FUPDATE_THM,APPLY_UPDATE_THM,
       EVAL ``mc_iop_code = LoopBody body``]
  |> REWRITE_RULE [UNDISCH_ALL mc_multiwordTheory.mc_iop_thm]
  |> (fn th => MATCH_MP th (CONJUNCT1 iop_lemma))
  |> UNDISCH_ALL
  |> CONJ (CONJUNCT2 iop_lemma)
  |> SIMP_RULE std_ss [PULL_EXISTS]
  |> ONCE_REWRITE_RULE [lemma]
  |> SIMP_RULE std_ss []
  |> REWRITE_RULE [GSYM lemma]
  |> REWRITE_RULE [GSYM CONJ_ASSOC]
  |> DISCH_ALL
  |> Q.INST [`p9`|->`Return 0 [0]`]
  |> Q.INST [`s`|->`FST ((i2mw i1): bool # 'a word list)`,
             `xs`|->`SND (i2mw i1: bool # 'a word list)`,
             `t`|->`FST (i2mw i2: bool # 'a word list)`,
             `ys`|->`SND (i2mw i2: bool # 'a word list)`]
  |> DISCH (lemma2 |> concl |> rand)
  |> SIMP_RULE std_ss [PAIR]
  |> (fn th => MATCH_MP th (lemma2 |> UNDISCH))
  |> DISCH_ALL |> SIMP_RULE std_ss [i2mw_NOT_NIL]
  |> Q.INST [`t0`|->`t`,`t1`|->`t`]
  |> SIMP_RULE std_ss [mw_ok_SND_i2mw,GSYM AND_IMP_INTRO]
  |> UNDISCH_ALL |> DISCH_ALL
  |> Q.INST [`cs`|->`(n+1n,[])`]
  |> INST_TYPE [``:'b``|->``:num``]
  |> Q.INST [`cs1`|->`cs`]
  |> Q.INST [`cs2`|->`cs`]
  |> SIMP_RULE std_ss [code_subset_refl]
  |> Q.GENL [`i1`,`i2`,`l'`,`frame`,`zs`,`t`,`ret_val`,
             `n`,`l`,`iop`,`p1`,`l1`,`i'`,`cs`]
