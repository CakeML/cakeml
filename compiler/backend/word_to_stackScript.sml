(*
  This compiler phase maps wordLang programs into stackLang
  programs. The most complicated part is the handling of spilled
  variables in conjunction with function calls. This compiler phase
  also introduces the so called bitmaps that the garbage collector
  uses to known which variables it should treat as roots in a given
  stack frame.
*)
Theory word_to_stack
Ancestors
  wordLang parmove
Libs
  preamble

(* bitmaps_length stores the current length of the bitmaps *)
Datatype:
  config = <| bitmaps_length: num ;
                              stack_frame_size : num |-> num |>
End

(* -- *)

(* Here k = number of registers
    and f = size of stack frame
    and f' = number of slots in stack frame (= f - bitmap_size)
    and kf = (k,f,f') *)

Definition wReg1_def:
  wReg1 r (k,f,f':num) =
    let r = r DIV 2 in
      if r < k then ([],r) else ([(k,f-1 - (r - k))],k:num)
End

Definition wReg2_def:
  wReg2 r (k,f,f':num) =
    let r = r DIV 2 in
      if r < k then ([],r) else ([(k+1,f-1 - (r - k))],k+1:num)
End

Definition wRegWrite1_def:
  wRegWrite1 g r (k,f,f':num) =
    let r = r DIV 2 in
      if r < k then g r else Seq (g k) (StackStore k (f-1 - (r - k)))
End

Definition wRegWrite2_def:
  wRegWrite2 g r (k,f,f':num) =
    let r = r DIV 2 in
      if r < k then g r else Seq (g (k+1)) (StackStore (k+1) (f-1 - (r - k)))
End

Definition wStackLoad_def:
  (wStackLoad [] x = x) /\
  (wStackLoad ((r,i)::ps) x = Seq (StackLoad r i) (wStackLoad ps x))
End

Definition wStackStore_def:
  (wStackStore [] x = x) /\
  (wStackStore ((r,i)::ps) x = Seq (wStackStore ps x) (StackStore r i))
End

Definition wMoveSingle_def:
  wMoveSingle (x,y) (k,f,f':num) =
    case (x,y) of
    | (INL r1, INL r2) => Inst (Arith (Binop Or r1 r2 (Reg r2)))
    | (INL r1, INR r2) => StackLoad r1 (f-1 - (r2 - k))
    | (INR r1, INL r2) => StackStore r2 (f-1 - (r1 - k))
    | (INR r1, INR r2) => Seq (StackLoad k (f-1 - (r2 - k)))
                              (StackStore k (f-1 - (r1 - k)))
End

Definition wMoveAux_def:
  (wMoveAux [] kf = Skip) /\
  (wMoveAux [xy] kf = wMoveSingle xy kf) /\
  (wMoveAux (xy::xys) kf = Seq (wMoveSingle xy kf) (wMoveAux xys kf))
End

Definition format_var_def:
  (format_var k NONE = INL (k+1)) /\
  (format_var k (SOME x) = if x < k:num then INL x else INR x)
End

Definition wMove_def:
  wMove xs (k,f:num,f':num) =
    wMoveAux (MAP (format_var k ## format_var k) (parmove (MAP (DIV2 ## DIV2) xs))) (k,f,f')
End

Definition wInst_def:
  (wInst aw ((Const n c):inst) kf =
    wRegWrite1 (\n. Inst (Const n c)) n kf) /\
  (wInst aw (Arith (Binop bop n1 n2 (Imm imm))) kf =
    let (l,n2) = wReg1 n2 kf in
    wStackLoad l
      (wRegWrite1 (\n1. Inst (Arith (Binop bop n1 n2 (Imm imm)))) n1 kf)) /\
  (wInst aw (Arith (Binop bop n1 n2 (Reg n3))) kf =
    let (l,n2) = wReg1 n2 kf in
    let (l',n3) = wReg2 n3 kf in
    wStackLoad (l++l')
      (wRegWrite1 (\n1. Inst (Arith (Binop bop n1 n2 (Reg n3)))) n1 kf)) /\
  (wInst aw (Arith (Shift sh n1 n2 (Imm imm))) kf =
    let (l,n2) = wReg1 n2 kf in
    wStackLoad l
      (wRegWrite1 (\n1. Inst (Arith (Shift sh n1 n2 (Imm imm)))) n1 kf)) /\
  (wInst aw (Arith (Shift sh n1 n2 (Reg n3))) kf =
    let (l,n2) = wReg1 n2 kf in
    let (l',n3) = wReg2 n3 kf in
    wStackLoad (l++l')
      (wRegWrite1 (\n1. Inst (Arith (Shift sh n1 n2 (Reg n3)))) n1 kf)) /\
  (wInst aw (Arith (Div n1 n2 n3)) kf =
    let (l,n2) = wReg1 n2 kf in
    let (l',n3) = wReg2 n3 kf in
    wStackLoad (l++l')
      (wRegWrite1 (\n1. Inst (Arith (Div n1 n2 n3))) n1 kf)) ∧
  (wInst aw (Arith (AddCarry n1 n2 n3 n4)) kf =
    let (l,n2) = wReg1 n2 kf in
    let (l',n3) = wReg2 n3 kf in
    wStackLoad (l++l')
      (wRegWrite1 (\n1. Inst (Arith (AddCarry n1 n2 n3 n4))) n1 kf)) /\
  (wInst aw (Arith (AddOverflow n1 n2 n3 n4)) kf =
    let (l,n2) = wReg1 n2 kf in
    let (l',n3) = wReg2 n3 kf in
    wStackLoad (l++l')
      (wRegWrite1 (\n1. Inst (Arith (AddOverflow n1 n2 n3 n4))) n1 kf)) /\
  (wInst aw (Arith (SubOverflow n1 n2 n3 n4)) kf =
    let (l,n2) = wReg1 n2 kf in
    let (l',n3) = wReg2 n3 kf in
    wStackLoad (l++l')
      (wRegWrite1 (\n1. Inst (Arith (SubOverflow n1 n2 n3 n4))) n1 kf)) /\
  (wInst aw (Arith (IMul n1 n2 n3 n4)) kf =
    let (l,n2) = wReg1 n2 kf in
    let (l',n3) = wReg2 n3 kf in
    wStackLoad (l++l')
      (wRegWrite1 (\n1. Inst (Arith (IMul n1 n2 n3 n4))) n1 kf)) /\
  (wInst aw (Arith (IDiv n1 n2 n3 n4)) kf =
    (* n1 = n3 = 0, n2 = 6; only the divisor can spill. *)
    let (l,n4) = wReg1 n4 kf in
    wStackLoad l
      (Inst (Arith (IDiv 0 3 0 n4)))) /\
  (wInst aw (Arith (LongMul n1 n2 n3 n4)) kf =
    (*n1 = 2, n2 = 0, n3 = 0, n4 = 1 no spills necessary*)
      (Inst (Arith (LongMul 3 0 0 2)))) /\
  (wInst aw (Arith (LongDiv n1 n2 n3 n4 n5)) kf =
    (*n1 = 0, n2 = 2, n3 = 2, n4 = 0 no spills necessary*)
    let (l,n5) = wReg1 n5 kf in
    wStackLoad l
      (Inst (Arith (LongDiv 0 3 3 0 n5)))) /\
  (wInst aw (Mem Load n1 (Addr n2 offset)) kf =
    let (l,n2) = wReg1 n2 kf in
    wStackLoad l
      (wRegWrite1 (\n1. Inst (Mem Load n1 (Addr n2 offset))) n1 kf)) /\
  (wInst aw (Mem Store n1 (Addr n2 offset)) kf =
    let (l1,n2) = wReg1 n2 kf in
    let (l2,n1) = wReg2 n1 kf in
      wStackLoad (l1 ++ l2)
        (Inst (Mem Store n1 (Addr n2 offset)))) /\
  (wInst aw (Mem Load8 n1 (Addr n2 offset)) kf =
    let (l,n2) = wReg1 n2 kf in
    wStackLoad l
      (wRegWrite1 (\n1. Inst (Mem Load8 n1 (Addr n2 offset))) n1 kf)) /\
  (wInst aw (Mem Store8 n1 (Addr n2 offset)) kf =
    let (l1,n2) = wReg1 n2 kf in
    let (l2,n1) = wReg2 n1 kf in
      wStackLoad (l1 ++ l2)
        (Inst (Mem Store8 n1 (Addr n2 offset)))) /\
  (wInst aw (Mem Load32 n1 (Addr n2 offset)) kf =
    let (l,n2) = wReg1 n2 kf in
    wStackLoad l
      (wRegWrite1 (\n1. Inst (Mem Load32 n1 (Addr n2 offset))) n1 kf)) /\
  (wInst aw (Mem Store32 n1 (Addr n2 offset)) kf =
    let (l1,n2) = wReg1 n2 kf in
    let (l2,n1) = wReg2 n1 kf in
      wStackLoad (l1 ++ l2)
        (Inst (Mem Store32 n1 (Addr n2 offset)))) /\
  (wInst aw (FP (FPLess r f1 f2)) kf =
    wRegWrite1 (\r. Inst (FP (FPLess r f1 f2))) r kf) /\
  (wInst aw (FP (FPLessEqual r f1 f2)) kf =
    wRegWrite1 (\r. Inst (FP (FPLessEqual r f1 f2))) r kf) /\
  (wInst aw (FP (FPEqual r f1 f2)) kf =
    wRegWrite1 (\r. Inst (FP (FPEqual r f1 f2))) r kf) /\
  (wInst aw (FP (FPMovToReg r1 r2 d)) kf =
    if aw = Arch64 then
      wRegWrite1 (λr1. Inst (FP (FPMovToReg r1 0 d))) r1 kf
    else
      wRegWrite2 (λr2. wRegWrite1 (λr1. Inst(FP (FPMovToReg r1 r2 d))) r1 kf) r2 kf) /\
  (wInst aw (FP (FPMovFromReg d r1 r2)) kf =
    let (l,n1) = wReg1 r1 kf in
    let (l',n2) =
      if aw = Arch64 then ([],0)
      else wReg2 r2 kf in
    wStackLoad (l++l')
      (Inst (FP (FPMovFromReg d n1 n2)))) /\
  (wInst aw (FP f) kf = Inst (FP f)) /\ (*pass through the ones that don't use int registers *)
  (wInst aw _ kf = Inst Skip)
End

Definition wShareInst_def:
  (wShareInst Load v (Addr ad offset) kf =
    let (l,n2) = wReg1 ad kf in
    wStackLoad l
      (wRegWrite1 (\r. ShMemOp Load r (Addr n2 offset)) v kf)) /\
  (wShareInst Load8 v (Addr ad offset) kf =
    let (l,n2) = wReg1 ad kf in
    wStackLoad l
      (wRegWrite1 (\r. ShMemOp Load8 r (Addr n2 offset)) v kf)) /\
  (wShareInst Load16 v (Addr ad offset) kf =
    let (l,n2) = wReg1 ad kf in
    wStackLoad l
      (wRegWrite1 (\r. ShMemOp Load16 r (Addr n2 offset)) v kf)) /\
  (wShareInst Load32 v (Addr ad offset) kf =
    let (l,n2) = wReg1 ad kf in
    wStackLoad l
      (wRegWrite1 (\r. ShMemOp Load32 r (Addr n2 offset)) v kf)) /\
  (wShareInst Store v (Addr ad offset) kf =
    let (l1,n2) = wReg1 ad kf in
    let (l2,n1) = wReg2 v kf in
    wStackLoad (l1 ++ l2)
      (ShMemOp Store n1 (Addr n2 offset))) /\
  (wShareInst Store8 v (Addr ad offset) kf =
    let (l1,n2) = wReg1 ad kf in
    let (l2,n1) = wReg2 v kf in
    wStackLoad (l1 ++ l2)
      (ShMemOp Store8 n1 (Addr n2 offset))) /\
  (wShareInst Store16 v (Addr ad offset) kf =
    let (l1,n2) = wReg1 ad kf in
    let (l2,n1) = wReg2 v kf in
    wStackLoad (l1 ++ l2)
      (ShMemOp Store16 n1 (Addr n2 offset))) /\
  (wShareInst Store32 v (Addr ad offset) kf =
    let (l1,n2) = wReg1 ad kf in
    let (l2,n1) = wReg2 v kf in
    wStackLoad (l1 ++ l2)
      (ShMemOp Store32 n1 (Addr n2 offset)))
End

Definition bits_to_word_def:
  (bits_to_word [] = 0n) /\
  (bits_to_word (T::xs) = (2 * bits_to_word xs + 1)) /\
  (bits_to_word (F::xs) = (2 * bits_to_word xs))
End

Definition word_list_def:
  word_list (xs:bool list) d =
    if LENGTH xs <= d \/ (d = 0) then [bits_to_word xs]
    else bits_to_word (TAKE d xs ++ [T]) :: word_list (DROP d xs) d
Termination
  WF_REL_TAC `measure (LENGTH o FST)`
  \\ fs [LENGTH_DROP] \\ DECIDE_TAC
End

Definition write_bitmap_def:
  (write_bitmap bits (live:num |-> unit) k f'):num list =
    let names = MAP (\(r,y). (f' -1) - (r DIV 2 - k)) (toAList (fmap_to_spt live)) in
      word_list (GENLIST (\x. MEM x names) f' ++ [T]) (bits - 1)
End

Definition insert_bitmap_def:
  insert_bitmap (ws:num list) (data,data_len) =
    let l = LENGTH ws in
      ((Append data (List ws), data_len + l), data_len)
End

Definition wLive_def:
  wLive bits (live:cutsets) (bitmaps:num app_list # num) (k,f:num,f':num) =
    if f = 0 then (Skip,bitmaps)
    else
      let (new_bitmaps,i) = insert_bitmap (write_bitmap bits (SND live) k f') bitmaps in
        (Seq (Inst (Const k (&(i+1)))) (StackStore k 0):stackLang$prog,new_bitmaps)
End

Definition SeqStackFree_def:
  SeqStackFree n p = if n = 0 then p else Seq (StackFree n) p
End

Definition call_dest_def:
  (call_dest (SOME pos) args kf = (Skip, INL pos)) /\
  (call_dest NONE args kf =
     if LENGTH args = 0
       then (Skip, INL raise_stub_location) (* this case can never occur, raise_stub_location is convenient *)
       else
       let (x1,r) = wReg2 (LAST args) kf in
         (wStackLoad x1 Skip, INR r))
End

Definition stack_arg_count_def:
  stack_arg_count (dest:num + num) arg_count k =
    case dest of
    | INL _ => (arg_count - k:num)
    | INR _ => ((arg_count - 1) - k:num)
End

Definition stack_free_def:
  stack_free dest arg_count (k,f,f':num) =
    f - stack_arg_count dest arg_count k
End

Definition stack_move_def:
  (stack_move 0 start offset i p = p) /\
  (stack_move (SUC n) start offset i p =
     Seq (stack_move n (start+1) offset i p)
         (Seq (StackLoad i (start+offset)) (StackStore i start)))
End

Definition StackArgs_def:
  StackArgs dest arg_count (k,f,f':num) =
    let n = stack_arg_count dest arg_count k in
      stack_move n 0 f k (StackAlloc n)
End

(* Unverified x64 perf-mode instrumentation.

   The idea is to "simulate" CakeML's call stack by pushing the return address
   and the frame pointer to the C stack, popping it when the call returns.
   This allows ‘perf record --call-graph fp’ to walk CakeML stack traces.

   Due to the presence of exceptions, we need to additionally (re)store the
   base pointer and stack pointer (see PushHandler and raise_stub).
 *)

(* x64_config$x64_names: 14 → 4 = RSP *)
Definition perf_rsp_def:
  perf_rsp = 14n
End

(* x64_config$x64_names: 15 → 5 = RBP (HOL's x64Script.sml) *)
Definition perf_rbp_def:
  perf_rbp = 15n
End

Definition perf_call_prefix_def:
  perf_call_prefix l1 l2 k =
    list_Seq [
      (* k := return address *)
      LocValue k l1 l2 ;
      (* Write the new frame's slots BELOW perf_rsp first; do not adjust
         perf_rsp yet, so perf's fp-walker still sees the old (valid) frame
         while the new one is being built. After the final Sub, the layout
         will be (perf_rsp)=old_rbp, 8(perf_rsp)=ret_addr. *)
      Inst (Mem Store k       (Addr perf_rsp (-8))) ;
      Inst (Mem Store perf_rbp (Addr perf_rsp (-16))) ;
      (* Atomically commit the new frame, then sync perf_rbp := perf_rsp. *)
      Inst (Arith (Binop Sub perf_rsp perf_rsp (Imm 16))) ;
      Inst (Arith (Binop Or perf_rbp perf_rsp (Reg perf_rsp)))
    ] : stackLang$prog
End

Definition perf_call_suffix_def:
  perf_call_suffix =
    list_Seq [
      (* pop saved %rbp *)
      Inst (Mem Load perf_rbp (Addr perf_rsp 0)) ;
      (* discard both slots (saved-rbp + ret_addr) in one atomic step *)
      Inst (Arith (Binop Add perf_rsp perf_rsp (Imm 16)))
    ] : stackLang$prog
End

(* The registers live at a call, return or raise that passes the
   wordLang variables vs: the registers of those that are not stack
   variables, and in perf mode the two perf registers. *)
Definition live_regs_def:
  live_regs perf (k:num) (vs:num list) : num |-> unit =
    let rs = FILTER (λr. r < k) (MAP (λv. v DIV 2) vs) in
      alist_to_fmap (MAP (λr. (r,())) (if perf then perf_rsp :: perf_rbp :: rs else rs))
End

Definition handler_slots_def:
  handler_slots perf = if perf then 5n else 3n
End

Definition StackHandlerArgs_def:
  StackHandlerArgs perf dest arg_count (k,f,f':num) =
    StackArgs dest arg_count (k, f + handler_slots perf, f' + handler_slots perf)
End

Definition PushHandler_def:
  PushHandler perf l1 l2 (k:num,f:num,f':num) =
    Seq (StackAlloc (handler_slots perf))
   (Seq (Inst (Const k 1))
   (Seq (StackStore k 0)
   (Seq (LocValue k l1 l2)
   (Seq (StackStore k 1)
   (Seq (Get k Handler)
   (Seq (StackStore k 2)
   (Seq (if perf then
           list_Seq [
             (* slot 3: saved %rsp *)
             Inst (Arith (Binop Or k perf_rsp (Reg perf_rsp))) ;
             StackStore k 3 ;
             (* slot 4: saved %rbp *)
             Inst (Arith (Binop Or k perf_rbp (Reg perf_rbp))) ;
             StackStore k 4
           ]
         else Skip)
   (Seq (StackGetSize k)
        (Set Handler k)))))))))
End

Definition PopHandler_def:
  PopHandler perf (k:num,f:num,f':num) prog =
   Seq (StackLoad k 2)
  (Seq (Set Handler k)
  (Seq (StackFree (handler_slots perf))
  prog))
End

Definition chunk_to_bits_def:
  chunk_to_bits ([]:(bool # int) list) = 1n ∧
  chunk_to_bits ((b,w)::ws) =
    let res = 2 * chunk_to_bits ws in
      if b then res + 1 else res
End

Definition chunk_to_bitmap_def:
  chunk_to_bitmap bits ws =
    chunk_to_bits ws :: MAP (\(_,w). Num (w % &(2 ** bits))) ws
End

Definition const_words_to_bitmap_def:
  (const_words_to_bitmap bits (ws:(bool # int) list) (ws_len:num):num list) =
    if ws_len < (bits - 1) ∨ (bits - 1) = 0
    then chunk_to_bitmap bits ws
    else
      let h = TAKE (bits - 1) ws in
      let t = DROP (bits - 1) ws in
        chunk_to_bitmap bits h ++ const_words_to_bitmap bits t (ws_len - (bits - 1))
End

(* Store a large constant in the second temporary *)

(*
0                f-1 0    ...   g-1
| ----------(---)|   |----------|----stack---|
            ^
      values returned on stack
*)

(* Stack slots used in multi-arg return *)
Definition num_stack_ret_def:
  num_stack_ret k (vs:num list) =
  LENGTH vs + 1 - k
End

(* Number of slots to free by callee *)
Definition skip_free_def:
  skip_free (k,f,f':num) vs =
    f - num_stack_ret k vs
End

(* Caller copying from the previous stack frame into its own *)
Definition copy_ret_aux_def:
  (copy_ret_aux k f n =
    if n = 0 then Skip
    else
      let n' = n-1 in
      list_Seq
      [
        StackLoad k n';
        StackStore k (n'+f);
        copy_ret_aux k f n'
      ]
  )
End

Definition copy_ret_def:
  copy_ret perf is_handle (k,f,f':num) vs kont =
  let n = num_stack_ret k vs in
  if n = 0 then kont
  else Seq
      (copy_ret_aux k (if is_handle then f + handler_slots perf else f) n)
      (SeqStackFree n kont)
End

(* Return should be 2,4,6,...,2k,2k+1,... *)
Definition comp_def:
  (comp conf perf (Skip:wordLang$prog) bs kf = (Skip:stackLang$prog,bs)) /\
  (comp conf perf (Move _ xs) bs kf = (wMove xs kf,bs)) /\
  (comp conf perf (Inst i) bs kf = (wInst (arch_wordsize conf.ISA) i kf,bs)) /\
  (comp conf perf (Return v1 vs) bs kf =
     let (xs,x) = wReg1 v1 kf in
       (wStackLoad xs (SeqStackFree (skip_free kf vs)
          (Return x (live_regs perf (FST kf) vs))),bs)) /\
  (comp conf perf (Raise v) bs kf =
     (Call NONE (INL raise_stub_location) NONE (live_regs perf (FST kf) [v]),bs)) /\
  (comp conf perf (OpCurrHeap b dst src) bs kf =
     let (xs,src_r) = wReg1 src kf in
       (wStackLoad xs (wRegWrite1 (\dst_r. OpCurrHeap b dst_r src_r) dst kf),bs)) /\
  (comp conf perf (Tick) bs kf = (Tick,bs)) /\
  (comp conf perf (Break k) bs kf = (Break k,bs)) /\
  (comp conf perf (Continue k) bs kf = (Continue k,bs)) /\
  (comp conf perf (MustTerminate p1) gs kf = comp conf perf p1 gs kf) /\
  (comp conf perf (Seq p1 p2) bs kf =
     let (q1,bs) = comp conf perf p1 bs kf in
     let (q2,bs) = comp conf perf p2 bs kf in
       (Seq q1 q2,bs)) /\
  (comp conf perf (If cmp r ri p1 p2) bs kf =
     let (x1,r') = wReg1 r kf in
     let (q1,bs) = comp conf perf p1 bs kf in
     let (q2,bs) = comp conf perf p2 bs kf in
     case ri of
       Reg r =>
         let (x2,n) = wReg2 r kf in
          (wStackLoad (x1++x2) (If cmp r' (Reg n) q1 q2),bs)
     | Imm i =>
        if conf.valid_imm (INR cmp) i then
          (wStackLoad x1 (If cmp r' (Imm i) q1 q2),bs)
        else
          let r = FST kf + 1 in
          (Seq
            (const_inst r i)
            (wStackLoad x1 (If cmp r' (Reg r) q1 q2)),bs)) /\
  (comp conf perf (Loop _ p1 _) bs kf =
     let (q1,bs) = comp conf perf p1 bs kf in
       (Loop q1,bs)) /\
  (comp conf perf (Set name exp) bs kf =
    if name = BitmapBase then (Skip,bs) (*Impossible*)
    else
     case exp of
     | Var n => let (x1,r') = wReg1 n kf in (wStackLoad x1 (Set name r'),bs)
     | _ => (Skip,bs) (* impossible *)) /\
  (comp conf perf (Get n name) bs kf =
     (wRegWrite1 (\r. Get r name) n kf,bs)) /\
  (comp conf perf (Call ret dest args handler) bs kf =
     let (q0,dest) = call_dest dest args kf in
     case ret of
     | NONE => (Seq q0 (SeqStackFree (stack_free dest (LENGTH args) kf)
                 (Call NONE dest NONE (live_regs perf (FST kf) args))),bs)
     | SOME (vs, live, ret_code, l1, l2) =>
         let (q1,bs) = wLive (isa_bits conf) live bs kf in
         let (q2,bs) = comp conf perf ret_code bs kf in
         let pre = if perf then perf_call_prefix l1 l2 (FST kf) else Skip in
         let suf = if perf then perf_call_suffix else Skip in
           case handler of
           | NONE =>
             let q3 = Seq suf (copy_ret perf F kf vs q2) in
               (Seq q0
                 (Seq q1
                   (Seq (StackArgs dest (LENGTH args + 1) kf)
                     (Seq pre
                       (Call (SOME (q3,0,l1,l2)) dest NONE
                          (live_regs perf (FST kf) args))))),
                bs)
           | SOME (handle_var, handle_code, h1, h2) =>
             let q3 = Seq suf (copy_ret perf T kf vs (PopHandler perf kf q2)) in
             let (q4,bs) = comp conf perf handle_code bs kf in
               (Seq q0
                  (Seq q1
                    (Seq (PushHandler perf h1 h2 kf)
                      (Seq (StackHandlerArgs perf dest (LENGTH args + 1) kf)
                        (Seq pre
                          (Call (SOME (q3,0,l1,l2)) dest (SOME (q4,h1,h2))
                             (live_regs perf (FST kf) args)))))),
                bs)) /\
  (comp conf perf (Alloc r live) bs kf =
     let (q1,bs) = wLive (isa_bits conf) live bs kf in
       (Seq q1 (Alloc 1),bs)) /\
  (comp conf perf (StoreConsts a b c d ws) bs kf =
     let (new_bs,i) = insert_bitmap (const_words_to_bitmap (isa_bits conf) ws (LENGTH ws)) bs in
       (Seq (Inst (Const 1 (&i)))
            (StoreConsts (FST kf) (FST kf + 1) (SOME store_consts_stub_location)),new_bs)) /\
  (comp conf perf (LocValue r l1) bs kf = (wRegWrite1 (λr. LocValue r l1 0) r kf,bs)) /\
  (comp conf perf (Install r1 r2 r3 r4 r5 live) bs kf =
    let (l4,r4) = wReg1 r4 kf in
    let (l5,r5) = wReg2 r5 kf in
      (wStackLoad (l4++l5)
         (Install (r1 DIV 2) (r2 DIV 2) (r3 DIV 2) r4 r5 0),bs)) /\
  (comp conf perf (DataBufferWrite r1 r2) bs kf =
    let (l1,r1) = wReg1 r1 kf in
    let (l2,r2) = wReg2 r2 kf in
      (wStackLoad (l1++l2) (DataBufferWrite r1 r2),bs)) /\
  (comp conf perf (FFI i r1 r2 r3 r4 live) bs kf = (FFI i (r1 DIV 2) (r2 DIV 2)
                                                (r3 DIV 2) (r4 DIV 2) 0,bs)) /\
  (comp conf perf (ShareInst op v exp) bs kf =
   (case exp_to_addr exp of
      NONE => (Skip, bs)
    | SOME addr => wShareInst op v addr kf,bs)) /\
  (comp conf perf (wordLang$PtrEq dst v1 v2 tw fw) bs kf =
    let (l1,r1) = wReg1 v1 kf in
    let (l2,r2) = wReg2 v2 kf in
      (wStackLoad (l1++l2)
        (wRegWrite1 (\dst_r. If Equal r1 (Reg r2)
                               (const_inst dst_r tw)
                               (const_inst dst_r fw)) dst kf),bs)) /\
  (comp conf perf (wordLang$Halt w) bs kf = (stackLang$Halt w,bs)) /\
  (comp conf perf _ bs kf = (Skip,bs) (* impossible *))
End

Definition raise_stub_def:
  raise_stub perf k =
     Seq (Get k Handler)
    (Seq (StackSetSize k)
    (Seq (if perf then
            list_Seq [
              (* restore %rsp from slot 3 *)
              StackLoad k 3 ;
              Inst (Arith (Binop Or perf_rsp k (Reg k))) ;
              (* restore %rbp from slot 4 *)
              StackLoad k 4 ;
              Inst (Arith (Binop Or perf_rbp k (Reg k)))
            ]
          else Skip)
    (Seq (StackLoad k 2) (* next handler *)
    (Seq (Set Handler k)
    (Seq (StackLoad k 1) (* handler pc *)
    (Seq (StackFree (handler_slots perf))
         (Raise k (live_regs perf k [2]))))))))
End

Definition store_consts_stub_def:
  store_consts_stub k =
    Seq (StoreConsts k (k+1) NONE) (Return 0 (store_consts_live (k+1)))
End

(*stack args are in wordLang vars 0,2,4,...,2*(k-1), 2*k , ...*)
(*2*k and above are "stack" variables*)
(*We always allocate enough space for the maximum stack var*)
Definition compile_prog_def:
  compile_prog asm_conf perf (prog:wordLang$prog) arg_count reg_count bitmaps =
    let stack_arg_count = arg_count - reg_count in
    let stack_var_count = MAX ((max_var (isa_bits asm_conf) prog DIV 2 + 1)- reg_count) stack_arg_count in
    let f = if stack_var_count = 0 then 0 else stack_var_count + 1 in
    let (q1,bitmaps) = comp asm_conf perf prog bitmaps (reg_count,f,stack_var_count) in
      (Seq (StackAlloc (f - stack_arg_count)) q1, f, bitmaps)
End

Definition compile_word_to_stack_def:
  (compile_word_to_stack asm_conf perf k ([]:(num # num # wordLang$prog # metadata) list) bitmaps = ([],[],bitmaps)) /\
  (compile_word_to_stack asm_conf perf k ((i,n,p,md)::progs) bitmaps =
     let (prog,f,bitmaps) = compile_prog asm_conf perf p n k bitmaps in
     let (progs,fs,bitmaps) = compile_word_to_stack asm_conf perf k progs bitmaps in
       ((i,prog,md)::progs,f::fs,bitmaps))
End

Definition compile_def:
  compile asm_conf perf progs =
    let k = asm_conf.reg_count - (5+LENGTH asm_conf.avoid_regs) in
    (* Since we increase the slots for the handler when perf=T, we need to
       update the bitmap to ensure that GC leaves the new entries alone. *)
    let init_bitmaps =
        if perf then (List [16n], 1n) else (List [4n], 1n) in
    let (progs,fs,bitmaps) = compile_word_to_stack asm_conf perf k progs init_bitmaps in
    let sfs = alist_to_fmap (MAP (λ((i,_,_),n). (i,n)) (ZIP (progs,fs))) in
      (append (FST bitmaps),
       <| bitmaps_length := SND bitmaps;
          stack_frame_size := sfs |>, 0::fs,
       (raise_stub_location,raise_stub perf k,
          Metadata (implode "_Raise") [Stub]) ::
       (store_consts_stub_location,store_consts_stub k,
          Metadata (implode "_StoreConsts") [Stub]) ::
       progs)
End

Definition stub_names_def:
  stub_names () = [
    (raise_stub_location,        implode "_Raise");
    (store_consts_stub_location, implode "_StoreConsts")]
End
