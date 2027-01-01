(*
  Compilation from loopLang to wordLang.
*)
Theory loop_to_word
Ancestors
  loopLang wordLang integer_word backend_common[qualified]
Libs
  preamble

Definition find_var_def:
  find_var ctxt v =
    case lookup v ctxt of
    | NONE => 0
    | SOME n => (n:num)
End

Definition find_reg_imm_def:
  (find_reg_imm ctxt (Imm w) = Imm w) ∧
  (find_reg_imm ctxt (Reg n) = Reg (find_var ctxt n))
End

Definition comp_exp_def :
  (comp_exp ctxt (loopLang$Const w) = wordLang$Const w) /\
  (comp_exp ctxt (Var n) = Var (find_var ctxt n)) /\
  (comp_exp ctxt (Lookup m) = Lookup (Temp m)) /\
  (comp_exp ctxt (BaseAddr) = Lookup CurrHeap) /\
  (comp_exp ctxt (TopAddr) = Op Add [Lookup CurrHeap; Shift Lsl (Lookup HeapLength) (Const 1)]) /\
  (comp_exp ctxt (Load exp) = Load (comp_exp ctxt exp)) /\
  (comp_exp ctxt (Shift s exp1 exp2) = Shift s (comp_exp ctxt exp1) (comp_exp ctxt exp2)) /\
  (comp_exp ctxt (Op op wexps) =
   let wexps = MAP (comp_exp ctxt) wexps in
   Op op wexps)
Termination
  WF_REL_TAC ‘measure (loopLang$exp_size o SND)’ >>
  rw [] >>
  rename [‘MEM x xs’] >>
  Induct_on ‘xs’ >> fs [] >>
  fs [loopLangTheory.exp_size_def] >>
  rw [] >> fs []
End

Definition toNumSet_def:
  toNumSet [] = LN ∧
  toNumSet (n::ns) = insert n () (toNumSet ns)
End

Definition fromNumSet_def:
  fromNumSet t = MAP FST (toAList t)
End

Definition mk_new_cutset_def:
  mk_new_cutset ctxt (l:num |-> unit) =
    fmap_list_insert (0::MAP (find_var ctxt) (fromNumSet (fmap_to_spt l))) FEMPTY
End

Definition comp_def:
  (comp ctxt Skip l = (wordLang$Skip,l)) /\
  (comp ctxt (Assign n e) l =
     (Assign (find_var ctxt n) (comp_exp ctxt e),l)) /\
  (comp ctxt (Primitive lhss pop rhss) l =
     case pop of
     | AddCarry =>
       if LENGTH lhss = 2 ∧ LENGTH rhss = 3 then
         let
           res         = EL 0 lhss;
           co          = EL 1 lhss;
           li          = EL 0 rhss;
           ri          = EL 1 rhss;
           ci          = EL 2 rhss;
           scratch_ci  = 1;
           scratch_res = 3
         in
           (Seq (Assign scratch_ci (Var (find_var ctxt ci)))
           (Seq (Inst (Arith (AddCarry scratch_res
                                       (find_var ctxt li)
                                       (find_var ctxt ri)
                                       scratch_ci)))
           (Seq (Assign (find_var ctxt co) (Var scratch_ci))
                (Assign (find_var ctxt res) (Var scratch_res)))), l)
       else (Skip, l)) /\
  (comp ctxt (Arith arith) l =
     (case arith of
        LLongMul r1 r2 r3 r4 =>
        (Inst(Arith(LongMul (find_var ctxt r1) (find_var ctxt r2)
                    (find_var ctxt r3) (find_var ctxt r4))),l)
      | LLongDiv r1 r2 r3 r4 r5 =>
        (Inst(Arith(LongDiv (find_var ctxt r1) (find_var ctxt r2)
                    (find_var ctxt r3) (find_var ctxt r4) (find_var ctxt r5))),l)
      | LDiv r1 r2 r3 =>
        (Inst(Arith(Div (find_var ctxt r1) (find_var ctxt r2) (find_var ctxt r3))),l))) /\
  (comp ctxt (Store e v) l =
     (Store (comp_exp ctxt e) (find_var ctxt v), l)) /\
  (comp ctxt (SetGlobal a e) l =
     (Set (Temp a) (comp_exp ctxt e), l)) /\
  (comp ctxt (Load32 a v) l =
     (Inst (Mem Load32 (find_var ctxt v)
            (Addr (find_var ctxt a) 0)), l)) /\
  (comp ctxt (LoadByte a v) l =
     (Inst (Mem Load8 (find_var ctxt v)
            (Addr (find_var ctxt a) 0)), l)) /\
  (comp ctxt (Store32 a v) l =
     (Inst (Mem Store32 (find_var ctxt v)
            (Addr (find_var ctxt a) 0)), l)) /\
  (comp ctxt (StoreByte a v) l =
     (Inst (Mem Store8 (find_var ctxt v)
            (Addr (find_var ctxt a) 0)), l)) /\
  (comp ctxt (Seq p q) l =
    let (wp,l) = comp ctxt p l in
     let (wq,l) = comp ctxt q l in
       (Seq wp wq,l)) /\
  (comp ctxt (If c n ri p q l1) l =
    let (wp,l) = comp ctxt p l in
     let (wq,l) = comp ctxt q l in
       (Seq (If c (find_var ctxt n) (find_reg_imm ctxt ri) wp wq) Tick,l)) /\
  (comp ctxt (Loop l1 body l2) l =
    let (wbody,l) = comp ctxt body l in
      (Seq Tick
         (Seq (wordLang$Loop (mk_new_cutset ctxt l1) wbody (mk_new_cutset ctxt l2))
              Tick),l)) /\
  (comp ctxt (Break n) l    = (Break n,l)) /\
  (comp ctxt (Continue n) l = (Continue n,l)) /\
  (comp ctxt (Raise v) l = (Raise (find_var ctxt v),l)) /\
  (comp ctxt (Return vs) l = (Return 0 (MAP (find_var ctxt) vs),l)) /\
  (comp ctxt Tick l = (Tick,l)) /\
  (comp ctxt (Mark p) l = comp ctxt p l) /\
  (comp ctxt Fail l = (Skip,l)) /\
  (comp ctxt (LocValue n m) l = (LocValue (find_var ctxt n) m,l))  /\
  (comp ctxt (Call ret dest args handler) l =
     let args = MAP (find_var ctxt) args in
       case ret of
       | NONE (* tail-call *) => (wordLang$Call NONE dest (0::args) NONE,l)
       | SOME (vs,live) =>
         let vs = MAP (find_var ctxt) vs in
         let live = mk_new_cutset ctxt live in
         let new_l = (FST l, SND l+1) in
           case handler of
           | NONE => (wordLang$Call (SOME (vs,(live,FEMPTY),Skip,l)) dest args NONE, new_l)
           | SOME (n,p1,p2,_) =>
              let (p1,l1) = comp ctxt p1 new_l in
              let (p2,l1) = comp ctxt p2 l1 in
              let new_l = (FST l1, SND l1+1) in
                (Seq (Call (SOME (vs,(live,FEMPTY),p2,l)) dest args
                   (SOME (find_var ctxt n,p1,l1))) Tick, new_l)) /\
   (comp ctxt (FFI f ptr1 len1 ptr2 len2 live) l =
      let live = mk_new_cutset ctxt live in
        (FFI f (find_var ctxt ptr1) (find_var ctxt len1)
               (find_var ctxt ptr2) (find_var ctxt len2) (live,FEMPTY),l)) ∧
   (comp ctxt (ShMem memop n e) l =
      (ShareInst memop (find_var ctxt n) (comp_exp ctxt e),l))
End

Definition make_ctxt_def:
  make_ctxt n [] l = l ∧
  make_ctxt n (x::xs) l = make_ctxt (n+2:num) xs (insert x n l)
End

(*
  acc_vars body LN: accumulates the assigned variable with the given num_set
  The main function below is make_ctxt, we do the difference so that we do not
  replicate the parameters (variable names) that we are providing with the
  exsiting assigned variables present in the body of the program already
*)

Definition comp_func_def:
  comp_func name params body =
    let vs = fromNumSet (difference (acc_vars body LN) (toNumSet params)) in
    let ctxt = make_ctxt 2 (params ++ vs) LN in
      FST (comp ctxt body (name,2))
End

Definition compile_prog_def:
  compile_prog p = MAP (λ(name, params, body).
                         (name, LENGTH params+1, comp_func name params body)) p
End

Definition compile_def:
  compile p = compile_prog p
End
