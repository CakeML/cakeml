(*
  This compiler phase maps stackLang programs, which have structure
  such as If, While, Return etc, to labLang programs: sections of
  basic blocks connected by goto-like jumps.
*)
Theory stack_to_lab
Ancestors
  labLang stack_alloc[qualified]
  stack_remove[qualified] stack_names[qualified]
  bvl_to_bvi[qualified]
  stack_rawcall[qualified]
Libs
  preamble

val _ = patternMatchesSyntax.temp_enable_pmatch();

(* flatten produces a list of items, which prog_to_section groups into
   blocks: an instruction, a label (which starts a new block), or a
   terminator (which ends the current block). *)
Datatype:
  item = Ins ('i instr) | Lbl num | Trm ('j term) ((num |-> unit) option)
End

Definition compile_jump_def:
  (compile_jump (INL n) c = Trm (Goto (Lab n 0)) c) /\
  (compile_jump (INR r) c = Trm (GotoReg r) c)
End

Definition negate_def[simp]:
  (negate Less = NotLess) /\
  (negate Equal = NotEqual) /\
  (negate Lower = NotLower) /\
  (negate Test = NotTest) /\
  (negate NotLess = Less) /\
  (negate NotEqual = Equal) /\
  (negate NotLower = Lower) /\
  (negate NotTest = Test)
End

Definition find_lab_def:
  find_lab n labs =
    case oEL n labs of
    | NONE => 0:num
    | SOME k => k
End

(* Break and Continue jump to a label of an enclosing Loop *)
Definition is_loop_jump_def:
  is_loop_jump (stackLang$Break k) = T ∧
  is_loop_jump (stackLang$Continue k) = T ∧
  is_loop_jump _ = F
End

Definition loop_jump_target_def:
  loop_jump_target (stackLang$Break k) conts breaks = find_lab k breaks ∧
  loop_jump_target (stackLang$Continue k) conts breaks = find_lab k conts ∧
  loop_jump_target _ conts breaks = 0
End

Overload "++"[local] = ``misc$Append``

(* The label counter m allocates the labels of If, Loop and handled
   calls. Tick does not occur: stack_names removes it.
   A branch of an If that is a Break or Continue becomes a conditional
   jump straight to its label, so a While loop (Loop (If c body (Break 0)))
   takes one jump per iteration. The back jump of a Loop is left out when its
   body never falls through, and so is the jump over the handler of a
   call whose return code never falls through. The return address of a
   call is the label l2 of the current section (stackLang code has
   l1 = n). Halt w loads the exit code w into register hr, which Exit
   reads, and exits. *)
local val flatten_quotation = `
  flatten hr t p n m conts breaks =
    case p of
    | Inst Skip => (List [],F,m)
    | Inst a => (List [Ins (Asm a)],F,m)
    | stackLang$Halt w => (List [Ins (Asm (asm$Const hr (&w2n w))); Trm Exit NONE],T,m)
    | Seq p1 p2 =>
        let (xs,nr1,m) = flatten hr F p1 n m conts breaks in
        let (ys,nr2,m) = flatten hr F p2 n m conts breaks in
          if t then (xs ++ List [Lbl 1] ++ ys, nr1 ∨ nr2, m)
          else (xs ++ ys, nr1 ∨ nr2, m)
    | If c r ri p1 p2 =>
        let (xs,nr1,m) = flatten hr F p1 n m conts breaks in
        let (ys,nr2,m) = flatten hr F p2 n m conts breaks in
          if (p1 = Skip) /\ (p2 = Skip) then (List [],F,m)
          else if is_loop_jump p2 then
            (List [Trm (CondGoto (negate c,r,ri)
                          (Lab n (loop_jump_target p2 conts breaks))) NONE] ++
             xs,nr1,m)
          else if is_loop_jump p1 then
            (List [Trm (CondGoto (c,r,ri)
                          (Lab n (loop_jump_target p1 conts breaks))) NONE] ++
             ys,nr2,m)
          else if p1 = Skip then
            (List [Trm (CondGoto (c,r,ri) (Lab n m)) NONE] ++ ys ++
             List [Lbl m],F,m+1)
          else if p2 = Skip then
            (List [Trm (CondGoto (negate c,r,ri) (Lab n m)) NONE] ++ xs ++
             List [Lbl m],F,m+1)
          else if nr1 then
            (List [Trm (CondGoto (negate c,r,ri) (Lab n m)) NONE] ++ xs ++
             List [Lbl m] ++ ys,nr2,m+1)
          else if nr2 then
            (List [Trm (CondGoto (c,r,ri) (Lab n m)) NONE] ++ ys ++
             List [Lbl m] ++ xs,nr1,m+1)
          else
            (List [Trm (CondGoto (c,r,ri) (Lab n m)) NONE] ++ ys ++
             List [Trm (Goto (Lab n (m+1))) NONE; Lbl m] ++ xs ++
             List [Lbl (m+1)],nr1 ∧ nr2,m+2)
    | Loop p1 =>
        let cont_lab = m in
        let break_lab = m+1 in
        let (xs,nr,m) = flatten hr F p1 n (m+2) (cont_lab :: conts) (break_lab :: breaks) in
          (List [Lbl cont_lab] ++ xs ++
           (if nr then List [Lbl break_lab]
            else List [Trm (Goto (Lab n cont_lab)) NONE; Lbl break_lab]),F,m)
    | Raise r live => (List [Trm (GotoReg r) (SOME live)],T,m)
    | Return r live => (List [Trm (GotoReg r) (SOME live)],T,m)
    | Break k => (List [Trm (Goto (Lab n (find_lab k breaks))) NONE],T,m)
    | Continue k => (List [Trm (Goto (Lab n (find_lab k conts))) NONE],T,m)
    | RawCall n live => (List [Trm (Goto (Lab n 1)) (SOME live)],T,m)
    | Call NONE dest handler live => (List [compile_jump dest (SOME live)],T,m)
    | Call (SOME (p1,lr,l1,l2)) dest handler live =>
        let (xs,nr1,m) = flatten hr F p1 n m conts breaks in
        let prefix = List [Ins (LocValue lr (Lab n l2));
                           compile_jump dest (SOME (live |+ (lr,()))); Lbl l2] ++ xs in
        (case handler of
        | NONE => (prefix, nr1, m)
        | SOME (p2,k1,k2) =>
            let (ys,nr2,m) = flatten hr F p2 n m conts breaks in
              if nr1 then (prefix ++ (List [Lbl k2] ++ ys), nr2, m+1)
              else
                (prefix ++ (List [Trm (Goto (Lab n m)) NONE; Lbl k2] ++
                 ys ++ List [Lbl m]), F, m+1))
    | JumpLower r1 r2 target _ =>
        (List [Trm (CondGoto (Lower,r1,Reg r2) (Lab target 0)) NONE],F,m)
    | FFI ffi_index _ _ _ _ lr => (List [Ins (CallFFI ffi_index)],F,m)
    | LocValue i l1 l2 => (List [Ins (LocValue i (Lab l1 l2))],F,m)
    | Install _ _ _ _ _ ret => (List [Ins Install],F,m)
    | Malloc _ ret => (List [Ins Malloc],F,m)
    | Free _ ret => (List [Ins Free],F,m)
    | ShMemOp op r ad => (List [Ins (ShareMem op r ad)],F,m)
    | _  => (List [],F,m)`
in
val flatten_def = Define flatten_quotation;
Theorem flatten_pmatch = Q.prove(
  `∀hr p n m conts breaks.` @
    (flatten_quotation |>
     map (fn QUOTE s => Portable.replace_string {from="case",to="pmatch"} s |> QUOTE
         | aq => aq)),
   rpt strip_tac
   >> CONV_TAC(patternMatchesLib.PMATCH_LIFT_BOOL_CONV true)
   >> rpt strip_tac
   >> rw[Once flatten_def,pairTheory.ELIM_UNCURRY] >> every_case_tac >> fs[] >> rfs[]);
end

(* Group items into blocks. A label closes the current block with
   FallThrough and starts a labelled block; a terminator closes the
   current block and starts an unlabelled one. An unlabelled block
   with an empty body that falls through is not emitted. *)
Definition blocks_aux_def:
  blocks_aux lo acc [] = [Block lo (REVERSE acc) FallThrough NONE] ∧
  blocks_aux lo acc (Ins i :: xs) = blocks_aux lo (i::acc) xs ∧
  blocks_aux lo acc (Lbl m :: xs) =
    (let rest = blocks_aux (SOME m) [] xs in
       if lo = NONE ∧ NULL acc then rest
       else Block lo (REVERSE acc) FallThrough NONE :: rest) ∧
  blocks_aux lo acc (Trm t c :: xs) =
    Block lo (REVERSE acc) t c :: blocks_aux NONE [] xs
End

Definition is_Seq_def:
  is_Seq (stackLang$Seq p1 p2) = T /\
  is_Seq _ = F
End

Definition prog_to_section_def:
  prog_to_section hr (n,p,md) =
    let (items,_,m) = (flatten hr T p n (next_lab p 2) [] []) in
      Section n (blocks_aux (SOME 0) [] (append (Append items
        (List [Lbl (if is_Seq p then m else 1)])))) md
End

Definition is_gen_gc_def:
  (is_gen_gc (Generational l) = T) /\
  (is_gen_gc _ = F)
End

Datatype:
  config =
  <| reg_names : num |-> num
   ; jump : bool (* whether to compile to JumpLower or If Lower ... in stack_remove*)
   ; perf_calls : bool (* unverified: emit C-stack shadowing for perf call graphs (x64 only) *)
   |>
End

Definition compile_def:
 compile aw stack_conf data_conf max_heap sp offset prog : labLang$prog =
   let prog = stack_rawcall$compile prog in
   let prog = stack_alloc$compile aw data_conf prog in
   let prog = stack_remove$compile aw stack_conf.jump offset (is_gen_gc data_conf.gc_kind)
                max_heap (malloc_heap_lim (arch_width_bits aw) data_conf) sp InitGlobals_location prog in
   let prog = stack_names$compile stack_conf.reg_names prog in
     MAP (prog_to_section (find_name stack_conf.reg_names 1)) prog
End

Definition compile_no_stubs_def:
  compile_no_stubs aw f jump offset sp prog =
  MAP (prog_to_section (find_name f 1))
    (stack_names$compile f
      (MAP (prog_comp aw jump offset sp)
        (MAP prog_comp prog)))
End
