(*
  The labLang intermediate language is the assembly language at the
  bottom end of the compiler backend. A program is a list of sections;
  a section is a list of basic blocks. A block is a list of
  non-branching instructions followed by exactly one terminator.

  The language is parametric in two instance types: the type 'i of
  instance instructions and the type 'j of branch conditions. The
  target-neutral instance that stack_to_lab produces uses asm$inst and
  register comparisons; a target-specific instance can use its own
  instructions and conditions that test status flags.
*)
Theory labLang
Ancestors
  backend_common asm
Libs
  preamble

Type reg = ``:num``

(* A code label: section name and label number within the section.
   Label number 0 names the entry block of a section. *)
Datatype:
  lab = Lab num num
End

(* Non-branching instructions. Only Asm depends on the instance. The
   calls (CallFFI, Install, Malloc, Free) return to the next
   instruction of the same block; the assembler computes the return
   address, so no label is needed for it. *)
Datatype:
  instr = Asm 'i                    (* instance instruction *)
        | LocValue reg lab          (* reg := code address of lab *)
        | ShareMem memop reg addr   (* memory-mapped I/O operation *)
        | CallFFI mlstring          (* external call *)
        | Install                   (* install new code at run time *)
        | Malloc
        | Free
End

(* Terminators. FallThrough continues with the next block of the same
   section; so does CondGoto when its condition is false. Goto, the
   taken branch of CondGoto and GotoReg are the only ways to transfer
   control to a label. Exit halts the program. The condition of
   CondGoto comes from the instance. *)
Datatype:
  term = Goto lab
       | CondGoto 'j lab
       | FallThrough
       | GotoReg reg
       | Exit
End

(* A block has an optional label (a block without a label can only be
   reached by falling through from the previous block), a body, a
   terminator and an optional cutset: when the terminator transfers
   control to a label, only the registers in the cutset stay. NONE
   keeps all registers. *)
Datatype:
  block = Block (num option) ('i instr list) ('j term) ((num |-> unit) option)
End

(* A program is a list of sections, of type ('i,'j) sec list. *)
Datatype:
  sec = Section num (('i,'j) block list) backend_common$metadata
End

Definition Section_num_def[simp]:
  Section_num (Section k _ _) = k
End

Definition Section_blocks_def[simp]:
  Section_blocks (Section _ bs _) = bs
End

Definition Section_metadata_def[simp]:
  Section_metadata (Section _ _ md) = md
End

(* The target-neutral instance, produced by stack_to_lab: asm
   instructions, and conditions that compare a register with a
   register or an immediate. *)
Type asm_cond = ``:cmp # reg # reg_imm``
Type prog = ``:(inst, asm_cond) sec list``
