(*
  This compiler phase removes the functional-programming-style data
  abstraction of dataLang and lands in wordLang where all values are
  machine words and memory is a flat finite mapping from machine
  addresses to machine words. This phase introduces the garbage
  collector and bignum library, among other things.
*)
Theory data_to_word
Ancestors
  asm wordLang dataLang word_to_word multiword word_bignum
  word_depth[qualified]
Libs
  preamble

val _ = patternMatchesSyntax.temp_enable_pmatch();

Datatype:
  (* this configuration is used in data_to_wordProof and stack_alloc *)
  gc_kind =
    None
  | Simple
  | Generational (num list) (* sizes of generations, smallest first *)
End

Datatype:
  config = <| tag_bits : num (* in each pointer *)
            ; len_bits : num (* in each pointer *)
            ; pad_bits : num (* in each pointer *)
            ; len_size : num (* size of length field in block header *)
            ; arch_width : asm$arch_width
            ; has_div : bool (* Div available in target *)
            ; has_longdiv : bool (* LongDiv available in target *)
            ; has_imul : bool (* signed multiply with overflow available *)
            ; has_idiv : bool (* signed quotient and remainder available *)
            ; has_fp_ops : bool (* can compile floating-point ops *)
            ; has_fp_tern : bool (* can compile FMA *)
            ; be : bool (* bigendian *)
            ; call_empty_ffi : bool (* emit (T) / omit (F) calls to FFI "" *)
            ; gc_kind : gc_kind (* GC settings *)
            ; malloc_heap : bool
              (* F: the heap is part of the initial memory and has a fixed
                 size; T: the two heap halves are malloc'd and resized, within
                 limits read from the initial memory (requires the Simple GC) *) |>
End

Theorem arch_size:
  arch_bytes aw = arch_width_bits aw DIV 8 /\
  arch_shift aw = shift (arch_width_bits aw)
Proof
  Cases_on `aw` \\ EVAL_TAC
QED

Definition adjust_var_def:
  adjust_var n = 2 * n + 2:num
End

Definition adjust_set_def:
  adjust_set (names:num_set) =
    (fromAList (MAP (\(n,k). (adjust_var n,())) (toAList names))):num_set
End

Definition adjust_sets_def:
  adjust_sets (names:num_set) =
    (LS (),adjust_set names):num_set # num_set
End

Definition Unit_def:
  Unit = wordLang$Const 0
End

(* Exit codes of the Halt instructions in the generated code (see also
   cml_exit in basis/basis_ffi.c):
     0  normal termination
     1  heap exhausted
     2  stack exhausted (produced by stack_alloc, not here)
     3  error in the C runtime (basis_ffi.c), not produced by the compiler
     4  Eval: no space left in the code buffer for new code
     5  Eval: no space left in the data buffer for new bitmaps
     6  a length that is a bignum, i.e. an allocation request that can
        never fit (Runtime.fail exits this way, and so does the cake
        executable after reporting an error)
   127  placeholder for a compile-time error; never in a compiled program *)

(* Halt with exit code 6 unless register r holds a small integer *)
Definition BignumHalt_def:
  BignumHalt r = If Test r (Imm 1) Skip (Halt 6w)
End

(* Compile-time errors are threaded through the compiler like the next
   label l: err starts as NONE and the first error found is kept. The code
   generated where an error is reported is Halt 127w; it never runs, since
   compilation fails. *)
Definition add_err_def:
  add_err (err:mlstring option) (msg:mlstring) =
    case err of NONE => SOME msg | SOME _ => err
End

Definition with_err_def[simp]:
  with_err (err:mlstring option) ((p:wordLang$prog),(l:num)) = (p,l,err)
End

Theorem FST_with_err[simp]:
  FST (with_err err x) = FST x
Proof
  PairCases_on `x` \\ simp []
QED

Theorem with_err_eq[simp]:
  with_err err x = (p,l,e) ⇔ x = (p,l) ∧ e = err
Proof
  PairCases_on `x` \\ simp [] \\ eq_tac \\ simp []
QED

Definition header_err_def:
  header_err = «a heap object's tag or length is too large for its header»
End

Definition tag_err_def:
  tag_err = «a constructor tag is too large»
End

Definition mutcons_err_def:
  mutcons_err =
    «tail modulo cons is not supported by the generational GC (use --tmc=false)»
End

Definition const_err_def:
  const_err = «a constant could not be encoded as heap data»
End

Definition fp_err_def:
  fp_err = «a floating-point operation is not supported on this target»
End

(* Word64 and Float64 share this tag; on 32-bit targets their payload
   stores the high word first, unlike the payload of a positive bignum. *)
Definition word64_tag_def:
  word64_tag = 11n
End

Definition make_header_def:
  make_header conf (tag:num) (len:num) =
    let l = arch_width_bits conf.arch_width - conf.len_size in
      len * 2 ** l + tag * 4 + 3
End

Definition tag_mask_def:
  tag_mask conf =
    let l = arch_width_bits conf.arch_width - conf.len_size in
      if l <= 2 then 0 else &(2 ** l - 4):int
End

Definition encode_header_def:
  encode_header (conf:data_to_word$config) tag len =
    if tag < 2 ** (arch_width_bits conf.arch_width - conf.len_size - 2) /\
       tag < 2 ** arch_width_bits conf.arch_width DIV 16 /\
       len < 2 ** (arch_width_bits conf.arch_width - 4) /\
       len < 2 ** conf.len_size
    then SOME (make_header conf tag len)
    else NONE
End

Definition list_Seq_def:
  (list_Seq [] = wordLang$Skip) /\
  (list_Seq [x] = x) /\
  (list_Seq (x::y::xs) = Seq x (list_Seq (y::xs)))
End

Definition StoreEach_def:
  (StoreEach c v [] offset = Skip) /\
  ((StoreEach c v (x::xs) (offset:num):wordLang$prog) =
     Seq (Store (Op Add [Var v; Const (&offset)]) x)
         (StoreEach c v xs (offset + arch_bytes c.arch_width)))
End

Definition small_shift_length_def:
  small_shift_length conf = conf.len_bits + conf.tag_bits + 1
End

Definition shift_length_def:
  shift_length conf = 1 + conf.pad_bits + conf.len_bits + conf.tag_bits + 1
End

Definition conf_ok_def:
  conf_ok (bits:num) c <=>
    arch_width_bits c.arch_width = bits ∧ shift_length c < bits ∧
    shift bits ≤ shift_length c ∧ c.len_size ≠ 0 ∧
    c.len_size + 9 < bits
End

Definition max_heap_limit_def:
  max_heap_limit (bits:num) c =
    MIN (2 ** bits DIV 2 ** shift_length c)
        (2 ** bits DIV 2 ** (shift bits + 1))
End

(* in malloc mode, the size of a heap half (in bytes) stays within this
   limit, i.e. within half of max_heap_limit *)
Definition heap_grow_limit_def:
  heap_grow_limit (bits:num) c = max_heap_limit bits c * (bits DIV 8) DIV 2
End

(* the malloc-mode argument of stack_remove: SOME lim in malloc mode, where
   lim bounds the size (in bytes) of a heap half *)
Definition malloc_heap_lim_def:
  malloc_heap_lim (bits:num) c =
    if c.malloc_heap then SOME (heap_grow_limit bits c) else NONE
End

Definition all_ones_def:
  all_ones m n = if m <= n then 0 else &(2 ** m - 2 ** n):int
End

Definition maxout_bits_def:
  maxout_bits n rep_len k =
    if n < 2 ** rep_len - 1 then &(n * 2 ** k) else all_ones (k + rep_len) k
End

Definition ptr_bits_def:
  ptr_bits conf tag len =
    int_or (maxout_bits tag conf.tag_bits (1 + conf.len_bits))
           (maxout_bits len conf.len_bits 1)
End

Definition real_addr_def:
  real_addr (conf:data_to_word$config) r =
    let k = arch_shift conf.arch_width in
    let l = shift_length conf in
      if k = l ∧ conf.len_bits = 0 ∧ conf.tag_bits = 0 then
        Op Add [Lookup CurrHeap; Op Sub [Var r; Const 1]]
      else if k <= conf.pad_bits + 1 then
        Op Add [Lookup CurrHeap; ShiftN Lsr (Var r) (l - k)]
      else
        Op Add [Lookup CurrHeap; ShiftN Lsl (ShiftN Lsr (Var r) l) k]
End

Definition real_offset_def:
  real_offset (conf:data_to_word$config) r =
     Op Add [Const (&(arch_bytes conf.arch_width));
             ShiftN Lsl (Var r) (arch_shift conf.arch_width - 1)]
End

Definition real_byte_offset_def:
  real_byte_offset (conf:data_to_word$config) r = ShiftN Lsr (Var r) 1
End

Definition real_bit_offset_def:
  real_bit_offset (conf:data_to_word$config) r = ShiftN Lsr (Var r) 4
End

Datatype:
  word_op_type = Bitwise binop | Carried binop
End

Definition lookup_word_op_def[simp]:
  (lookup_word_op Andw = Bitwise And) ∧
  (lookup_word_op Orw = Bitwise Or) ∧
  (lookup_word_op Xor = Bitwise Xor) ∧
  (lookup_word_op Add = Carried Add) ∧
  (lookup_word_op Sub = Carried Sub)
End

Definition FromList_location_def:
  FromList_location = word_num_stubs
End
Definition FromList1_location_def:
  FromList1_location = FromList_location+1
End
Definition RefByte_location_def:
  RefByte_location = FromList1_location+1
End
Definition RefArray_location_def:
  RefArray_location = RefByte_location+1
End
Definition Replicate_location_def:
  Replicate_location = RefArray_location+1
End
Definition AnyArith_location_def:
  AnyArith_location = Replicate_location+1
End
Definition Add_location_def:
  Add_location = AnyArith_location+1
End
Definition Sub_location_def:
  Sub_location = Add_location+1
End
Definition Mul_location_def:
  Mul_location = Sub_location+1
End
Definition Div_location_def:
  Div_location = Mul_location+1
End
Definition Mod_location_def:
  Mod_location = Div_location+1
End
Definition Compare1_location_def:
  Compare1_location = Mod_location+1
End
Definition Compare_location_def:
  Compare_location = Compare1_location+1
End
Definition Equal1_location_def:
  Equal1_location = Compare_location+1
End
Definition Equal_location_def:
  Equal_location = Equal1_location+1
End
Definition LongDiv1_location_def:
  LongDiv1_location = Equal_location+1
End
Definition LongDiv_location_def:
  LongDiv_location = LongDiv1_location+1
End
Definition MemCopy_location_def:
  MemCopy_location = LongDiv_location+1
End
Definition ByteCopy_location_def:
  ByteCopy_location = MemCopy_location+1
End
Definition ByteCopyAdd_location_def:
  ByteCopyAdd_location = ByteCopy_location+1
End
Definition ByteCopySub_location_def:
  ByteCopySub_location = ByteCopyAdd_location+1
End
Definition ByteCopyNew_location_def:
  ByteCopyNew_location = ByteCopySub_location+1
End
Definition Install_location_def:
  Install_location = ByteCopyNew_location+1
End
Definition ByteCopyAlign_location_def:
  ByteCopyAlign_location = Install_location+1
End
Definition InstallData_location_def:
  InstallData_location = ByteCopyAlign_location+1
End
Definition ByteCopyLoop_location_def:
  ByteCopyLoop_location = InstallData_location+1
End
Definition Append_location_def:
  Append_location = ByteCopyLoop_location+1
End
Definition AppendMainLoop_location_def:
  AppendMainLoop_location = Append_location+1
End
Definition AppendLenLoop_location_def:
  AppendLenLoop_location = AppendMainLoop_location+1
End
Definition XorLoop_location_def:
  XorLoop_location = AppendLenLoop_location+1
End
Definition SmallnumDivMod_location_def:
  SmallnumDivMod_location = XorLoop_location+1
End
Definition StringCmpLoop_location_def:
  StringCmpLoop_location = SmallnumDivMod_location+1
End
Definition ScanEq_location_def:
  ScanEq_location = StringCmpLoop_location+1
End
Definition ScanNeq_location_def:
  ScanNeq_location = ScanEq_location+1
End
Definition WordCopy_location_def:
  WordCopy_location = ScanNeq_location+1
End
Definition WordCopyLoop_location_def:
  WordCopyLoop_location = WordCopy_location+1
End
Definition WordCopyAdd_location_def:
  WordCopyAdd_location = WordCopyLoop_location+1
End
Definition WordCopySub_location_def:
  WordCopySub_location = WordCopyAdd_location+1
End
Definition WordsEq_location_def:
  WordsEq_location = WordCopySub_location+1
End
Definition WordsEqLoop_location_def:
  WordsEqLoop_location = WordsEq_location+1
End
Definition Bignum_location_def:
  Bignum_location = WordsEqLoop_location+1
End

Theorem FromList_location_eq =
  ``FromList_location`` |> EVAL
Theorem FromList1_location_eq =
  ``FromList1_location`` |> EVAL
Theorem RefByte_location_eq =
  ``RefByte_location`` |> EVAL
Theorem RefArray_location_eq =
  ``RefArray_location`` |> EVAL
Theorem Replicate_location_eq =
  ``Replicate_location`` |> EVAL
Theorem AnyArith_location_eq =
  ``AnyArith_location`` |> EVAL
Theorem Add_location_eq =
  ``Add_location`` |> EVAL
Theorem Sub_location_eq =
  ``Sub_location`` |> EVAL
Theorem Mul_location_eq =
  ``Mul_location`` |> EVAL
Theorem Div_location_eq =
  ``Div_location`` |> EVAL
Theorem Mod_location_eq =
  ``Mod_location`` |> EVAL
Theorem Compare1_location_eq =
  ``Compare1_location`` |> EVAL
Theorem Compare_location_eq =
  ``Compare_location`` |> EVAL
Theorem Equal1_location_eq =
  ``Equal1_location`` |> EVAL
Theorem Equal_location_eq =
  ``Equal_location`` |> EVAL
Theorem LongDiv1_location_eq =
  ``LongDiv1_location`` |> EVAL
Theorem LongDiv_location_eq =
  ``LongDiv_location`` |> EVAL
Theorem MemCopy_location_eq =
  ``MemCopy_location`` |> EVAL
Theorem WordCopy_location_eq =
  ``WordCopy_location`` |> EVAL
Theorem WordCopyLoop_location_eq =
  ``WordCopyLoop_location`` |> EVAL
Theorem WordCopyAdd_location_eq =
  ``WordCopyAdd_location`` |> EVAL
Theorem WordCopySub_location_eq =
  ``WordCopySub_location`` |> EVAL
Theorem Bignum_location_eq =
  ``Bignum_location`` |> EVAL
Theorem ByteCopy_location_eq =
  ``ByteCopy_location`` |> EVAL
Theorem ByteCopyAdd_location_eq =
  ``ByteCopyAdd_location`` |> EVAL
Theorem ByteCopySub_location_eq =
  ``ByteCopySub_location`` |> EVAL
Theorem ByteCopyNew_location_eq =
  ``ByteCopyNew_location`` |> EVAL
Theorem Install_location_eq =
  ``Install_location`` |> EVAL
Theorem ByteCopyAlign_location_eq =
  ``ByteCopyAlign_location`` |> EVAL
Theorem InstallData_location_eq =
  ``InstallData_location`` |> EVAL
Theorem ByteCopyLoop_location_eq =
  ``ByteCopyLoop_location`` |> EVAL
Theorem Append_location_eq =
  ``Append_location`` |> EVAL
Theorem AppendMainLoop_location_eq =
  ``AppendMainLoop_location`` |> EVAL
Theorem AppendLenLoop_location_eq =
  ``AppendLenLoop_location`` |> EVAL
Theorem XorLoop_location_eq =
  ``XorLoop_location`` |> EVAL
Theorem SmallnumDivMod_location_eq =
  ``SmallnumDivMod_location`` |> EVAL
Theorem StringCmpLoop_location_eq =
  ``StringCmpLoop_location`` |> EVAL
Theorem ScanEq_location_eq =
  ``ScanEq_location`` |> EVAL
Theorem ScanNeq_location_eq =
  ``ScanNeq_location`` |> EVAL
Theorem WordsEq_location_eq =
  ``WordsEq_location`` |> EVAL
Theorem WordsEqLoop_location_eq =
  ``WordsEqLoop_location`` |> EVAL

Definition SilentFFI_def:
  SilentFFI c n names =
    if c.call_empty_ffi then
      list_Seq [Assign n (Const 0);
                Assign 7 (Op Sub [Lookup NextFree; Lookup CurrHeap]);
                Assign 9 (Lookup HeapLength);
                FFI «» 7 n 9 n names]
    else Skip
End

Definition AllocVar_def:
  AllocVar c (limit:num) (names:num_set) =
    list_Seq [Assign 1 (ShiftN Lsr (Var 1) 1);
              If Lower 1 (Imm (&limit))
                (Assign 1 (ShiftN Lsl (Op Add [Var 1; Const 1]) (arch_shift c.arch_width)))
                (Assign 1 (Const (-1)));
              Assign 3 (Op Sub [Lookup TriggerGC; Lookup NextFree]);
              If Lower 3 (Reg 1)
                (list_Seq [SilentFFI c 3 (FST (adjust_sets names),
                                          insert 1 () (SND (adjust_sets names)));
                           Alloc 1 (adjust_sets names);
                           SilentFFI c 3 (adjust_sets names)]) Skip] :wordLang$prog
End

Definition MakeBytes_def:
  MakeBytes c n =
    list_Seq [Assign n (ShiftN Lsr (Var n) 1);
              Assign n (Op Or [Var n; ShiftN Lsl (Var n) 8]);
              Assign n (Op Or [Var n; ShiftN Lsl (Var n) 16]);
              if (arch_width_bits c.arch_width) = 32 then Skip else
                Assign n (Op Or [Var n; ShiftN Lsl (Var n) 32])]
                   :wordLang$prog
End

Definition SmallLsr_def:
  SmallLsr e n = if n = 0 then e else ShiftN Lsr e n
End

Definition WriteLastByte_aux_def:
  WriteLastByte_aux offset a b n p =
    If Equal n (Imm offset) Skip
      (Seq (Inst (Mem Store8 b (Addr a offset))) p)
End

Definition WriteLastBytes_def:
  WriteLastBytes c a b n =
    (WriteLastByte_aux 0 a b n (
      WriteLastByte_aux 1 a b n (
        WriteLastByte_aux 2 a b n (
          WriteLastByte_aux 3 a b n (
            if (arch_width_bits c.arch_width) = 32 then Skip else
            WriteLastByte_aux 4 a b n (
              WriteLastByte_aux 5 a b n (
                WriteLastByte_aux 6 a b n (
                  WriteLastByte_aux 7 a b n Skip))))))) : wordLang$prog)
End

Definition RefByte_code_def:
  RefByte_code c =
      let limit = MIN (2 ** c.len_size) ((2 ** arch_width_bits c.arch_width) DIV 16) in
      let h = Op Add [ShiftN Lsr (Var 2) 1; Const (& (arch_bytes c.arch_width))] in
      let x = SmallLsr h (arch_shift c.arch_width - 1) in
      let y = ShiftN Lsl h ((arch_width_bits c.arch_width) - arch_shift c.arch_width - c.len_size) in
        list_Seq
          [BignumHalt 2;
           Assign 1 x;
           AllocVar c limit (fromList [();();()]);
           (* compute length *)
           Assign 5 (ShiftN Lsr h (arch_shift c.arch_width));
           Assign 7 (ShiftN Lsl (Var 5) 1);
           Assign 9 (Lookup NextFree);
           (* adjust end of heap *)
           Assign 1 (Op Add [Var 9;
                             ShiftN Lsl (Var 5) (arch_shift c.arch_width)]);
           Set NextFree (Op Add [Var 1; Const (& (arch_bytes c.arch_width))]);
           (* 3 := return value *)
           Assign 3 (Op Or [ShiftN Lsl (Op Sub [Var 9; Lookup CurrHeap])
               (shift_length c − arch_shift c.arch_width); Const 1]);
           (* compute header *)
           Assign 5 (Op Or [Op Or [y; Const 7]; Var 6]);
           (* compute repeated byte *)
           MakeBytes c 4;
           (* store header *)
           Store (Var 9) 5;
           (* write last word of byte array *)
           Assign 11 (Op And [ShiftN Lsr (Var 2) 1;
                              Const (& (arch_bytes c.arch_width) - 1)]);
           Assign 13 (Const 0);
           Store (Var 1) 13;
           WriteLastBytes c 1 4 11;
           Assign 7 (Op Sub [Var 7; Const 2]);
           (* write rest of byte array *)
           Call NONE (SOME Replicate_location)
             (* ret_loc, addr, v, n, ret_val *)
             [0;9;4;7;3] NONE]:wordLang$prog
End

Definition Maxout_bits_code_def:
  Maxout_bits_code rep_len k dest n =
    If Lower n (Imm (&(2 ** rep_len - 1)))
      (Assign dest (Op Or [Var dest; ShiftN Lsl (Var n) k]))
      (Assign dest (Op Or [Var dest; Const (all_ones (k + rep_len) k)]))
         :wordLang$prog
End

Definition Make_ptr_bits_code_def:
  Make_ptr_bits_code c tag len dest =
    list_Seq [Assign dest (Op Or
       [Const 1; ShiftN Lsl (Op Sub [Lookup NextFree; Lookup CurrHeap])
           (shift_length c − arch_shift c.arch_width)]);
        Maxout_bits_code c.tag_bits (1 + c.len_bits) dest tag;
        Maxout_bits_code c.len_bits 1 dest len] :wordLang$prog
End

Definition FromList_code_def:
  FromList_code c =
    let limit = MIN (2 ** c.len_size) ((2 ** arch_width_bits c.arch_width) DIV 16) in
    let h = ShiftN Lsl (Var 2) ((arch_width_bits c.arch_width) - c.len_size - 1) in
    let immediate = list_Seq [Assign 6 (ShiftN Lsr (Var 6) 3); Return 0 [6]] in
      list_Seq
          [(* Register 6 contains 16 * tag; even tags from 10 are exceptions. *)
           If Equal 2 (Imm 0)
             (If Lower 6 (Imm 160) immediate
               (If Test 6 (Imm 16) Skip immediate)) Skip;
           BignumHalt 2;
           Assign 1 (Var 2); AllocVar c limit (fromList [();();()]);
           Assign 1 (Lookup NextFree);
           Assign 5 (Op Or [h; Const 3; Var 6]);
           Assign 7 (ShiftN Lsr (Var 2) 1);
           Assign 9 (ShiftN Lsr (Var 6) 4);
           Make_ptr_bits_code c 9 7 3;
           Call NONE (SOME FromList1_location) [0;1;4;2;3;5] NONE]:wordLang$prog
End

Definition FromList1_code_def:
  FromList1_code c =
    (* 0 = return address
       2 = address to write to
       4 = where to lookup what to write
       6 = how many left to write
       8 = value to be returned
      10 = first thing to write *)
    list_Seq
      [Store (Var 2) 10;
       Assign 2 (Op Add [Var 2; Const (& (arch_bytes c.arch_width))]);
       If Equal 6 (Imm 0)
         (list_Seq
            [Set NextFree (Var 2);
             Return 0 [8]])
         (list_Seq
            [Assign 4 (real_addr c 4);
             Assign 10 (Load (Op Add [Var 4; Const (& (arch_bytes c.arch_width))]));
             Assign 4 (Load (Op Add [Var 4; Const (2 * & (arch_bytes c.arch_width))]));
             Assign 6 (Op Sub [Var 6; Const 2]);
             Call NONE (SOME FromList1_location) [0;2;4;6;8;10] NONE])]
      :wordLang$prog
End

Definition RefArray_code_def:
  RefArray_code c =
        list_Seq
          [Assign 1 (ShiftN Lsl (Op Add [(ShiftN Lsr (Var 2) 1); Const 1])
                      (arch_shift c.arch_width));
           Set TriggerGC (Op Sub [Lookup TriggerGC; Var 1]);
           Assign 1 (Op Sub [Lookup EndOfHeap; Var 1]);
           Set EndOfHeap (Var 1);
           (* 3 := return value *)
           Assign 3 (Op Or [ShiftN Lsl (Op Sub [Var 1; Lookup CurrHeap])
               (shift_length c − arch_shift c.arch_width); Const 1]);
           (* compute header *)
           Assign 5 (Op Or [ShiftN Lsl (Var 2)
                              ((arch_width_bits c.arch_width) − c.len_size - 1);
                            Const (& (make_header c 2 0))]);
           (* store header *)
           Store (Var 1) 5;
           Call NONE (SOME Replicate_location)
              (* ret_loc, addr, v, n, ret_val *)
              [0;1;4;2;3] NONE]
        :wordLang$prog
End

Definition Replicate_code_def:
  Replicate_code c =
    (* 0 = return address
       2 = address to write to
       4 = what to write at each location
       6 = how many left to write
       8 = value to be returned *)
    If Equal 6 (Imm 0) (Return 0 [8])
      (list_Seq [Assign 2 (Op Add [Var 2; Const (& (arch_bytes c.arch_width))]);
                 Store (Var 2) 4;
                 Assign 6 (Op Sub [Var 6; Const 2]);
                 Call NONE (SOME Replicate_location) [0;2;4;6;8] NONE])
      :wordLang$prog
End

Definition AddNumSize_def:
  AddNumSize c src =
    If Equal (adjust_var src) (Imm 0) Skip
      (If Test (adjust_var src) (Imm 1)
         (Assign 1 (Op Add [Var 1; Const 2]))
       (Assign 1 (Op Add [Var 1;
         (ShiftN Lsl (ShiftN Lsr
            (Load (real_addr c (adjust_var src)))
               ((arch_width_bits c.arch_width) - c.len_size))) 1]))):wordLang$prog
End

Definition AnyHeader_def:
  AnyHeader c r a t1 (* header *) t2 (* pointer *) t3 (* payload *) =
    If Equal r (Imm 0)
      (list_Seq [Assign 7 (Const 0);
                 Set (Temp t1) (Var r);
                 Set (Temp t2) (Var r);
                 Set (Temp t3) (Var r)])
   (If NotTest r (Imm 1)
      (list_Seq
        [Assign 7 (real_addr c r);
         Set (Temp t2) (Op Add [Var 7; Const (& (arch_bytes c.arch_width))]);
         Set (Temp t1) (Op Add
           [ShiftN Lsl (ShiftN Lsr (Load (Var 7)) ((arch_width_bits c.arch_width) - c.len_size)) 1;
            Op And [Const 1; ShiftN Lsr (Load (Var 7)) 4]]);
         Set (Temp t3) (Const 0)])
   (If NotLess r (Imm 0)
      (list_Seq
        [Set (Temp t1) (Const 2);
         Set (Temp t2) (Lookup (if a then OtherHeap else NextFree));
         Set (Temp t3) (ShiftN Lsr (Var r) 1);
         Assign 7 (Const 0)])
      (list_Seq
        [Set (Temp t1) (Const 3);
         Set (Temp t2) (Lookup (if a then OtherHeap else NextFree));
         Set (Temp t3) (Op Sub [Const 0; ShiftN Asr (Var r) 1]);
         Assign 7 (Const 0)]))) :wordLang$prog
End

Definition ShiftVar_def:
  ShiftVar (bits:num) sh v n =
    if sh = Ror then
      (let m = if n < bits then n else n MOD bits in
         if m = 0 then Var v else ShiftN sh (Var v) m)
    else if n = 0 then Var v
    else if bits <= n then
      if sh = Asr then ShiftN sh (Var v) (bits - 1) else Const 0
    else ShiftN sh (Var v) n
End

Definition AnyArith_code_def:
  AnyArith_code c = list_Seq [
      (* perform allocation *)
      Assign 1 (Const 2);
      AddNumSize c 0;
      AddNumSize c 1;
      Set (Temp 29w) (Var 1);
      AllocVar c (2 ** c.len_size) (fromList [();();()]);
      (* convert smallnums to bignum if necessary *)
      AnyHeader c 2 F 0w 31w 12w;
      AnyHeader c 4 T 1w 30w 11w;
      Get 1 (Temp 11w);
      Store (Lookup OtherHeap) 1;
      Get 1 (Temp 12w);
      Store (Lookup NextFree) 1;
      Get 1 (Temp 29w);
      Assign 2 (Lookup NextFree);
      Set (Temp 29w) (Var 2);
      Set (Temp 3w) (ShiftN Lsr (Var 6) 1);
      Assign 3 (Const 0);
      (* zero out result array *)
      Call (SOME ([0],(fromList [()],LN),Skip,AnyArith_location,2))
        (SOME Replicate_location) [2;3;1;0] NONE;
      (* perform bignum calculation *)
      Set (Temp 29w) (Op Add [Lookup (Temp 29w); Const (& (arch_bytes c.arch_width))]);
      Call (SOME ([1],(fromList [()],LN),Skip,AnyArith_location,3))
        (SOME Bignum_location) [] NONE;
      (* convert bignum to smallnum if possible without loss of info *)
      Get 1 (Temp 10w);
      If Test 1 (Reg 1) (Return 0 [1]) Skip;
      Assign 3 (Load (Op Add [Lookup NextFree; Const (& (arch_bytes c.arch_width))]));
      If Equal 1 (Imm 2)
        (Seq (Assign 5 (ShiftN Lsr (Var 3) ((arch_width_bits c.arch_width) - 2)))
             (If Test 5 (Reg 5)
                (Seq (Assign 1 (ShiftN Lsl (Var 3) 1))
                     (Return 0 [1]))
                Skip))
        (If Equal 1 (Imm 3)
          (Seq (Assign 5 (ShiftN Lsr (Op Sub [Var 3; Const 1])
                            ((arch_width_bits c.arch_width) - 2)))
               (If Test 5 (Reg 5)
                  (Seq (Assign 1 (Op Sub [Const 0; ShiftN Lsl (Var 3) 1]))
                       (Return 0 [1]))
                  Skip))
          (Assign 5 (Const 0)));
      (* return the bignum *)
      Assign 5 (Lookup NextFree);
      Assign 6 (ShiftVar (arch_width_bits c.arch_width) Lsr 1 1);
      Assign 8 (Op And [Var 1; Const 1]);
      Assign 7 (Op Or [Const 15;
                       ShiftVar (arch_width_bits c.arch_width) Lsl 6 ((arch_width_bits c.arch_width) − c.len_size);
                       ShiftVar (arch_width_bits c.arch_width) Lsl 8 4]);
      Store (Var 5) 7;
      Assign 1 (Op Sub [Var 5; Lookup CurrHeap]);
      Assign 1 (Op Or [ShiftVar (arch_width_bits c.arch_width) Lsl 1 (shift_length c − arch_shift c.arch_width); Const 1]);
      Set NextFree (Op Add [Var 5; Const (& (arch_bytes c.arch_width));
                            ShiftVar (arch_width_bits c.arch_width) Lsl 6 (arch_shift c.arch_width)]);
      Return 0 [1]]:wordLang$prog
End

Definition Add_code_def:
  Add_code = Seq (Assign 6 (Const (& (2 * 0))))
                 (Call NONE (SOME AnyArith_location) [0;2;4;6] NONE)
             :wordLang$prog
End

Definition Sub_code_def:
  Sub_code = Seq (Assign 6 (Const (& (2 * 1))))
                 (Call NONE (SOME AnyArith_location) [0;2;4;6] NONE)
             :wordLang$prog
End

Definition Mul_code_def:
  Mul_code = Seq (Assign 6 (Const (& (2 * 4))))
                 (Call NONE (SOME AnyArith_location) [0;2;4;6] NONE)
             :wordLang$prog
End

Definition Div_code_def:
  Div_code = Seq (Assign 6 (Const (& (2 * 5))))
                 (Call NONE (SOME AnyArith_location) [0;2;4;6] NONE)
             :wordLang$prog
End

Definition Mod_code_def:
  Mod_code = Seq (Assign 6 (Const (& (2 * 6))))
                 (Call NONE (SOME AnyArith_location) [0;2;4;6] NONE)
             :wordLang$prog
End

Definition Install_code_def:
  Install_code c =
      (* 2 is the end of the installed data, 4 the code string *)
      list_Seq [Assign 1 (Lookup BitmapBuffer);
                Assign 5 (Lookup CodeBuffer);
                Assign 3 (real_addr c 4);
                Assign 7 (ShiftN Lsr (Load (Var 3))
                            ((arch_width_bits c.arch_width) - arch_shift c.arch_width - c.len_size));
                Assign 7 (Op Sub [Var 7; Const (& (arch_bytes c.arch_width))]);
                Assign 3 (Op Add [Var 3; Const (& (arch_bytes c.arch_width))]);
                Set BitmapBuffer (Var 2);
                Set CodeBuffer (Op Add [Var 5; Var 7]);
                Install 3 7 5 1 2 (LS (),LN);
                Return 0 [3]]
   :wordLang$prog
End

Definition InstallData_code_def:
  InstallData_code c =
       If Test 4 (Imm 1)
        (list_Seq [Call NONE (SOME Install_location) [0;2;6] NONE])
        (list_Seq [Assign 3 (real_addr c 4);
                   Assign 4 (Load (Op Add [Var 3; Const (& (arch_bytes c.arch_width))]));
                   Assign 4 (real_addr c 4);
                   Assign 4 (Load (Op Add [Var 4; Const (& (arch_bytes c.arch_width))]));
                   DataBufferWrite 2 4;
                   Assign 2 (Op Add [Var 2; Const (& (arch_bytes c.arch_width))]);
                   Assign 4 (Load (Op Add [Var 3; Const (2 * & (arch_bytes c.arch_width))]));
                   Call NONE (SOME InstallData_location) [0;2;4;6] NONE])
   :wordLang$prog
End

Definition Compare1_code_def:
  Compare1_code c =
    (* l is 2, a1 is 4, a2 is 6 *)
    If Equal 2 (Imm 0)
      (Seq (Assign 2 (Const 1)) (Return 0 [2]))
      (list_Seq
         [Assign 8 (Load (Var 4));
          Assign 9 (Load (Var 6));
          If Equal 8 (Reg 9)
            (list_Seq
               [Assign 2 (Op Sub [Var 2; Const 1]);
                Assign 4 (Op Sub [Var 4; Const (& (arch_bytes c.arch_width))]);
                Assign 6 (Op Sub [Var 6; Const (& (arch_bytes c.arch_width))]);
                Call NONE (SOME Compare1_location) [0;2;4;6] NONE])
            (If Lower 8 (Reg 9)
              (Seq (Assign 2 (Const 0)) (Return 0 [2]))
              (Seq (Assign 2 (Const 2)) (Return 0 [2])))]) :wordLang$prog
End

Definition Compare_code_def:
  Compare_code c =
    (* this code can assume that the arguments (2 and 4) are not both
       small numbers *)
    If Test 2 (Imm 1) (* 1st arg is small number, means that 2nd must be bigum *)
      (list_Seq [Assign 1 (Load (real_addr c 4)); (* loads header of 2nd arg *)
                 If Test 1 (Imm 16)
                   (Seq (Assign 2 (Const 0)) (Return 0 [2]))
                   (Seq (Assign 2 (Const 2)) (Return 0 [2]))])
   (If Test 4 (Imm 1) (* 2nd arg is small number: 1st must be bigum *)
      (list_Seq [Assign 1 (Load (real_addr c 2)); (* loads header of 1st arg *)
                 If Test 1 (Imm 16)
                   (Seq (Assign 2 (Const 2)) (Return 0 [2]))
                   (Seq (Assign 2 (Const 0)) (Return 0 [2]))])
      (list_Seq [Assign 11 (real_addr c 2);
                 Assign 1 (Load (Var 11)); (* loads header of 1st arg *)
                 Assign 13 (real_addr c 4);
                 Assign 3 (Load (Var 13)); (* loads header of 2nd arg *)
                 Assign 6 (ShiftN Lsr (Var 1) (((arch_width_bits c.arch_width) − c.len_size)));
                 Assign 8 (ShiftN Lsr (Var 3) (((arch_width_bits c.arch_width) − c.len_size)));
                 If Equal 1 (Reg 3) (* headers are the same *)
                   (list_Seq
                     [Assign 2 (Op Add [Var 11;ShiftN Lsl (Var 6)(arch_shift c.arch_width)]);
                      Assign 4 (Op Add [Var 13;ShiftN Lsl (Var 6)(arch_shift c.arch_width)]);
                      If Test 1 (Imm 16)
                       (Call NONE (SOME Compare1_location) [0;6;2;4] NONE)
                       (Call NONE (SOME Compare1_location) [0;6;4;2] NONE)])
                   (* headers are not the same *)
                   (If Test 1 (Imm 16)
                      (If Test 3 (Imm 16)
                         (If Lower 6 (Reg 8)
                            (Seq (Assign 2 (Const 0)) (Return 0 [2]))
                            (Seq (Assign 2 (Const 2)) (Return 0 [2])))
                         (Seq (Assign 2 (Const 2)) (Return 0 [2])))
                      (If Test 3 (Imm 16)
                         (Seq (Assign 2 (Const 0)) (Return 0 [2]))
                         (If Lower 6 (Reg 8)
                            (Seq (Assign 2 (Const 2)) (Return 0 [2]))
                            (Seq (Assign 2 (Const 0)) (Return 0 [2])))))])) :wordLang$prog
End

Definition Equal1_code_def:
  (Equal1_code c:wordLang$prog) =
    list_Seq [
      If Equal 2 (Imm 0)
        (Seq (Assign 2 (Const 1)) (Return 0 [2])) Skip;
      Assign 1 (Load (Var 4));
      Assign 3 (Load (Var 6));
      Call (SOME ([5],(list_insert [0;2;4;6] LN,LN),Skip,Equal1_location,2))
        (SOME Equal_location) [1;3] NONE;
      If Equal 5 (Imm 1) Skip (Return 0 [5]);
      Assign 2 (Op Sub [Var 2; Const 1]);
      Assign 4 (Op Add [Var 4; Const (& (arch_bytes c.arch_width))]);
      Assign 6 (Op Add [Var 6; Const (& (arch_bytes c.arch_width))]);
      Call NONE (SOME Equal1_location) [0;2;4;6] NONE]
End

Definition Equal_code_def:
  (Equal_code c:wordLang$prog) =
    (* Return 0, 1 or 2 for less, equal or greater, respectively. *)
    let answer n = Seq (Assign 2 (Const n)) (Return 0 [2]) in
    let cmp test left right =
      If Equal left (Reg right) (answer 1)
        (If test left (Reg right) (answer 0) (answer 2)) in
    let bytes = &(arch_bytes c.arch_width) in
    let len_shift = arch_width_bits c.arch_width - c.len_size in
    let byte_names = list_insert [0;6;8;10;20;40] LN in
    list_Seq [
      If Equal 2 (Reg 4) (answer 1) Skip;
      Assign 1 (Op Or [Var 2; Var 4]);
      If Test 1 (Imm 1) (cmp Less 2 4) Skip;
      If Test 2 (Imm 1)
        (list_Seq [
          Assign 1 (Load (real_addr c 4));
          If Test 1 (Imm 12)
            (list_Seq [
              Assign 6 (ShiftN Lsr (Var 1) len_shift);
              If Equal 6 (Imm 0)
                (list_Seq [
                  Assign 6 (ShiftN Lsr (Var 2) 1);
                  Assign 8 (ShiftN Lsr (Op And [Var 1; Const (tag_mask c)]) 4);
                  cmp Lower 6 8])
                (answer 0)])
            (Call NONE (SOME Compare_location) [0;2;4] NONE)]) Skip;
      If Test 4 (Imm 1)
        (list_Seq [
          Assign 1 (Load (real_addr c 2));
          If Test 1 (Imm 12) (answer 2)
            (Call NONE (SOME Compare_location) [0;2;4] NONE)]) Skip;
      Assign 20 (real_addr c 2);
      Assign 40 (real_addr c 4);
      Assign 21 (Load (Var 20));
      Assign 41 (Load (Var 40));
      If Test 21 (Imm 12)
        (list_Seq [
          Assign 6 (ShiftN Lsr (Var 21) len_shift);
          If Equal 6 (Imm 0) Skip
            (list_Seq [
              Assign 1 (Op And [Var 21; Const (int_or (tag_mask c) 2)]);
              If Equal 1 (Imm (&(16 * closure_tag + 2))) (answer 1) Skip;
              If Equal 1 (Imm (&(16 * partial_app_tag + 2))) (answer 1) Skip]);
          Assign 8 (ShiftN Lsr (Var 41) len_shift);
          If Equal 21 (Reg 41)
            (list_Seq [
              Assign 20 (Op Add [Var 20; Const bytes]);
              Assign 40 (Op Add [Var 40; Const bytes]);
              Call NONE (SOME Equal1_location) [0;6;20;40] NONE]) Skip;
          Assign 23 (ShiftN Lsr (Op And [Var 21; Const (tag_mask c)]) 4);
          Assign 43 (ShiftN Lsr (Op And [Var 41; Const (tag_mask c)]) 4);
          If Lower 23 (Imm 10) Skip
            (If Test 23 (Imm 1) (answer 2) Skip);
          If Equal 23 (Reg 43) (cmp Lower 6 8) Skip;
          If Equal 6 (Imm 0) (answer 0) Skip;
          If Equal 8 (Imm 0) (answer 2) Skip;
          cmp Lower 23 43]) Skip;
      (* Distinct mutable references compare as greater in either direction. *)
      If Test 21 (Imm 4) (answer 2) Skip;
      If Test 21 (Imm 8)
        (list_Seq [
          If NotTest 21 (Imm 16) (answer 2) Skip;
          Assign 6 (ShiftN Lsr (Var 21) (len_shift - arch_shift c.arch_width));
          Assign 8 (ShiftN Lsr (Var 41) (len_shift - arch_shift c.arch_width));
          Assign 10 (Var 6);
          If Lower 8 (Reg 6) (Assign 10 (Var 8)) Skip;
          Assign 20 (Op Add [Var 20; Const bytes]);
          Assign 40 (Op Add [Var 40; Const bytes]);
          Loop (SOME byte_names)
            (If Equal 10 (Imm bytes) (cmp Lower 6 8)
              (list_Seq [
                Inst (Mem Load8 1 (Addr 20 0));
                Inst (Mem Load8 3 (Addr 40 0));
                If Equal 1 (Reg 3) Skip (cmp Lower 1 3);
                Assign 20 (Op Add [Var 20; Const 1]);
                Assign 40 (Op Add [Var 40; Const 1]);
                Assign 10 (Op Sub [Var 10; Const 1]);
                Continue 0])) byte_names]) Skip;
      Assign 1 (Op And [Var 21; Const (tag_mask c)]);
      If Equal 1 (Imm (&(4 * word64_tag)))
        (list_Seq [
          Assign 1 (Load (Op Add [Var 20; Const bytes]));
          Assign 3 (Load (Op Add [Var 40; Const bytes]));
          If Equal 1 (Reg 3) Skip (cmp Lower 1 3);
          (if c.arch_width = Arch32 then
             list_Seq [
               Assign 1 (Load (Op Add [Var 20; Const (2 * bytes)]));
               Assign 3 (Load (Op Add [Var 40; Const (2 * bytes)]))]
           else Skip);
          cmp Lower 1 3]) Skip;
      Call NONE (SOME Compare_location) [0;2;4] NONE]
End

Definition LongDiv_code_def:
  (LongDiv_code c:wordLang$prog) =
    if c.has_longdiv then
      list_Seq [Inst (Arith (LongDiv 1 3 2 4 6));
                Set (Temp 28w) (Var 3);
                Return 0 [1]]
    else
      Seq (Assign 10 (Const 0))
     (Seq (Assign 11 (Const (& (arch_width_bits c.arch_width))))
          (Call NONE (SOME LongDiv1_location) [0;11;6;10;10;4;2] NONE))
End

Definition LongDiv1_code_def:
  LongDiv1_code c =
    if c.has_longdiv then Skip else
    (* the following code is based on multiwordTheory.single_div_loop_def *)
      If Test 2 (Reg 2)
        (Seq (Set (Temp 28w) (Var 10):wordLang$prog) (Return 0 [8]))
        (list_Seq [Assign 6 (Op Or [ShiftVar (arch_width_bits c.arch_width) Lsr 6 1;
                                    ShiftVar (arch_width_bits c.arch_width) Lsl 4 ((arch_width_bits c.arch_width) - 1)]);
                   Assign 4 (ShiftVar (arch_width_bits c.arch_width) Lsr 4 1);
                   Assign 8 (ShiftVar (arch_width_bits c.arch_width) Lsl 8 1);
                   Assign 2 (Op Sub [Var 2; Const 1]);
                   If Lower 12 (Reg 4)
                     (Call NONE (SOME LongDiv1_location)
                       [0;2;4;6;8;10;12] NONE) Skip;
                   If Equal 12 (Reg 4)
                     (If Lower 10 (Reg 6)
                        (Call NONE (SOME LongDiv1_location)
                           [0;2;4;6;8;10;12] NONE) Skip) Skip;
                   Assign 8 (Op Add [Var 8; Const 1]);
                   Assign 16 (Op Xor [Var 6; Const (-1)]);
                   Assign 14 (Op Xor [Var 4; Const (-1)]);
                   Assign 1 (Const 1);
                   Inst (Arith (AddCarry 10 10 16 1));
                   Inst (Arith (AddCarry 12 12 14 1));
                   Call NONE (SOME LongDiv1_location) [0;2;4;6;8;10;12] NONE])
End

Definition get_lowerbits_def:
  get_lowerbits conf (w:int) =
    int_or (w % &(2 ** small_shift_length conf)) 1
End

Definition Append_code_def:
  Append_code c =
    (case encode_header c 0 2 of
     | NONE => Skip  :wordLang$prog
     | SOME header =>
        If Test 4 (Imm 1) (Return 0 [2])
          (list_Seq
            [Set (Temp 0w) (Var 2);
             Set (Temp 1w) (Var 4);
             Assign 1 (Lookup NextFree);
             Assign 3 (Const (& header));
             Assign 5 (Op Sub [Lookup TriggerGC; Var 1]);
             Assign 7 (Op Or [ShiftN Lsl (Op Sub [Var 1; Lookup CurrHeap])
                                   (shift_length c − arch_shift c.arch_width);
                              Const (get_lowerbits c (ptr_bits c 0 2))]);
             Set (Temp 2w) (Var 7);
             Call NONE (SOME AppendMainLoop_location) [0; 1; 4; 3; 5; 7] NONE]))
End

Definition AppendMainLoop_code_def:
  AppendMainLoop_code c =
    list_Seq
      [Assign 1 (real_addr c 4);
       Assign 3 (Load (Op Add [Var 1; Const (& (arch_bytes c.arch_width))]));
       Assign 5 (Load (Op Add [Var 1; Const (2 * & (arch_bytes c.arch_width))]));
       If Lower 8 (Imm (3 * &(arch_bytes c.arch_width)))
         (* unlucky case: GC is needed *)
         (Seq (Assign 1 (Const 0))
              (Call NONE (SOME AppendLenLoop_location) [0; 4; 1] NONE)) Skip;
       Store (Var 2) 6;
       Store (Op Add [Var 2; Const (& (arch_bytes c.arch_width))]) 3;
       If Test 5 (Imm 1) Skip (* cons case: *)
         (list_Seq
           [Assign 10 (Op Add [Var 10;
              Const (& (3 * 2 ** shift_length c))]);
            Assign 8 (Op Sub [Var 8; Const (3 * & (arch_bytes c.arch_width))]);
            Store (Op Add [Var 2; Const (2 * & (arch_bytes c.arch_width))]) 10;
            Assign 2 (Op Add [Var 2; Const (3 * & (arch_bytes c.arch_width))]);
            Call NONE (SOME AppendMainLoop_location) [0; 2; 5; 6; 8; 10] NONE]);
       (* nil case *)
       Assign 1 (Lookup (Temp 0w)); (* arg 2 to append *)
       Assign 3 (Lookup (Temp 2w)); (* ret value *)
       Store (Op Add [Var 2; Const (2 * & (arch_bytes c.arch_width))]) 1;
       Set NextFree (Op Add [Var 2; Const (3 * & (arch_bytes c.arch_width))]);
       Return 0 [3]] :wordLang$prog
End

Definition AppendLenLoop_code_def:
  (AppendLenLoop_code c:wordLang$prog) =
    If Test 2 (Imm 1)
      (list_Seq
        [Assign 1 (Op Sub [Lookup TriggerGC; Lookup NextFree]);
         Assign 1 (Op Add [Var 4; ShiftVar (arch_width_bits c.arch_width) Lsr 1 (arch_shift c.arch_width - 1)]);
         Assign 4 (Lookup (Temp 0w));
         Assign 2 (Lookup (Temp 1w));
         AllocVar c ((2 ** arch_width_bits c.arch_width) DIV 8 - 1) (fromList [();()]);
         Call NONE (SOME Append_location) [0; 4; 2] NONE])
      (list_Seq
        [Assign 2 (Load (Op Add [real_addr c 2; Const (2 * & (arch_bytes c.arch_width))]));
         Assign 4 (Op Add [Var 4; Const 6]);
         Call NONE (SOME AppendLenLoop_location) [0; 2; 4] NONE])
End

Definition XorLoop_code_def:
  XorLoop_code c =
    If Lower 6 (Imm 2)
      (If Equal 6 (Imm 0)
         (list_Seq [Assign 1 (Const 0);
                    Return 0 [1]])
         (list_Seq [Assign 5 (Load (Var 4));
                    Assign 3 (Load (Var 2));
                    Assign 7 (Op Xor [Var 5; Var 3]);
                    Store (Var 2) 7;
                    Assign 1 (Const 0);
                    Return 0 [1]]))
      (list_Seq [Assign 5 (Load (Var 4));
                 Assign 3 (Load (Var 2));
                 Assign 9 (Load (Op Add [Var 4; Const (& (arch_bytes c.arch_width))]));
                 Assign 7 (Load (Op Add [Var 2; Const (& (arch_bytes c.arch_width))]));
                 Assign 6 (Op Sub [Var 6; Const 2]);
                 Assign 5 (Op Xor [Var 5; Var 3]);
                 Assign 9 (Op Xor [Var 9; Var 7]);
                 Store (Var 2) 5;
                 Store (Op Add [Var 2; Const (& (arch_bytes c.arch_width))]) 9;
                 Assign 4 (Op Add [Var 4; Const (2 * & (arch_bytes c.arch_width))]);
                 Assign 2 (Op Add [Var 2; Const (2 * & (arch_bytes c.arch_width))]);
                 Call NONE (SOME XorLoop_location) [0;2;4;6] NONE]) :wordLang$prog
End

Definition StringCmpLoop_code_def:
  StringCmpLoop_code c =
    If Equal 6 (Imm (&(arch_bytes c.arch_width)))
      (Return 0 [8;10])
      (list_Seq
         [Inst (Mem Load8 1 (Addr 2 0));
          Inst (Mem Load8 3 (Addr 4 0));
          If NotEqual 1 (Reg 3) (Return 0 [1;3]) Skip;
          Assign 2 (Op Add [Var 2; Const 1]);
          Assign 4 (Op Add [Var 4; Const 1]);
          Assign 6 (Op Sub [Var 6; Const 1]);
          Call NONE (SOME StringCmpLoop_location) [0;2;4;6;8;10] NONE]) :wordLang$prog
End

Definition ScanByte_step_def:
  ScanByte_step neq =
    list_Seq
      [Inst (Mem Load8 1 (Addr 4 0));
       If (if neq then NotEqual else Equal) 1 (Reg 2) (Return 0 [8]) Skip;
       Assign 4 (Op Add [Var 4; Const 1]);
       Assign 6 (Op Sub [Var 6; Const 1]);
       Assign 8 (Op Add [Var 8; Const 2]);
       Continue 0] :wordLang$prog
End

Definition ScanByte_tail_code_def:
  ScanByte_tail_code neq =
    let names = fromAList [(0,());(2,());(4,());(6,());(8,())] in
    Loop (SOME names)
      (If Equal 6 (Imm 0) (Return 0 [8]) (ScanByte_step neq)) names
      :wordLang$prog
End

Definition ScanByte_word_body_def:
  ScanByte_word_body c neq =
    let bytes = arch_bytes c.arch_width in
    let ones = if bytes = 4 then 0x01010101 else 0x0101010101010101 in
    If Lower 6 (Imm (&bytes)) (Break 0)
      (list_Seq
        [Assign 1 (Op Xor [Load (Var 4); Var 10]);
         (if neq then If NotEqual 1 (Imm 0) (Break 0) Skip else
            list_Seq
              [Assign 3 (Op And
                 [Op Sub [Var 1; Const ones];
                  Op Xor [Var 1; Const (-1)]]);
               If NotTest 3 (Imm (128 * ones)) (Break 0) Skip]);
         Assign 4 (Op Add [Var 4; Const (&bytes)]);
         Assign 6 (Op Sub [Var 6; Const (&bytes)]);
         Assign 8 (Op Add [Var 8; Const (2 * &bytes)]);
         Continue 0]) :wordLang$prog
End

Definition ScanByte_bulk_def:
  ScanByte_bulk c neq =
    let names = fromAList [(0,());(2,());(4,());(6,());(8,())] in
    Seq (Loop (SOME (insert 10 () names)) (ScanByte_word_body c neq) names)
      (ScanByte_tail_code neq) :wordLang$prog
End

Definition ScanByte_code_def:
  ScanByte_code c neq =
    let bytes = arch_bytes c.arch_width in
    let names = fromAList [(0,());(2,());(4,());(6,());(8,())] in
    list_Seq
      [(* Scan the unaligned prefix. *)
       Loop (SOME names)
         (If Equal 6 (Imm 0) (Return 0 [8])
           (If Test 4 (Imm (&bytes - 1)) (Break 0) (ScanByte_step neq)))
         names;
       If Lower 6 (Imm (&bytes)) (ScanByte_tail_code neq)
         (list_Seq
           [Assign 10 (Op Or [Var 2; ShiftN Lsl (Var 2) 8]);
            Assign 10 (Op Or [Var 10; ShiftN Lsl (Var 10) 16]);
            (if bytes = 4 then Skip else
               Assign 10 (Op Or [Var 10; ShiftN Lsl (Var 10) 32]));
            ScanByte_bulk c neq])] :wordLang$prog
End

Definition ScanEq_code_def:
  ScanEq_code c = ScanByte_code c F
End

Definition ScanNeq_code_def:
  ScanNeq_code c = ScanByte_code c T
End

Definition get_names_def:
  (get_names NONE = LN) /\
  (get_names (SOME x) = x)
End

Definition LoadWord64_def:
  LoadWord64 c i j =
    Assign i (Load (Op Add [real_addr c j; Const (& (arch_bytes c.arch_width))])):wordLang$prog
End

Definition LoadBignum_def:
  LoadBignum c header word1 k = list_Seq [
    Assign word1 (real_addr c k);
    Assign header (Load (Var word1));
    Assign word1 (Load (Op Add [Var word1; Const (& (arch_bytes c.arch_width))]))]
      :wordLang$prog
End

Definition WriteWord64_def:
  (* also works for storing bignums of length 1 *)
  WriteWord64 c (header:num) dest i =
    list_Seq [Assign 1 (Lookup NextFree);
              Store (Op Add [Var 1; Const (& (arch_bytes c.arch_width))]) i;
              Assign 3 (Const (& header));
              Store (Var 1) 3;
              Set NextFree (Op Add [Var 1; Const (2 * & (arch_bytes c.arch_width))]);
              Assign (adjust_var dest)
                (Op Or [ShiftN Lsl (Op Sub [Var 1; Lookup CurrHeap])
                          (shift_length c − arch_shift c.arch_width);
                        Const 1])]:wordLang$prog
End

Definition WriteWord64_on_32_def:
  WriteWord64_on_32 c (header:num) dest i1 i2 =
    list_Seq [Assign 1 (Lookup NextFree);
              Store (Op Add [Var 1; Const (& (arch_bytes c.arch_width))]) i2;
              Store (Op Add [Var 1; Const (2 * & (arch_bytes c.arch_width))]) i1;
              Assign 3 (Const (& header));
              Store (Var 1) 3;
              Set NextFree (Op Add [Var 1; Const (3 * & (arch_bytes c.arch_width))]);
              Assign (adjust_var dest)
                (Op Or [ShiftN Lsl (Op Sub [Var 1; Lookup CurrHeap])
                          (shift_length c − arch_shift c.arch_width);
                        Const 1])]:wordLang$prog
End

Definition WriteWord32_on_32_def:
  (WriteWord32_on_32 c header dest i1:wordLang$prog) =
     list_Seq
       [Assign 1 (Lookup NextFree);
        Store (Op Add [Var 1; Const (& (arch_bytes c.arch_width))]) i1;
        Assign 3 (Const (& header)); Store (Var 1) 3;
        Set NextFree (Op Add [Var 1; Const (2 * & (arch_bytes c.arch_width))]);
        Assign (adjust_var dest)
          (Op Or
             [ShiftN Lsl (Op Sub [Var 1; Lookup CurrHeap])
                (shift_length c − arch_shift c.arch_width); Const 1])]
End

Definition WordOp64_on_32_def:
  WordOp64_on_32 (opw:opw) =
    case opw of
    | Andw => list_Seq [Assign 29 (Const 0);
                        Assign 27 (Const 0);
                        Assign 33 (Op And [Var 13; Var 23]);
                        Assign 31 (Op And [Var 11; Var 21])]
    | Orw =>  list_Seq [Assign 29 (Const 0);
                        Assign 27 (Const 0);
                        Assign 33 (Op Or [Var 13; Var 23]);
                        Assign 31 (Op Or [Var 11; Var 21])]
    | Xor =>  list_Seq [Assign 29 (Const 0);
                        Assign 27 (Const 0);
                        Assign 33 (Op Xor [Var 13; Var 23]);
                        Assign 31 (Op Xor [Var 11; Var 21])]
    | Add =>  list_Seq [Assign 29 (Const 0);
                        Assign 27 (Const 0);
                        Inst (Arith (AddCarry 33 13 23 29));
                        Inst (Arith (AddCarry 31 11 21 29))]
    | Sub =>  list_Seq [Assign 29 (Const 1);
                        Assign 27 (Op Xor [Const (-1); Var 23]);
                        Inst (Arith (AddCarry 33 13 27 29));
                        Assign 27 (Op Xor [Const (-1); Var 21]);
                        Inst (Arith (AddCarry 31 11 27 29))]
End

Definition WordShift64_on_32_def:
  (WordShift64_on_32 sh n:wordLang$prog) = list_Seq
    (* inputs in 11 and 13, writes results in 31 and 33 *)
    (if sh = Ror then
      (let n = n MOD 64 in
        (if n < 32 then
           [Assign 33 (Op Or [ShiftVar (32) Lsl 11 (32 - n);
                              ShiftVar (32) Lsr 13 n]);
            Assign 31 (Op Or [ShiftVar (32) Lsl 13 (32 - n);
                              ShiftVar (32) Lsr 11 n])]
         else
           [Assign 33 (Op Or [ShiftVar (32) Lsl 13 (64 - n);
                              ShiftVar (32) Lsr 11 (n - 32)]);
            Assign 31 (Op Or [ShiftVar (32) Lsl 11 (64 - n);
                              ShiftVar (32) Lsr 13 (n - 32)])]))
    else
      if n < 32 then
        (case sh of
         | Lsl => [Assign 33 (ShiftVar (32) sh 13 n);
                   Assign 31 (Op Or [ShiftVar (32) Lsr 13 (32 - n);
                                     ShiftVar (32) sh 11 n])]
         | Lsr => [Assign 33 (Op Or [ShiftVar (32) Lsl 11 (32 - n);
                                     ShiftVar (32) sh 13 n]);
                   Assign 31 (ShiftVar (32) sh 11 n)]
         | Asr => [Assign 33 (Op Or [ShiftVar (32) Lsl 11 (32 - n);
                                     ShiftVar (32) Lsr 13 n]);
                   Assign 31 (ShiftVar (32) sh 11 n)]
         | Ror => [])
      else
        (case sh of
         | Lsl => [Assign 33 (Const 0); Assign 31 (ShiftVar (32) sh 13 (n - 32))]
         | Lsr => [Assign 33 (ShiftVar (32) sh 11 (n - 32)); Assign 31 (Const 0)]
         | Asr => [Assign 33 (ShiftVar (32) sh 11 (n - 32));
                   Assign 31 (ShiftVar (32) sh 11 32)]
         | Ror => []))
End

Definition WordShiftVar64_def:
  WordShiftVar64 sh =
    (* shifts 3 by 5 *)
    case sh of
    | Ror => Assign 3 (Shift Ror (Var 3) (Op And [Var 5; Const 63]))
    | _ => If Lower 5 (Imm 64) (Assign 3 (Shift sh (Var 3) (Var 5)))
             (Assign 3 (if sh = Asr then ShiftN Asr (Var 3) 63 else Const 0))
           : wordLang$prog
End

Definition WordShiftVar64_on_32_def:
  WordShiftVar64_on_32 sh = list_Seq
    (* shifts 11,13 by 21,23, writes results in 31 and 33 *)
    [if sh = Ror then Assign 23 (Op And [Var 23; Const 63]) else
       Seq (If Equal 21 (Imm 0) Skip (Assign 23 (Const 64)))
           (If Lower 23 (Imm 64) Skip
              (list_Seq ((if sh = Asr then [] else
                            [Assign 11 (Const 0); Assign 13 (Const 0)]) ++
                         [Assign 23 (Const 63)])));
     If Lower 23 (Imm 32) Skip
       (list_Seq [WordShift64_on_32 sh 32; Move 0 [(11,31);(13,33)];
                  Assign 23 (Op Sub [Var 23; Const 32])]);
     Assign 33 (if sh = Lsl then Shift Lsl (Var 13) (Var 23) else
                  Op Or [Shift Lsr (Var 13) (Var 23);
                         Shift Lsl (ShiftN Lsl (Var 11) 1)
                           (Op Sub [Const 31; Var 23])]);
     Assign 31 (case sh of
                | Lsl => Op Or [Shift Lsl (Var 11) (Var 23);
                                Shift Lsr (ShiftN Lsr (Var 13) 1)
                                  (Op Sub [Const 31; Var 23])]
                | Ror => Op Or [Shift Lsr (Var 11) (Var 23);
                                Shift Lsl (ShiftN Lsl (Var 13) 1)
                                  (Op Sub [Const 31; Var 23])]
                | _ => Shift sh (Var 11) (Var 23))] : wordLang$prog
End

Definition ShiftW8_def:
  ShiftW8 (bits:num) sh e k =
    case sh of
    | Lsl => ShiftN Lsr (Shift Lsl (ShiftN Lsl e (bits - 9)) k)
                    (bits - 9)
    | Lsr => ShiftN Lsl (Shift Lsr (ShiftN Lsr e 1) k) 1
    | Asr => ShiftN Lsl (ShiftN Lsr (Shift Asr (ShiftN Lsl e (bits - 9)) k)
                                (bits - 8)) 1
    | Ror => Op Or [ShiftN Lsl (Shift Lsr (ShiftN Lsr e 1) k) 1;
                    ShiftN Lsr (Shift Lsl (ShiftN Lsl e (bits - 9))
                                  (Op Sub [Const 8; k])) (bits - 9)]
End

Definition Smallnum_def:
  Smallnum (i:int) = 2 * i
End

Overload FALSE_CONST = “wordLang$Const 0”
Overload TRUE_CONST  = “wordLang$Const 2”

Definition MemEqList_def:
  (MemEqList (c:data_to_word$config) (a:int) [] = (Assign 1 TRUE_CONST):wordLang$prog) /\
  (MemEqList c a ((w:int)::ws) =
     Seq (Assign 5 (Load (Op Add [Var 3; Const a])))
         (If Equal 5 (Imm w) (MemEqList c (a + &(arch_bytes c.arch_width)) ws) Skip))
End

Definition get_gen_size_def:
  (get_gen_size aw [] = -&(arch_bytes aw)) /\
  (get_gen_size aw (x::xs) =
     if arch_bytes aw * x < 2 ** arch_width_bits aw
     then &(arch_bytes aw * x)
     else -&(arch_bytes aw))
End

Definition fp_cmp_inst_def:
  fp_cmp_inst FP_Less = FPLess 3 0 1 /\
  fp_cmp_inst FP_LessEqual = FPLessEqual 3 0 1 /\
  fp_cmp_inst FP_Greater = FPLess 3 1 0 /\
  fp_cmp_inst FP_GreaterEqual = FPLessEqual 3 1 0 /\
  fp_cmp_inst FP_Equal = FPEqual 3 0 1
End

Definition fp_top_inst_def:
  fp_top_inst fpSem$FP_Fma = FPFma 0 1 2
End

Definition fp_bop_inst_def:
  fp_bop_inst fpSem$FP_Add = FPAdd 0 0 1 /\
  fp_bop_inst fpSem$FP_Sub = FPSub 0 0 1 /\
  fp_bop_inst fpSem$FP_Mul = FPMul 0 0 1 /\
  fp_bop_inst fpSem$FP_Div = FPDiv 0 0 1
End

Definition fp_uop_inst_def:
  fp_uop_inst fpSem$FP_Neg = FPNeg 1 0 /\
  fp_uop_inst fpSem$FP_Abs = FPAbs 1 0 /\
  fp_uop_inst fpSem$FP_Sqrt = FPSqrt 1 0
End

Definition arg1_def:
  arg1 vs f x = case vs of | [v1] => f v1 | _ => x
End

Definition arg2_def:
  arg2 vs f x = case vs of | [v1;v2] => f v1 v2 | _ => x
End

Definition arg3_def:
  arg3 vs f x = case vs of | [v1;v2;v3] => f v1 v2 v3 | _ => x
End

Definition arg4_def:
  arg4 vs f x = case vs of | [v1;v2;v3;v4] => f v1 v2 v3 v4 | _ => x
End

Theorem arg2_pmatch:
   arg2 vs f x = pmatch vs of | [v1;v2] => f v1 v2 | _ => x
Proof
  CONV_TAC(RAND_CONV patternMatchesLib.PMATCH_ELIM_CONV) \\ fs [arg2_def]
QED

Theorem arg3_pmatch:
   arg3 vs f x = pmatch vs of | [v1;v2;v3] => f v1 v2 v3 | _ => x
Proof
  CONV_TAC(RAND_CONV patternMatchesLib.PMATCH_ELIM_CONV) \\ fs [arg3_def]
QED

Theorem arg4_pmatch:
   arg4 vs f x = pmatch vs of | [v1;v2;v3;v4] => f v1 v2 v3 v4 | _ => x
Proof
  CONV_TAC(RAND_CONV patternMatchesLib.PMATCH_ELIM_CONV) \\ fs [arg4_def]
QED

val assign_defs = ref ([]:thm list);
fun assign_Define q = let
  val thm = Define q
  val _ = (assign_defs := thm :: (!assign_defs))
  in thm end;

val def = assign_Define `
  assign_Const i (l:num) (dest:num) =
        (Assign (adjust_var dest) (Const (2 * i)),l)
      : wordLang$prog # num`;

val def = assign_Define `
  assign_SetGlobalsPtr (c:data_to_word$config) (l:num) (dest:num) v1 =
      (Seq (Set Globals (Var (adjust_var v1)))
      (Seq (Set GlobReal (real_addr c (adjust_var v1)))
           (Assign (adjust_var dest) Unit)),l)
      : wordLang$prog # num`;

val def = assign_Define `
  assign_Global (c:data_to_word$config) n (l:num) (dest:num) =
      (Assign (adjust_var dest) (Load (Op Add [Lookup GlobReal;
                                               Const (& (arch_bytes c.arch_width) * & (n+1))])),l)
      : wordLang$prog # num`;

val def = assign_Define `
  assign_SetGlobal (c:data_to_word$config) n (l:num) (dest:num) v1 =
      (Seq (Store (Op Add [Lookup GlobReal; Const (& (arch_bytes c.arch_width) * & (n+1))])
                  (adjust_var v1))
           (Assign (adjust_var dest) Unit),l)
      : wordLang$prog # num`;

val def = assign_Define `
  assign_El (c:data_to_word$config) (l:num) (dest:num) v1 v2 =
                         (Assign (adjust_var dest)
                            (Load (Op Add [real_addr c (adjust_var v1);
                                           real_offset c (adjust_var v2)])),l)
      : wordLang$prog # num`;

val def = assign_Define `
  assign_ElemAt (c:data_to_word$config) n (l:num) (dest:num) v1 =
                         (Assign (adjust_var dest)
                            (Load (Op Add [real_addr c (adjust_var v1);
                                           Const (& (arch_bytes c.arch_width) * & (n + 1))])),l)
      : wordLang$prog # num`;

val def = assign_Define `
  assign_DerefByte (c:data_to_word$config) (l:num) (dest:num) v1 v2 =
         (list_Seq [
            Assign 1 (Op Add [real_addr c (adjust_var v1);
                              real_byte_offset c (adjust_var v2)]);
            Inst (Mem Load8 3 (Addr 1 (&(arch_bytes c.arch_width))));
            Assign (adjust_var dest) (ShiftN Lsl (Var 3) 1)
          ], l)
      : wordLang$prog # num`;

val def = assign_Define `
  assign_DerefBit (c:data_to_word$config) (l:num) (dest:num) v1 v2 =
    (list_Seq
        [Assign 1 (Op Add [real_addr c (adjust_var v1);
                           real_bit_offset c (adjust_var v2)]);
         Inst (Mem Load8 3 (Addr 1 (&(arch_bytes c.arch_width))));
         Assign
           (adjust_var dest)
           (ShiftN Lsl
              (Op And [Const 1;
                       Shift Lsr
                             (Var 3)
                             (Op And [Const 7;
                                      ShiftN Lsr (Var (adjust_var v2)) 1])])
              1)], l)
      : wordLang$prog # num`;

val def = assign_Define `
  assign_Update (c:data_to_word$config) (l:num) (dest:num) v1 v2 v3 =
                 (Seq (Store (Op Add [real_addr c (adjust_var v1);
                                      real_offset c (adjust_var v2)])
                             (adjust_var v3))
                      (Assign (adjust_var dest) Unit),l)
      : wordLang$prog # num`;

val def = assign_Define `
  assign_UpdateThunk ev (c:data_to_word$config) (l:num) (err:mlstring option) (dest:num) v1 v2 =
      (case ev of
       | NotEvaluated =>
           (Seq (Store (Op Add [real_addr c (adjust_var v1);
                                Const (& (arch_bytes c.arch_width))])
                       (adjust_var v2))
                (Assign (adjust_var dest) Unit),l,err)
       | Evaluated =>
           (case encode_header c (8 + 6) 1 of
            | NONE => (Halt 127w,l,add_err err header_err)
            | SOME header => (list_Seq
                [Assign 1 (real_addr c (adjust_var v1));
                 Assign 3 (Const (& header));
                 Store (Var 1) 3;
                 Store (Op Add [Var 1; Const (& (arch_bytes c.arch_width))]) (adjust_var v2);
                 Assign (adjust_var dest) Unit],l,err)))
      : wordLang$prog # num # mlstring option`;

val def = assign_Define `
  assign_UpdateByte (c:data_to_word$config) (l:num) (dest:num) v1 v2 v3 =
      (list_Seq [
          Assign 1 (Op Add [real_addr c (adjust_var v1);
                            real_byte_offset c (adjust_var v2)]);
          Assign 3 (ShiftN Lsr (Var (adjust_var v3)) 1);
          Inst (Mem Store8 3 (Addr 1 (&(arch_bytes c.arch_width))));
          Assign (adjust_var dest) Unit], l)
      : wordLang$prog # num`;

val def = assign_Define `
  assign_UpdateBit (c:data_to_word$config) (l:num) (dest:num) v1 v2 v3 =
    (list_Seq
        [Assign 1 (Op Add [real_addr c (adjust_var v1);
                           real_bit_offset c (adjust_var v2)]);
         Inst (Mem Load8 3 (Addr 1 (&(arch_bytes c.arch_width))));
         Assign 5 (Op And [Const 7; ShiftN Lsr (Var (adjust_var v2)) 1]);
         Assign 7 (Op Or [Op And [Var 3; Op Xor [Shift Lsl (Const 1) (Var 5);
                                                 Const (-1)]];
                          Shift Lsl (ShiftN Lsr (Var (adjust_var v3)) 1) (Var 5)]);
         Inst (Mem Store8 7 (Addr 1 (&(arch_bytes c.arch_width))));
         Assign (adjust_var dest) Unit], l)
      : wordLang$prog # num`;

val def = assign_Define `
  assign_ListAppend (c:data_to_word$config)
            (secn:num) (l:num) (err:mlstring option) (dest:num) (names:num_set option) v1 v2 =
         (case encode_header c 0 2 of
          | NONE => (Halt 127w,l,add_err err header_err)
          | SOME header =>
           (MustTerminate
             (Call (SOME ([adjust_var dest],adjust_sets (get_names names),Skip,secn,l))
                (SOME Append_location)
                   [adjust_var v2; adjust_var v1] NONE) :wordLang$prog,l+1,err))
      : wordLang$prog # num # mlstring option`;

val def = assign_Define `
  assign_Cons (c:data_to_word$config) (l:num) (err:mlstring option) (dest:num) tag args =
                  if LENGTH args = 0 /\ ~is_exn_tag tag then
                    if tag < (2 ** arch_width_bits c.arch_width) DIV 4 then (* intentionally 4 rather than 2 to avoid
                                                         bignums when converting tag to int *)
                      (Assign (adjust_var dest) (Const (& (2 * tag))),l,err)
                    else (Halt 127w,l,add_err err tag_err) (* tag is too big to be represented *)
                  else
                    (case encode_header c (4 * tag) (LENGTH args) of
                     | NONE => (Halt 127w,l,add_err err header_err)
                     | SOME header => (list_Seq
                        [Assign 1 (Lookup NextFree);
                         Assign 3 (Const (& header));
                         StoreEach c 1 (3::MAP adjust_var args) 0;
                         Assign (adjust_var dest)
                           (Op Or [ShiftN Lsl (Op Sub [Var 1; Lookup CurrHeap])
                                     (shift_length c − arch_shift c.arch_width);
                                   Const (get_lowerbits c (ptr_bits c tag (LENGTH args)))]);
                         Set NextFree (Op Add [Var 1;
                           Const (& (arch_bytes c.arch_width) * & (LENGTH args + 1))])],l,err))
      : wordLang$prog # num # mlstring option`;

val def = assign_Define `
  assign_MutCons (c:data_to_word$config) (l:num) (err:mlstring option) (dest:num) tag args =
    case c.gc_kind of
    | Generational _ => (Halt 127w,l,add_err err mutcons_err)
    | _ => assign_Cons (c:data_to_word$config) (l:num) err (dest:num) tag args
      : wordLang$prog # num # mlstring option`;

val def = assign_Define `
  assign_ConfigGC (c:data_to_word$config)
            (secn:num) (l:num) (dest:num) (names:num_set option) v1 v2 =
             (list_Seq [SilentFFI c 3 (adjust_sets (get_names names));
                        Assign 1 (Const 0);
                        Alloc 1 (adjust_sets (get_names names)); (* runs GC *)
                        SilentFFI c 3 (adjust_sets (get_names names));
                        Assign (adjust_var dest) (Const 0)],l)
      : wordLang$prog # num`;

Definition StoreAnyConsts_def:
  StoreAnyConsts r1 r2 r3 (ws:(bool # int) list) (relative,w:int) =
    let p = Seq (Set NextFree (Var r2))
              (Assign r1 (if relative then Op Add [Const w; Var r3]
                          else Const w)) in
      if NULL ws then p else Seq (StoreConsts r2 r3 r2 r3 ws) p
End

Definition lookup_mem_def:
  lookup_mem (m:(bool # int) num_map) a =
    case sptree$lookup a m of
    | NONE => (F,0)
    | SOME x => x
End

Definition byte_len_def:
  byte_len (bits:num) num_bytes =
    if bits = 32 then num_bytes DIV 4 + 1
                 else num_bytes DIV 8 + 1
End

Definition make_byte_header_def:
  make_byte_header conf cmp_by_contents (len:num) =
  let tag = if cmp_by_contents then 7 else 23 in
    if conf.arch_width = Arch32
    then (len + 4) * 2 ** (arch_width_bits conf.arch_width - 2 - conf.len_size) + tag
    else (len + 8) * 2 ** (arch_width_bits conf.arch_width - 3 - conf.len_size) + tag
End



Definition make_cons_ptr_def:
  make_cons_ptr conf (nf:int) tag len =
    int_or (nf * &(2 ** (shift_length conf - arch_shift conf.arch_width)))
           (get_lowerbits conf (ptr_bits conf tag len))
End

Definition make_ptr_def:
  make_ptr conf (nf:int) tag len =
    int_or (nf * &(2 ** (shift_length conf - arch_shift conf.arch_width))) 1
End

Definition write_bytes_def:
  (write_bytes c bs [] = []) /\
  (write_bytes c bs ((w:int)::ws) =
     let k = arch_bytes c.arch_width in
     let w = if c.arch_width = Arch32
             then w2i (bytes_to_word k (0w:word32) bs (i2w w) c.be)
             else w2i (bytes_to_word k (0w:word64) bs (i2w w) c.be) in
       w :: write_bytes c (DROP k bs) ws)
End

Definition small_int_def:
  small_int (bits:num) i <=>
    -&(2 ** bits DIV 4) <= i /\ i < &(2 ** bits DIV 4):int
End

Definition part_to_words_def:
  part_to_words c m (Int i) offset =
    (if small_int (arch_width_bits c.arch_width) i then SOME ((F,Smallnum i),[])
     else let (sign,ws) =
                if c.arch_width = Arch32 then
                  (let (sign,ws) = (i2mw i:bool # word32 list) in (sign,MAP w2i ws))
                else
                  (let (sign,ws) = (i2mw i:bool # word64 list) in (sign,MAP w2i ws)) in
            case encode_header c (if sign then 7 else 3) (LENGTH ws) of
            | NONE => NONE
            | SOME hd => SOME ((T,make_ptr c offset 0 (LENGTH ws)),
                               (F,&hd)::MAP (λw. (F,w)) ws)) ∧
  part_to_words c m (closLang$Con t ns) (offset:int) =
    (if NULL ns /\ ~is_exn_tag t then
       if t < 2 ** arch_width_bits c.arch_width DIV 4
       then SOME ((F,&(2 * t)),[]) else NONE
     else
       case encode_header c (4 * t) (LENGTH ns) of
       | NONE => NONE
       | SOME hd => SOME ((T,
                              offset * &(2 ** (shift_length c - arch_shift c.arch_width)) +
                               int_or (ptr_bits c t (LENGTH ns)) 1),
                          (F,&hd)::MAP (lookup_mem m) ns)) ∧
  part_to_words c m (W64 w) offset =
    (let ws = (if c.arch_width = Arch32
               then [&(w2n w DIV 2 ** 32); &(w2n w MOD 2 ** 32)]
               else [&(w2n w)]) in
       case encode_header c word64_tag (LENGTH ws) of
       | NONE => NONE
       | SOME hd => SOME ((T,make_ptr c offset 0 (LENGTH ws)),
                          (F,&hd)::MAP (λw. (F,w)) ws)) ∧
  part_to_words c m (Str s) offset =
    (let bytes = MAP (n2w o ORD) (explode s) in
     let n = LENGTH bytes in
     let hd = make_byte_header c T n in
     let k = byte_len (arch_width_bits c.arch_width) n in
     let ws = write_bytes c bytes (REPLICATE k 0) in
       if k < 2 ** (arch_width_bits c.arch_width - 4) ∧ k < 2 ** c.len_size
       then SOME ((T,make_ptr c offset 0 k),
                  (F,&hd)::MAP (λw. (F,w)) ws)
       else NONE)
End

Definition parts_to_words_def:
  parts_to_words c m i [] off = SOME (lookup_mem m (i - 1:num), []) ∧
  parts_to_words c m i (x::parts) (off:int) =
    case part_to_words c m x off of
    | NONE => NONE
    | SOME (w,xs) =>
      case parts_to_words c (insert i w m) (i+1) parts
               (off + &(arch_bytes c.arch_width * LENGTH xs)) of
      | NONE => NONE
      | SOME (r,ys) => SOME (r,xs ++ ys)
End

Definition const_parts_to_words_def:
  const_parts_to_words c parts =
    parts_to_words c LN 0 parts 0
End

val def = assign_Define `
  assign_Build (c:data_to_word$config)
            (secn:num) (l:num) (err:mlstring option) (dest:num) (names:num_set option) ps =
    case const_parts_to_words c ps of
    | NONE => (Halt 127w,l,add_err err const_err)
    | SOME (w,ws) =>
      (list_Seq
        [Assign 1 (Lookup NextFree);
         Assign 3 (ShiftN Lsl (Op Sub [Var 1; Lookup CurrHeap])
                    (shift_length c − arch_shift c.arch_width));
         StoreAnyConsts (adjust_var dest) 1 3 ws w],l,err)
      : wordLang$prog # num # mlstring option`;

val def = assign_Define `
  assign_ConsExtend (c:data_to_word$config)
            (secn:num) (l:num) (err:mlstring option) (dest:num) (names:num_set option) tag args =
        (case args of
         | (old::start::len::tot::rest) =>
          (case encode_header c (4 * tag) 0 of
             NONE => (Halt 127w,l,add_err err header_err)
           | SOME header =>
              let limit = MIN (2 ** c.len_size) ((2 ** arch_width_bits c.arch_width) DIV 16) in
              let h = ShiftN Lsl (Var (adjust_var tot))
                        ((arch_width_bits c.arch_width) - c.len_size - 1) in
                (list_Seq
                  [BignumHalt (adjust_var tot);
                   Assign 1 (Var (adjust_var tot));
                   AllocVar c limit (list_insert args (get_names names));
                   Assign 1 (Lookup NextFree);
                   Assign 5 (Op Or [h; Const (& header)]);
                   Assign 7 (ShiftN Lsr (Var (adjust_var tot)) 1);
                   Assign 9 (Const (& tag));
                   StoreEach c 1 (5::MAP adjust_var rest) 0;
                   Make_ptr_bits_code c 9 7 3;
                   Set NextFree (Op Add [Var 1; Const (& (arch_bytes c.arch_width));
                     ShiftN Lsl (Var 7) (arch_shift c.arch_width)]);
                   Assign 15 (Var (adjust_var len));
                   Assign 13 (Op Add [Var 1;
                     Const (& (arch_bytes c.arch_width) * & (LENGTH rest + 1))]);
                   Assign 11 (Op Add [real_addr c (adjust_var old);
                     Const (& (arch_bytes c.arch_width));
                     ShiftVar (arch_width_bits c.arch_width) Lsl (adjust_var start) (arch_shift c.arch_width - 1)]);
                   If Test 15 (Reg 15) (Assign (adjust_var dest) (Var 3)) (list_Seq [
                     MustTerminate
                       (Call (SOME ([adjust_var dest],adjust_sets (get_names names),
                             Skip,secn,l))
                          (SOME MemCopy_location) [15;11;13;3] NONE)])]),l+1,err)
         | _ => (Skip,l,err))
      : wordLang$prog # num # mlstring option`;

val def = assign_Define `
  assign_Ref (c:data_to_word$config) (secn:num)
             (l:num) (err:mlstring option) (dest:num) (names:num_set option) args =
          (case encode_header c 2 (LENGTH args) of
              | NONE => (Halt 127w,l,add_err err header_err)
              | SOME header => (list_Seq
                 [Set TriggerGC (Op Sub [Lookup TriggerGC;
                     Const (& (arch_bytes c.arch_width) * & (LENGTH args + 1))]);
                  Assign 1 (Op Sub [Lookup EndOfHeap;
                     Const (& (arch_bytes c.arch_width) * & (LENGTH args + 1))]);
                  Set EndOfHeap (Var 1);
                  Assign 3 (Const (& header));
                  StoreEach c 1 (3::MAP adjust_var args) 0;
                  Assign (adjust_var dest)
                    (Op Or [ShiftN Lsl (Op Sub [Var 1; Lookup CurrHeap])
                              (shift_length c − arch_shift c.arch_width);
                            Const 1])],l,err))
      : wordLang$prog # num # mlstring option`;

val def = assign_Define `
  assign_AllocThunk (ev : thunk_mode) (c:data_to_word$config) (secn:num)
             (l:num) (err:mlstring option) (dest:num) (names:num_set option) arg =
          (let tag = (case ev of
                         | Evaluated => 8 + 6
                         | NotEvaluated => 0 + 6) in
           case encode_header c tag 1 of
              | NONE => (Halt 127w,l,add_err err header_err)
              | SOME header => (list_Seq
                 [Set TriggerGC (Op Sub [Lookup TriggerGC;
                     Const (2 * & (arch_bytes c.arch_width))]);
                  Assign 1 (Op Sub [Lookup EndOfHeap;
                     Const (2 * & (arch_bytes c.arch_width))]);
                  Set EndOfHeap (Var 1);
                  Assign 3 (Const (& header));
                  StoreEach c 1 [3; adjust_var arg] 0;
                  Assign (adjust_var dest)
                    (Op Or [ShiftN Lsl (Op Sub [Var 1; Lookup CurrHeap])
                              (shift_length c − arch_shift c.arch_width);
                            Const 1])],l,err))
      : wordLang$prog # num # mlstring option`;

val def = assign_Define `
  assign_RefByte (c:data_to_word$config) (secn:num)
             (l:num) (dest:num) (names:num_set option) immutable v1 v2 =
         (Seq
           (Assign 1 (Const (if immutable then 0 else 16))) (* n.b. this would have been better done with Set Temp *)
           (MustTerminate
             (Call (SOME ([adjust_var dest],adjust_sets (get_names names),Skip,secn,l))
                (SOME RefByte_location)
                   [adjust_var v1; adjust_var v2; 1] NONE) :wordLang$prog),l+1)
      : wordLang$prog # num`;

val def = assign_Define `
  assign_ScanByte (c:data_to_word$config) (secn:num)
             (l:num) (dest:num) (names:num_set option) neq start end needle array =
    (If Lower (adjust_var start) (Reg (adjust_var end))
      (list_Seq [
        Assign 1 (ShiftN Lsr (Var (adjust_var needle)) 1);
        Assign 3 (real_addr c (adjust_var array));
        Assign 3 (Op Add [Var 3; Const (& (arch_bytes c.arch_width));
                         ShiftN Lsr (Var (adjust_var start)) 1]);
        Assign 5 (ShiftN Lsr (Op Sub [Var (adjust_var end); Var (adjust_var start)]) 1);
        Assign 7 (Var (adjust_var start));
        MustTerminate
          (Call
            (SOME ([adjust_var dest],adjust_sets (get_names names),Skip,secn,l))
            (SOME (if neq then ScanNeq_location else ScanEq_location))
            [1;3;5;7] NONE)])
      (Assign (adjust_var dest) (Var (adjust_var end))),l + 1)
      : wordLang$prog # num`;

val def = assign_Define `
  assign_XorByte (c:data_to_word$config) (secn:num)
             (l:num) (dest:num) (names:num_set option) v1 v2 =
    (list_Seq [
        Assign 1 (real_addr c (adjust_var v1));
        Assign 3 (real_addr c (adjust_var v2));
        Assign 5 (SmallLsr (Load (Var 3)) ((arch_width_bits c.arch_width) - c.len_size));
        Assign 1 (Op Add [Var 1; Const (& (arch_bytes c.arch_width))]);
        Assign 3 (Op Add [Var 3; Const (& (arch_bytes c.arch_width))]);
        MustTerminate
          (Call
            (SOME ([adjust_var dest],adjust_sets (get_names names),Skip,secn,l))
            (SOME XorLoop_location) [1;3;5] NONE)],l + 1)
      : wordLang$prog # num`;

Definition SetBool_def:
  SetBool dest cmp r ri =
  wordLang$If cmp r ri
     (Assign dest TRUE_CONST)
     (Assign dest FALSE_CONST) : wordLang$prog
End

Definition AssignCmp_def:
  AssignCmp dest (Lt:opb)  v1 v2 = SetBool dest Lower v1 (Reg v2) : wordLang$prog ∧
  AssignCmp dest (Gt:opb)  v1 v2 = SetBool dest Lower v2 (Reg v1) ∧
  AssignCmp dest (Leq:opb) v1 v2 = SetBool dest NotLower v2 (Reg v1) ∧
  AssignCmp dest (Geq:opb) v1 v2 = SetBool dest NotLower v1 (Reg v2)
End

val def = assign_Define `
  assign_StringEq (c:data_to_word$config) (secn:num)
             (l:num) (dest:num) (names:num_set option) v1 v2 =
        (If Equal (adjust_var v1) (Reg (adjust_var v2))
           (Assign (adjust_var dest) TRUE_CONST)
           (MustTerminate
              (Call (SOME ([adjust_var dest],adjust_sets (get_names names),Skip,secn,l))
                 (SOME WordsEq_location) [adjust_var v1; adjust_var v2] NONE)),l+1)
      : wordLang$prog # num`;

val def = assign_Define `
  assign_IntEq (c:data_to_word$config) (secn:num)
             (l:num) (dest:num) (names:num_set option) v1 v2 =
        (If Equal (adjust_var v1) (Reg (adjust_var v2))
           (Assign (adjust_var dest) TRUE_CONST)
           (* different small integers, or a small integer and a bignum *)
           (If Test (adjust_var v1) (Imm 1)
              (Assign (adjust_var dest) FALSE_CONST)
              (If Test (adjust_var v2) (Imm 1)
                 (Assign (adjust_var dest) FALSE_CONST)
                 (MustTerminate
                    (Call (SOME ([adjust_var dest],adjust_sets (get_names names),Skip,secn,l))
                       (SOME WordsEq_location) [adjust_var v1; adjust_var v2] NONE)))),l+1)
      : wordLang$prog # num`;

val def = assign_Define `
  assign_StringCmp (c:data_to_word$config) (secn:num)
             (l:num) (dest:num) (names:num_set option) (b:bool) (cmp:ast$opb) v1 v2 =
    (let k = ((arch_width_bits c.arch_width) − c.len_size - arch_shift c.arch_width) in
      list_Seq [
          Assign 1 (real_addr c (adjust_var v1)); (* address to header *)
          Assign 3 (real_addr c (adjust_var v2)); (* address to header *)
          Assign 5 (ShiftN Lsr (Load (Var 1)) k); (* len + bytes_in_word *)
          Assign 7 (ShiftN Lsr (Load (Var 3)) k); (* len + bytes_in_word *)
          (if b then
             If Equal 5 (Reg 7)
                (list_Seq
                 [Assign 11 (Op Add [Var 1; Const (& (arch_bytes c.arch_width))]);
                  Assign 13 (Op Add [Var 3; Const (& (arch_bytes c.arch_width))]);
                  MustTerminate
                  (Call (SOME ([5;7],adjust_sets (get_names names),Skip,secn,l))
                        (SOME StringCmpLoop_location) [11;13;7;7;7] NONE)])
                Skip
           else
             list_Seq
             [Assign 11 (Op Add [Var 1; Const (& (arch_bytes c.arch_width))]);
              Assign 13 (Op Add [Var 3; Const (& (arch_bytes c.arch_width))]);
              Assign 9 (Var 5);
              If Lower 7 (Reg 5) (Assign 9 (Var 7)) Skip;
              MustTerminate
              (Call (SOME ([5;7],adjust_sets (get_names names),Skip,secn,l))
                    (SOME StringCmpLoop_location) [11;13;9;5;7] NONE)]);
          AssignCmp (adjust_var dest) cmp 5 7],l + 1)
      : wordLang$prog # num`;

val def = assign_Define `
  assign_CopyByte (c:data_to_word$config) (secn:num)
             (l:num) (dest:num) (names:num_set option) args =
      (case args of
       | [v1;v2;v3;v4;v5] (* alloc_new is F *) =>
           (MustTerminate
             (Call (SOME ([adjust_var dest],adjust_sets (get_names names),Skip,secn,l))
                (SOME ByteCopy_location)
                   [adjust_var v1; adjust_var v2; adjust_var v3;
                    adjust_var v4; adjust_var v5] NONE) :wordLang$prog,l+1)
       | [v1;v2;v3] (* alloc_new is T *) =>
           (MustTerminate
             (Call (SOME ([adjust_var dest],adjust_sets (get_names names),Skip,secn,l))
                (SOME ByteCopyNew_location)
                   [adjust_var v1; adjust_var v2;
                    adjust_var v3] NONE) :wordLang$prog,l+1)
       | _ => (Skip,l))
      : wordLang$prog # num`;

val def = assign_Define `
  assign_CopyWord (c:data_to_word$config) (secn:num)
             (l:num) (err:mlstring option) (dest:num) (names:num_set option) args =
    case args of
    | [src;off;len;dst;dstoff] =>
        (list_Seq [
          Assign 1 (Op Add [real_addr c (adjust_var src);
                             real_offset c (adjust_var off)]);
          Assign 3 (Op Add [real_addr c (adjust_var dst);
                             real_offset c (adjust_var dstoff)]);
          Assign 5 Unit;
          MustTerminate
            (Call (SOME ([adjust_var dest],adjust_sets (get_names names),Skip,secn,l))
              (SOME WordCopy_location) [adjust_var len;1;3;5] NONE)],l+1,err)
    | [src;off;len] =>
        (case encode_header c 0 0 of
         | NONE => (Halt 127w,l,add_err err header_err)
         | SOME header =>
           let limit = MIN (2 ** c.len_size) ((2 ** arch_width_bits c.arch_width) DIV 16) in
             (If Equal (adjust_var len) (Imm 0)
               (Assign (adjust_var dest) (Const 0))
               (list_Seq [
                 BignumHalt (adjust_var len);
                 Assign 1 (Var (adjust_var len));
                 AllocVar c limit (list_insert args (get_names names));
                 Assign 1 (Lookup NextFree);
                 Assign 5 (Op Or [Const (& header);
                   ShiftN Lsl (Var (adjust_var len))
                     (arch_width_bits c.arch_width - c.len_size - 1)]);
                 Store (Var 1) 5;
                 Assign 7 (ShiftN Lsr (Var (adjust_var len)) 1);
                 Assign 9 (Const 0);
                 Make_ptr_bits_code c 9 7 3;
                 Assign 13 (Op Add [Var 1; Const (& (arch_bytes c.arch_width))]);
                 Set NextFree (Op Add [Var 13;
                   ShiftN Lsl (Var 7) (arch_shift c.arch_width)]);
                 Assign 11 (Op Add [real_addr c (adjust_var src);
                                     real_offset c (adjust_var off)]);
                 MustTerminate
                   (Call (SOME ([adjust_var dest],adjust_sets (get_names names),Skip,secn,l))
                     (SOME WordCopy_location) [adjust_var len;11;13;3] NONE)]),l+1,err))
    | _ => (Skip,l,err)
      : wordLang$prog # num # mlstring option`;

val def = assign_Define `
  assign_RefArray (c:data_to_word$config) (secn:num)
             (l:num) (dest:num) (names:num_set option) v1 v2 =
      let limit = MIN (2 ** c.len_size) ((2 ** arch_width_bits c.arch_width) DIV 16)
      in
         (list_Seq
          [
          BignumHalt (adjust_var v1);
          Move 0 [(1,adjust_var v1)];
          AllocVar c limit (list_insert [v1; v2] (get_names names));
          MustTerminate
            (Call (SOME ([adjust_var dest],adjust_sets (get_names names),Skip,secn,l))
               (SOME RefArray_location)
                  [adjust_var v1; adjust_var v2] NONE) :wordLang$prog
          ],l+1)
      : wordLang$prog # num`;

val def = assign_Define `
  assign_FromList (c:data_to_word$config) (secn:num)
             (l:num) (err:mlstring option) (dest:num) (names:num_set option) tag v1 v2 =
       if encode_header c (4 * tag) 0 = (NONE:num option) then (Halt 127w,l,add_err err header_err) else
         (MustTerminate (list_Seq [
            Assign 1 (Const (& (16 * tag)));
            (Call (SOME ([adjust_var dest],adjust_sets (get_names names),Skip,secn,l))
               (SOME FromList_location)
                  [adjust_var v1; adjust_var v2; 1] NONE) :wordLang$prog]),l+1,err)
      : wordLang$prog # num # mlstring option`;

val def = assign_Define `
  assign_BoolTest (l:num) (dest:num) (test: ast$test) v1 v2 =
                 (If Equal (adjust_var v1) (Reg (adjust_var v2))
                   (Assign (adjust_var dest) TRUE_CONST)
                   (Assign (adjust_var dest) FALSE_CONST),l)
      : wordLang$prog # num`;

val def = assign_Define `
  assign_PtrEq (l:num) (dest:num) v1 v2 =
                 (PtrEq (adjust_var dest) (adjust_var v1) (adjust_var v2)
                    2 0,l)
      : wordLang$prog # num`;

val def = assign_Define `
  assign_IsSmallnum aw allow_neg (l:num) (dest:num) v =
    ((if allow_neg then
        If Test (adjust_var v) (Imm 1)
          (Assign (adjust_var dest) TRUE_CONST)
          (Assign (adjust_var dest) FALSE_CONST)
      else
        Seq (Assign 1 (ShiftN Ror (Var (adjust_var v)) (arch_width_bits aw - 1)))
          (If Test 1 (Imm 3)
            (Assign (adjust_var dest) TRUE_CONST)
            (Assign (adjust_var dest) FALSE_CONST))),l)
      : wordLang$prog # num`;

(* Fixed shifts of a tagged smallnum 2i: shifting left by k gives 2(i * 2 ** k)
   directly; an arithmetic shift right by k + 1 followed by a shift left by 1
   gives 2(i / 2 ** k). A shift right by more than bits - 2 does not change
   the result for small i, so the amount is clamped. *)
val def = assign_Define `
  assign_SmallLsl aw k (l:num) (dest:num) v =
    (Assign (adjust_var dest)
       (if k < arch_width_bits aw then ShiftN Lsl (Var (adjust_var v)) k
        else Const 0),l)
      : wordLang$prog # num`;

val def = assign_Define `
  assign_SmallAsr aw k (l:num) (dest:num) v =
    (Assign (adjust_var dest)
       (ShiftN Lsl
          (ShiftN Asr (Var (adjust_var v))
             (MIN k (arch_width_bits aw - 2) + 1)) 1),l)
      : wordLang$prog # num`;

val def = assign_Define `
  assign_BoolNot (l:num) (dest:num) v1 =
                 (Assign (adjust_var dest)
                    (Op Xor [Var (adjust_var v1); Const 2]),l)
      : wordLang$prog # num`;

val def = assign_Define `
  assign_WordTest (l:num) (dest:num) (test: ast$test) v1 v2 =
       ((case test of
         | Equal       => If Equal (adjust_var v1) (Reg (adjust_var v2))
                             (Assign (adjust_var dest) TRUE_CONST)
                             (Assign (adjust_var dest) FALSE_CONST)
         | Compare Lt  => If Lower (adjust_var v1) (Reg (adjust_var v2))
                             (Assign (adjust_var dest) TRUE_CONST)
                             (Assign (adjust_var dest) FALSE_CONST)
         | Compare Leq => If NotLower (adjust_var v2) (Reg (adjust_var v1))
                             (Assign (adjust_var dest) TRUE_CONST)
                             (Assign (adjust_var dest) FALSE_CONST)
         | _           => Skip),l)
      : wordLang$prog # num`;

val def = assign_Define `
  assign_Word64Eq (c:data_to_word$config) (l:num) (dest:num) v1 v2 =
        (If Equal (adjust_var v1) (Reg (adjust_var v2))
           (Assign (adjust_var dest) TRUE_CONST)
           (if (arch_width_bits c.arch_width) = 64 then
              list_Seq
                [Assign 3 (Load (Op Add [real_addr c (adjust_var v1);
                                         Const (& (arch_bytes c.arch_width))]));
                 Assign 5 (Load (Op Add [real_addr c (adjust_var v2);
                                         Const (& (arch_bytes c.arch_width))]));
                 If Equal 3 (Reg 5)
                   (Assign (adjust_var dest) TRUE_CONST)
                   (Assign (adjust_var dest) FALSE_CONST)]
            else
              list_Seq
                [Assign 15 (real_addr c (adjust_var v1));
                 Assign 17 (real_addr c (adjust_var v2));
                 Assign 11 (Load (Op Add [Var 15; Const (& (arch_bytes c.arch_width))]));
                 Assign 13 (Load (Op Add [Var 15; Const (2 * & (arch_bytes c.arch_width))]));
                 Assign 21 (Load (Op Add [Var 17; Const (& (arch_bytes c.arch_width))]));
                 Assign 23 (Load (Op Add [Var 17; Const (2 * & (arch_bytes c.arch_width))]));
                 If Equal 11 (Reg 21)
                   (If Equal 13 (Reg 23)
                      (Assign (adjust_var dest) TRUE_CONST)
                      (Assign (adjust_var dest) FALSE_CONST))
                   (Assign (adjust_var dest) FALSE_CONST)]),l)
      : wordLang$prog # num`;

val def = assign_Define `
  assign_BoundsCheckByte (c:data_to_word$config) (secn:num)
             (l:num) (dest:num) (names:num_set option) leq v1 v2 =
                   (list_Seq [Assign 1
                               (let addr = real_addr c (adjust_var v1) in
                                let header = Load addr in
                                let extra = arch_shift c.arch_width in
                                let k = (arch_width_bits c.arch_width) - c.len_size - extra in
                                  Op Sub [ShiftN Lsr header k; Const (& (arch_bytes c.arch_width))]);
                              Assign 3 (ShiftVar (arch_width_bits c.arch_width) Ror (adjust_var v2) 1);
                              (if leq then If NotLower 1 (Reg 3) else
                                           If Lower 3 (Reg 1))
                                 (Assign (adjust_var dest) TRUE_CONST)
                                 (Assign (adjust_var dest) FALSE_CONST)],l)
      : wordLang$prog # num`;

val def = assign_Define `
  assign_BoundsCheckBit (c:data_to_word$config) (secn:num)
             (l:num) (dest:num) (names:num_set option) v1 v2 =
                   (list_Seq [Assign 1
                               (let addr = real_addr c (adjust_var v1) in
                                let header = Load addr in
                                let extra = arch_shift c.arch_width in
                                let k = (arch_width_bits c.arch_width) - c.len_size - extra in
                                  ShiftN Lsl (Op Sub [ShiftN Lsr header k;
                                                      Const (& (arch_bytes c.arch_width))]) 3);
                              Assign 3 (ShiftVar (arch_width_bits c.arch_width) Ror (adjust_var v2) 1);
                              If Lower 3 (Reg 1)
                                 (Assign (adjust_var dest) TRUE_CONST)
                                 (Assign (adjust_var dest) FALSE_CONST)],l)
      : wordLang$prog # num`;

val def = assign_Define `
  assign_BoundsCheckArray (c:data_to_word$config) (secn:num)
             (l:num) (dest:num) (names:num_set option) v1 v2 =
                   (list_Seq [Assign 1
                               (let addr = real_addr c (adjust_var v1) in
                                let header = Load addr in
                                let k = (arch_width_bits c.arch_width) - c.len_size in
                                  ShiftN Lsr header k);
                              Assign 3 (ShiftVar (arch_width_bits c.arch_width) Ror (adjust_var v2) 1);
                              If Lower 3 (Reg 1)
                               (Assign (adjust_var dest) TRUE_CONST)
                               (Assign (adjust_var dest) FALSE_CONST)],l)
      : wordLang$prog # num`;

val def = assign_Define `
  assign_BoundsCheckBlock (c:data_to_word$config) (secn:num)
             (l:num) (dest:num) (names:num_set option) v1 v2 =
                   (list_Seq [If Test (adjust_var v1) (Imm 1)
                               (Assign 1 (Const 0))
                               (Assign 1
                                 (let addr = real_addr c (adjust_var v1) in
                                  let header = Load addr in
                                  let k = (arch_width_bits c.arch_width) - c.len_size in
                                    ShiftN Lsr header k));
                              Assign 3 (ShiftVar (arch_width_bits c.arch_width) Ror (adjust_var v2) 1);
                              If Lower 3 (Reg 1)
                               (Assign (adjust_var dest) TRUE_CONST)
                               (Assign (adjust_var dest) FALSE_CONST)],l)
      : wordLang$prog # num`;

val def = assign_Define `
  assign_Equal (c:data_to_word$config) (secn:num)
             (l:num) (dest:num) (names:num_set option) v1 v2 =
        (list_Seq [Assign 1 (Var (adjust_var v1));
                   Assign 3 (Var (adjust_var v2));
                   Assign 5 (Op And [Var 1; Var 3]);
                   If Test 5 (Imm 1) Skip
                     (If Equal 1 (Reg 3) Skip
                       (Seq (MustTerminate
                          (Call (SOME ([1],adjust_sets (get_names names),Skip,secn,l))
                                (SOME Equal_location) [1;3] NONE))
                          (Assign 3 (Const 1))));
                   (If Equal 1 (Reg 3)
                      (Assign (adjust_var dest) TRUE_CONST)
                      (Assign (adjust_var dest) FALSE_CONST))],l+1)
      : wordLang$prog # num`;

val def = assign_Define `
  assign_PolyCompare (c:data_to_word$config) (secn:num)
             (l:num) (dest:num) (names:num_set option) v1 v2 =
        (list_Seq [
           MustTerminate
             (Call (SOME ([1],adjust_sets (get_names names),Skip,secn,l))
               (SOME Equal_location) [adjust_var v1;adjust_var v2] NONE);
           Assign (adjust_var dest) (ShiftN Lsl (Op Sub [Var 1;Const 1]) 1)],l+1)
      : wordLang$prog # num`;

val def = assign_Define `
  assign_Less (c:data_to_word$config) (secn:num)
             (l:num) (dest:num) (names:num_set option) v1 v2 =
        (list_Seq [Assign 1 (Var (adjust_var v1));
                   Assign 3 (Var (adjust_var v2));
                   Assign 5 (Op Or [Var 1; Var 3]);
                   If Test 5 (Imm 1) Skip
                     (Seq (MustTerminate
                          (Call (SOME ([1],adjust_sets (get_names names),Skip,secn,l))
                                (SOME Compare_location) [1;3] NONE))
                          (Assign 3 (Const 1)));
                   (If Less 1 (Reg 3)
                      (Assign (adjust_var dest) TRUE_CONST)
                      (Assign (adjust_var dest) FALSE_CONST))],l+1)
      : wordLang$prog # num`;

val def = assign_Define `
  assign_LessEq (c:data_to_word$config) (secn:num)
             (l:num) (dest:num) (names:num_set option) v1 v2 =
        (list_Seq [Assign 1 (Var (adjust_var v1));
                   Assign 3 (Var (adjust_var v2));
                   Assign 5 (Op Or [Var 1; Var 3]);
                   If Test 5 (Imm 1) Skip
                     (Seq (MustTerminate
                          (Call (SOME ([1],adjust_sets (get_names names),Skip,secn,l))
                                (SOME Compare_location) [1;3] NONE))
                          (Assign 3 (Const 1)));
                   (If NotLess 3 (Reg 1)
                      (Assign (adjust_var dest) TRUE_CONST)
                      (Assign (adjust_var dest) FALSE_CONST))],l+1)
      : wordLang$prog # num`;

val def = assign_Define `
  assign_LengthBlock (c:data_to_word$config) (secn:num)
             (l:num) (dest:num) (names:num_set option) v1 =
                        (If Test (adjust_var v1) (Imm 1)
                           (Assign (adjust_var dest) (Const 0))
                           (Assign (adjust_var dest)
                              (let addr = real_addr c (adjust_var v1) in
                               let header = Load addr in
                               let k = (arch_width_bits c.arch_width) - c.len_size in
                               let len = ShiftN Lsr header k in
                                 (ShiftN Lsl len 1))),l)
      : wordLang$prog # num`;

val def = assign_Define `
  assign_Length (c:data_to_word$config) (secn:num)
             (l:num) (dest:num) (names:num_set option) v1 =
                          (Assign (adjust_var dest)
                              (let addr = real_addr c (adjust_var v1) in
                               let header = Load addr in
                               let k = (arch_width_bits c.arch_width) - c.len_size in
                               let len = ShiftN Lsr header k in
                                 (ShiftN Lsl len 1)),l)
      : wordLang$prog # num`;

val def = assign_Define `
  assign_LengthByte (c:data_to_word$config) (secn:num)
             (l:num) (dest:num) (names:num_set option) v1 =
            (Assign (adjust_var dest)
               (let addr = real_addr c (adjust_var v1) in
                let header = Load addr in
                let k = (arch_width_bits c.arch_width) - arch_shift c.arch_width - c.len_size in
                let fakelen = ShiftN Lsr header k in
                let len = Op Sub [fakelen; Const (& (arch_bytes c.arch_width))] in
                  (ShiftN Lsl len 1)),l)
      : wordLang$prog # num`;

val def = assign_Define `
  assign_TagLenEq (c:data_to_word$config) (secn:num)
             (l:num) (dest:num) (names:num_set option) tag len v1 =
                        (if len = 0 /\ ~is_exn_tag tag then
                           if tag < (2 ** arch_width_bits c.arch_width) DIV 4 then
                             (If Equal (adjust_var v1) (Imm (&(2 * tag)))
                                (Assign (adjust_var dest) TRUE_CONST)
                                (Assign (adjust_var dest) FALSE_CONST),l)
                           else (Assign (adjust_var dest) FALSE_CONST,l)
                         else if tag < 2 ** c.tag_bits - 1 /\
                                 len < 2 ** c.len_bits -1 then
                           (Seq
                             (Assign 1 (Op And
                                [Var (adjust_var v1);
                                 Const (all_ones (small_shift_length c) 0)]))
                             (If Equal 1 (Imm (int_or (ptr_bits c tag len) 1))
                                (Assign (adjust_var dest) TRUE_CONST)
                                (Assign (adjust_var dest) FALSE_CONST)),l)
                         else
                           case encode_header c (4 * tag) len of
                           | NONE => (Assign (adjust_var dest) FALSE_CONST,l)
                           | SOME h =>
                             (list_Seq
                               [Assign 1 (Const 0);
                                If Test (adjust_var v1) (Imm 1) Skip
                                  (Assign 1 (Load (real_addr c (adjust_var v1))));
                                If Equal 1 (Imm (&h))
                                  (Assign (adjust_var dest) TRUE_CONST)
                                  (Assign (adjust_var dest) FALSE_CONST)],l))
      : wordLang$prog # num`;

val def = assign_Define `
  assign_LenEq (c:data_to_word$config) (secn:num)
             (l:num) (dest:num) (names:num_set option) len v1 =
                        (if len = 0 then
                           (list_Seq [
                              Assign 1 (Const 0);
                              If Test (adjust_var v1) (Imm 1) Skip
                                (Assign 1 (ShiftN Lsr (Load (real_addr c (adjust_var v1)))
                                  (arch_width_bits c.arch_width - c.len_size)));
                              If Equal 1 (Imm 0)
                                (Assign (adjust_var dest) TRUE_CONST)
                                (Assign (adjust_var dest) FALSE_CONST)],l)
                         else if len < 2 ** c.len_bits - 1 then
                           (Seq
                             (Assign 1 (Op And
                                [Var (adjust_var v1);
                                 Const (all_ones (c.len_bits + 1) 0)]))
                             (If Equal 1 (Imm (int_or (ptr_bits c 0 len) 1))
                                (Assign (adjust_var dest) TRUE_CONST)
                                (Assign (adjust_var dest) FALSE_CONST)),l)
                         else if len < (2 ** arch_width_bits c.arch_width) then
                           (list_Seq
                             [Assign 1 (Const 0);
                              If Test (adjust_var v1) (Imm 1) Skip
                               (Assign 1
                                 (let addr = real_addr c (adjust_var v1) in
                                  let header = Load addr in
                                  let k = (arch_width_bits c.arch_width) - c.len_size in
                                  let len = ShiftN Lsr header k in
                                    len));
                              If Equal 1 (Imm (&len))
                                (Assign (adjust_var dest) TRUE_CONST)
                                (Assign (adjust_var dest) FALSE_CONST)],l)
                         else
                           (Assign (adjust_var dest) FALSE_CONST,l))
      : wordLang$prog # num`;

val def = assign_Define `
  assign_TagEq (c:data_to_word$config) (secn:num)
             (l:num) (dest:num) (names:num_set option) tag v1 =
               (if tag < (2 ** arch_width_bits c.arch_width) DIV 4 then
                 (list_Seq
                   [Assign 1 (Var (adjust_var v1));
                    If Test (adjust_var v1) (Imm 1) Skip
                      (Assign 1 (let v = adjust_var v1 in
                                 let h = Load (real_addr c v) in
                                   ShiftN Lsr (Op And [h; Const (tag_mask c)]) 3));
                    If Equal 1 (Imm (&(2 * tag)))
                      (Assign (adjust_var dest) TRUE_CONST)
                      (Assign (adjust_var dest) FALSE_CONST)],l)
                else (Assign (adjust_var dest) FALSE_CONST,l))
      : wordLang$prog # num`;

val def = assign_Define `
  assign_Add (c:data_to_word$config) (secn:num)
             (l:num) (dest:num) (names:num_set option) v1 v2 =
        (list_Seq [(* perform addition *)
                   Inst (Arith (AddOverflow 1 (adjust_var v1)
                                              (adjust_var v2) 3));
                   (* or together bits of overflow flag, and the two inputs *)
                   Assign 3 (Op Or [Var 3; Var (adjust_var v1); Var (adjust_var v2)]);
                   (* if the least significant bit is set, then bignum is needed *)
                   If Test 3 (Imm 1) Skip
                    (MustTerminate
                      (Call (SOME ([1],adjust_sets (get_names names),Skip,secn,l))
                        (SOME Add_location) [adjust_var v1; adjust_var v2] NONE));
                   Move 2 [(adjust_var dest,1)]],l+1)
      : wordLang$prog # num`;

val def = assign_Define `
  assign_Sub (c:data_to_word$config) (secn:num)
             (l:num) (dest:num) (names:num_set option) v1 v2 =
        (list_Seq [(* perform subtraction *)
                   Inst (Arith (SubOverflow 1 (adjust_var v1)
                                              (adjust_var v2) 3));
                   (* or together bits of overflow flag, and the two inputs *)
                   Assign 3 (Op Or [Var 3; Var (adjust_var v1); Var (adjust_var v2)]);
                   (* if the least significant bit is set, then bignum is needed *)
                   If Test 3 (Imm 1) Skip
                    (MustTerminate
                      (Call (SOME ([1],adjust_sets (get_names names),Skip,secn,l))
                        (SOME Sub_location) [adjust_var v1; adjust_var v2] NONE));
                   Move 2 [(adjust_var dest,1)]],l+1)
      : wordLang$prog # num`;

val def = assign_Define `
  assign_Mult (c:data_to_word$config) (secn:num)
             (l:num) (dest:num) (names:num_set option) v1 v2 =
        (if c.has_imul then
           list_Seq [Assign 1 (ShiftVar (arch_width_bits c.arch_width) Asr (adjust_var v1) 1);
                     Inst (Arith (IMul 1 1 (adjust_var v2) 3));
                     Assign 3 (Op Or
                       [Var 3; Var (adjust_var v1); Var (adjust_var v2)]);
                     If Test 3 (Imm 1) Skip
                       (MustTerminate
                         (Call (SOME ([1],adjust_sets (get_names names),Skip,secn,l))
                           (SOME Mul_location) [adjust_var v1; adjust_var v2] NONE));
                     Move 2 [(adjust_var dest,1)]]
         else list_Seq [Assign 1 (Var (adjust_var v1));
                        Inst (Arith (LongMul 3 1 1 (adjust_var v2)));
                        Assign 3 (Op Or [Var 3;
                                    Op And [Const 1;
                                      Op Or [Var (adjust_var v1); Var (adjust_var v2)]]]);
                        Assign 1 (ShiftVar (arch_width_bits c.arch_width) Lsr 1 1);
                        If Equal 3 (Imm 0) Skip
                          (MustTerminate
                            (Call (SOME ([1],adjust_sets (get_names names),Skip,secn,l))
                             (SOME Mul_location) [adjust_var v1; adjust_var v2] NONE));
                        Move 2 [(adjust_var dest,1)]],l+1)
      : wordLang$prog # num`;

Definition SmallnumDivLoop_def:
  SmallnumDivLoop bits 0 = wordLang$Skip /\
  SmallnumDivLoop bits (SUC k) =
    Seq (list_Seq [
      Assign 3 (Op Add [ShiftVar bits Lsl 3 1;
                       ShiftVar bits Lsr 5 (bits - 1)]);
      Assign 5 (ShiftVar bits Lsl 5 1);
      Assign 1 (ShiftVar bits Lsl 1 1);
      If Lower 3 (Reg 7) Skip
        (list_Seq [Assign 3 (Op Sub [Var 3; Var 7]);
                   Assign 1 (Op Add [Var 1; Const 1])])])
      (SmallnumDivLoop bits k)
End

Definition SmallnumUnsignedDiv_def:
  SmallnumUnsignedDiv c =
    if c.has_div then
      list_Seq [Inst (Arith (Div 1 5 7));
                Inst (Arith (LongMul 9 3 1 7));
                Assign 3 (Op Sub [Var 5; Var 3])]
    else if c.has_longdiv then
      list_Seq [Assign 3 (Const 0); Inst (Arith (LongDiv 1 3 3 5 7))]
    else
      list_Seq [Assign 1 (Const 0); Assign 3 (Const 0);
                SmallnumDivLoop (arch_width_bits c.arch_width)
                               (arch_width_bits c.arch_width)]
End

Definition SmallnumDivMod_def:
  SmallnumDivMod c =
    list_Seq [
      If Less 2 (Imm 0)
        (Assign 5 (Op Sub [Const 0;
          ShiftVar (arch_width_bits c.arch_width) Asr 2 1]))
        (Assign 5 (ShiftVar (arch_width_bits c.arch_width) Asr 2 1));
      If Less 4 (Imm 0)
        (Assign 7 (Op Sub [Const 0;
          ShiftVar (arch_width_bits c.arch_width) Asr 4 1]))
        (Assign 7 (ShiftVar (arch_width_bits c.arch_width) Asr 4 1));
      SmallnumUnsignedDiv c;
      Assign 3 (ShiftVar (arch_width_bits c.arch_width) Lsl 3 1);
      If Less 2 (Imm 0) (Assign 3 (Op Sub [Const 0; Var 3])) Skip;
      Assign 5 (Op Xor [Var 2; Var 4]);
      If Less 5 (Imm 0) (Assign 1 (Op Sub [Const 0; Var 1])) Skip;
      If Equal 3 (Imm 0) Skip
        (list_Seq [
          Assign 5 (Op Xor [Var 3; Var 4]);
          If Less 5 (Imm 0)
            (list_Seq [Assign 1 (Op Sub [Var 1; Const 1]);
                       Assign 3 (Op Add [Var 3; Var 4])]) Skip]);
      Assign 1 (ShiftVar (arch_width_bits c.arch_width) Lsl 1 1)]
End

Definition SmallnumDivMod_code_def:
  SmallnumDivMod_code c =
    if c.has_idiv then Skip
    else Seq (SmallnumDivMod c) (Return 0 [1;3])
End

Definition SmallnumDivCall_def:
  SmallnumDivCall is_mod secn l dest names v1 v2 =
    list_Seq [
      MustTerminate
        (Call (SOME ([1;3],adjust_sets (get_names names),Skip,secn,l))
          (SOME SmallnumDivMod_location) [adjust_var v1;adjust_var v2] NONE);
      Move 2 [(adjust_var dest,if is_mod then 3 else 1)]]
End

(* Tagged inputs give an untagged quotient and a tagged remainder. Correct
   only the result needed by the consumer, leaving original operands intact. *)
Definition SmallDivMod_def:
  SmallDivMod is_mod v1 v2 =
    list_Seq [Inst (Arith (IDiv 1 3 (adjust_var v1) (adjust_var v2)));
              If Equal 3 (Imm 0) Skip
                (list_Seq [Assign 5 (Op Xor [Var 3; Var (adjust_var v2)]);
                           If Less 5 (Imm 0)
                             (if is_mod then
                                Assign 3 (Op Add [Var 3; Var (adjust_var v2)])
                              else Assign 1 (Op Sub [Var 1; Const 1]))
                             Skip])] : wordLang$prog
End

Definition SmallnumDiv_def:
  SmallnumDiv c is_mod secn l dest names v1 v2 =
    if c.has_idiv then
      Seq (SmallDivMod is_mod v1 v2)
        (Assign (adjust_var dest)
          (if is_mod then Var 3 else ShiftVar (arch_width_bits c.arch_width) Lsl 1 1))
    else SmallnumDivCall is_mod secn l dest names v1 v2
End

val def = assign_Define `
  assign_Div (c:data_to_word$config) (secn:num)
             (l:num) (dest:num) (names:num_set option) v1 v2 =
        (if c.has_idiv then
           let signed = list_Seq
                 [SmallDivMod F v1 v2;
                  Assign 5 (ShiftVar (arch_width_bits c.arch_width) Lsr 1 (arch_width_bits c.arch_width-2));
                  If Equal 5 (Imm 1)
                    (MustTerminate
                      (Call (SOME ([1],adjust_sets (get_names names),Skip,secn,l+1))
                        (SOME Div_location) [adjust_var v1; adjust_var v2] NONE))
                    (Assign 1 (ShiftVar (arch_width_bits c.arch_width) Lsl 1 1))] in
             list_Seq
               [Assign 1 (Op Or [Var (adjust_var v1); Var (adjust_var v2)]);
                If Test 1 (Imm 1)
                  (if c.has_div \/ c.has_longdiv then
                     If Less 1 (Imm 0) signed
                       (list_Seq
                         [if c.has_div then
                            Inst (Arith (Div 1 (adjust_var v1) (adjust_var v2)))
                          else list_Seq
                            [Assign 1 (Const 0);
                             Inst (Arith (LongDiv 1 3 1 (adjust_var v1)
                                                       (adjust_var v2)))];
                          Assign 1 (ShiftVar (arch_width_bits c.arch_width) Lsl 1 1)])
                   else signed)
                  (MustTerminate
                    (Call (SOME ([1],adjust_sets (get_names names),Skip,secn,l))
                      (SOME Div_location) [adjust_var v1; adjust_var v2] NONE));
                Move 2 [(adjust_var dest,1)]]
         else list_Seq [
           Assign 1 (Op Or [Var (adjust_var v1); Var (adjust_var v2)]);
           Assign 1 (Op Or [Var 1; ShiftVar (arch_width_bits c.arch_width) Lsr 1 ((arch_width_bits c.arch_width)-1)]);
           If Test 1 (Imm 1)
             (SmallnumDivCall F secn (l+1) dest names v1 v2)
             (list_Seq
                [MustTerminate
                   (Call (SOME ([1],adjust_sets (get_names names),Skip,secn,l))
                      (SOME Div_location) [adjust_var v1; adjust_var v2] NONE);
                 Move 2 [(adjust_var dest,1)]])],l + 2)
      : wordLang$prog # num`;

val def = assign_Define `
  assign_Mod (c:data_to_word$config) (secn:num)
             (l:num) (dest:num) (names:num_set option) v1 v2 =
        (if c.has_idiv then
           list_Seq
             [Assign 1 (Op Or [Var (adjust_var v1); Var (adjust_var v2)]);
              If Test 1 (Imm 1)
                (list_Seq
                  [if c.has_longdiv then
                     If Less 1 (Imm 0) (SmallDivMod T v1 v2)
                       (list_Seq
                         [Assign 1 (Const 0);
                          Inst (Arith (LongDiv 1 3 1 (adjust_var v1)
                                                    (adjust_var v2)))])
                   else SmallDivMod T v1 v2;
                   Move 2 [(adjust_var dest,3)]])
                (list_Seq
                  [MustTerminate
                     (Call (SOME ([1],adjust_sets (get_names names),Skip,secn,l))
                       (SOME Mod_location) [adjust_var v1; adjust_var v2] NONE);
                   Move 2 [(adjust_var dest,1)]])]
         else list_Seq [
           Assign 1 (Op Or [Var (adjust_var v1); Var (adjust_var v2)]);
           Assign 1 (Op Or [Var 1; ShiftVar (arch_width_bits c.arch_width) Lsr 1 ((arch_width_bits c.arch_width)-1)]);
           If Test 1 (Imm 1)
             (SmallnumDivCall T secn (l+1) dest names v1 v2)
             (list_Seq
                [MustTerminate
                   (Call (SOME ([1],adjust_sets (get_names names),Skip,secn,l))
                      (SOME Mod_location) [adjust_var v1; adjust_var v2] NONE);
                 Move 2 [(adjust_var dest,1)]])],l + 2)
      : wordLang$prog # num`;

val def = assign_Define `
  assign_WordOpW8 opw (c:data_to_word$config) (secn:num)
             (l:num) (dest:num) (names:num_set option) v1 v2 =
           (Assign (adjust_var dest)
            (case lookup_word_op opw of
             | Bitwise op => Op op [Var (adjust_var v1); Var (adjust_var v2)]
             | Carried op => let k = (arch_width_bits c.arch_width)-9 in
               ShiftN Lsr (ShiftN Lsl
                 (Op op [Var (adjust_var v1); Var (adjust_var v2)]) k) k), l)
      : wordLang$prog # num`;

val def = assign_Define `
  assign_WordOpW64 opw (c:data_to_word$config) (secn:num)
             (l:num) (err:mlstring option) (dest:num) (names:num_set option) v1 v2 =
       (if (arch_width_bits c.arch_width) = 64 then
         (case encode_header c word64_tag 1 of
          | NONE => (Halt 127w,l,add_err err header_err)
          | SOME header =>
                (Seq (Assign 3
                  (Op (case opw of
                          Andw => And
                        | Orw => Or
                        | Xor => Xor
                        | Add => Add
                        | Sub => Sub)
                         [Load
                            (Op Add
                               [real_addr c (adjust_var v1);
                                Const (& (arch_bytes c.arch_width))]);
                          Load
                            (Op Add
                               [real_addr c (adjust_var v2);
                                Const (& (arch_bytes c.arch_width))])]))
                   (WriteWord64 c header dest 3),l,err))
        else
         (case encode_header c word64_tag 2 of
          | NONE => (Halt 127w,l,add_err err header_err)
          | SOME header =>
            (list_Seq [
               Assign 15 (real_addr c (adjust_var v1));
               Assign 17 (real_addr c (adjust_var v2));
               Assign 11 (Load (Op Add [Var 15; Const (& (arch_bytes c.arch_width))]));
               Assign 13 (Load (Op Add [Var 15; Const (2 * & (arch_bytes c.arch_width))]));
               Assign 21 (Load (Op Add [Var 17; Const (& (arch_bytes c.arch_width))]));
               Assign 23 (Load (Op Add [Var 17; Const (2 * & (arch_bytes c.arch_width))]));
               WordOp64_on_32 opw;
               WriteWord64_on_32 c header dest 33 31],l,err)))
      : wordLang$prog # num # mlstring option`;

val def = assign_Define `
  assign_WordShiftW8 sh n (c:data_to_word$config) (secn:num)
             (l:num) (dest:num) (names:num_set option) v1 =
        (Assign (adjust_var dest)
           (case sh of
            | Lsl =>
              ShiftN Lsr
                (ShiftN Lsl (Var (adjust_var v1)) ((arch_width_bits c.arch_width)-9+(MIN n 8)))
                ((arch_width_bits c.arch_width) - 9)
            | Lsr =>
              ShiftN Lsl
                (ShiftN Lsr (Var (adjust_var v1)) ((MIN n 8)+1)) 1
            | Asr =>
              ShiftN Lsl
                (ShiftN Lsr
                   (ShiftN Asr
                      (ShiftN Lsl (Var (adjust_var v1)) ((arch_width_bits c.arch_width) - 9))
                      (MIN n 8))
                   ((arch_width_bits c.arch_width) - 8)) 1
            | Ror =>
              (let n = n MOD 8 in
                 Op Or
                  [ShiftN Lsl (ShiftVar (arch_width_bits c.arch_width) Lsr (adjust_var v1) (n + 1)) 1;
                   ShiftN Lsr (ShiftVar (arch_width_bits c.arch_width) Lsl (adjust_var v1)
                     (((arch_width_bits c.arch_width) - 1) - n)) ((arch_width_bits c.arch_width) - 9)])),l)
      : wordLang$prog # num`;

val def = assign_Define `
  assign_WordShiftW64 sh n (c:data_to_word$config) (secn:num)
             (l:num) (err:mlstring option) (dest:num) (names:num_set option) v1 =
         let len = if (arch_width_bits c.arch_width) < 64 then 2 else 1 in
         (case encode_header c word64_tag len of
          | NONE => (Halt 127w,l,add_err err header_err)
          | SOME header =>
            (if len = 1 then
               list_Seq
                 [LoadWord64 c 3 (adjust_var v1);
                  Assign 3 (ShiftVar (arch_width_bits c.arch_width) sh 3 n);
                  WriteWord64 c header dest 3]
             else
               list_Seq [
                 Assign 15 (real_addr c (adjust_var v1));
                 Assign 11 (Load (Op Add [Var 15; Const (& (arch_bytes c.arch_width))]));
                 Assign 13 (Load (Op Add [Var 15; Const (2 * & (arch_bytes c.arch_width))]));
                 WordShift64_on_32 sh n;
                 WriteWord64_on_32 c header dest 33 31],l,err))
      : wordLang$prog # num # mlstring option`;

val def = assign_Define `
  assign_WordShiftVarW8 sh (c:data_to_word$config) (secn:num)
             (l:num) (dest:num) (names:num_set option) v1 v2 =
        (list_Seq
           [Assign 1 (ShiftN Lsr (Var (adjust_var v2)) 1);
            if sh = Ror then Assign 1 (Op And [Var 1; Const 7])
            else If Lower 1 (Imm 8) Skip (Assign 1 (Const 8));
            Assign (adjust_var dest) (ShiftW8 (arch_width_bits c.arch_width) sh (Var (adjust_var v1)) (Var 1))],l)
      : wordLang$prog # num`;

val def = assign_Define `
  assign_WordShiftVarW64 sh (c:data_to_word$config) (secn:num)
             (l:num) (err:mlstring option) (dest:num) (names:num_set option) v1 v2 =
         ((case encode_header c word64_tag (if (arch_width_bits c.arch_width) < 64 then 2 else 1) of
          | NONE => Halt 127w
          | SOME header =>
            if (arch_width_bits c.arch_width) < 64 then
              list_Seq [
                Assign 15 (real_addr c (adjust_var v1));
                Assign 11 (Load (Op Add [Var 15; Const (& (arch_bytes c.arch_width))]));
                Assign 13 (Load (Op Add [Var 15; Const (2 * & (arch_bytes c.arch_width))]));
                Assign 17 (real_addr c (adjust_var v2));
                Assign 21 (Load (Op Add [Var 17; Const (& (arch_bytes c.arch_width))]));
                Assign 23 (Load (Op Add [Var 17; Const (2 * & (arch_bytes c.arch_width))]));
                WordShiftVar64_on_32 sh;
                WriteWord64_on_32 c header dest 33 31]
            else
              list_Seq
                [LoadWord64 c 3 (adjust_var v1);
                 LoadWord64 c 5 (adjust_var v2);
                 WordShiftVar64 sh;
                 WriteWord64 c header dest 3]),l,
          if encode_header c word64_tag
               (if (arch_width_bits c.arch_width) < 64 then 2 else 1) = NONE
          then add_err err header_err else err)
      : wordLang$prog # num # mlstring option`;

val def = assign_Define `
  assign_WordFromWord b (c:data_to_word$config) (secn:num)
             (l:num) (err:mlstring option) (dest:num) (names:num_set option) v1 =
          if b then
            (list_Seq [Assign 1 (real_addr c (adjust_var v1));
                       Assign 1 (Load (Op Add [Var 1;
                         Const (&(if c.arch_width = Arch32 then 2 * arch_bytes c.arch_width else arch_bytes c.arch_width))]));
                       Assign 1 (Op And [Var 1; Const 255]);
                       Assign (adjust_var dest) (ShiftVar (arch_width_bits c.arch_width) Lsl 1 1)],l,err)
          else
          (let
             len = if (arch_width_bits c.arch_width) < 64 then 2 else 1
           in
             case encode_header c word64_tag len of
               NONE => (Halt 127w,l,add_err err header_err)
             | SOME header =>
                (if len = 1 then
                   (list_Seq [Assign 3 (ShiftN Lsr (Var (adjust_var v1)) 1);
                              WriteWord64 c header dest 3],l,err)
                 else
                   (list_Seq [Assign 5 (ShiftN Lsr (Var (adjust_var v1)) 1);
                              Assign 3 (Const 0);
                              WriteWord64_on_32 c header dest 5 3],l,err)))
      : wordLang$prog # num # mlstring option`;

val def = assign_Define `
  assign_WordFromInt (c:data_to_word$config) (secn:num)
             (l:num) (err:mlstring option) (dest:num) (names:num_set option) v1 =
        let len = if (arch_width_bits c.arch_width) < 64 then 2 else 1 in
        (case encode_header c word64_tag len of
         | NONE => (Halt 127w,l,add_err err header_err)
         | SOME header =>
           (if len = 1 then
             Seq
               (* put the word value into 3 *)
               (If Test (adjust_var v1) (Imm 1)
                   (* smallnum case *)
                    (Assign 3 (ShiftN Asr (Var (adjust_var v1)) 1))
                   (* bignum case *)
                   (Seq
                     (LoadBignum c 1 3 (adjust_var v1))
                     (If Test 1 (Imm 16) Skip
                        (Assign 3 (Op Sub [Const 0; Var 3])))))
               (WriteWord64 c header dest 3)
            else If Test (adjust_var v1) (Imm 1)
              (list_Seq [
                Assign 3 (ShiftN Asr (Var (adjust_var v1)) 1);
                Assign 5 (ShiftN Asr (Var (adjust_var v1)) 31);
                WriteWord64_on_32 c header dest 3 5
              ])
              (list_Seq [
                Assign 1 (real_addr c (adjust_var v1));
                Assign 3 (Load (Var 1));
                Assign 5 (Load (Op Add [Var 1; Const (& (arch_bytes c.arch_width))]));
                Assign 7 (ShiftVar (arch_width_bits c.arch_width) Lsr 3 ((arch_width_bits c.arch_width) − c.len_size));
                If Equal 7 (Imm 1)
                  (* bignum of length 1 *)
                  (If Test 3 (Imm 16)
                    (* positive case *)
                    (Seq (Assign 9 (Const 0))
                         (WriteWord64_on_32 c header dest 5 9))
                    (* negative case *)
                    (Seq (Assign 9 (Const (-1)))
                    (Seq (Assign 5 (Op Sub [Const 0; Var 5]))
                         (WriteWord64_on_32 c header dest 5 9))))
                  (* longer bignum *)
                  (If Test 3 (Imm 16)
                    (* positive case *)
                    (Seq (Assign 9 (Load
                           (Op Add [Var 1; Const (2 * & (arch_bytes c.arch_width))])))
                         (WriteWord64_on_32 c header dest 5 9))
                    (* negative case -- messy *)
                    (list_Seq
                      [Assign 11 (Const 0);
                       Assign 13 (Const 1);
                       Assign 9 (Load
                         (Op Add [Var 1; Const (2 * & (arch_bytes c.arch_width))]));
                       Assign 5 (Op Xor [Const (-1); Var 5]);
                       Assign 9 (Op Xor [Const (-1); Var 9]);
                       Inst (Arith (AddCarry 15 11 5 13));
                       Inst (Arith (AddCarry 19 11 9 13));
                       WriteWord64_on_32 c header dest 15 19]))])), l,err)
      : wordLang$prog # num # mlstring option`;

val def = assign_Define `
  assign_WordToInt (c:data_to_word$config) (secn:num)
             (l:num) (err:mlstring option) (dest:num) (names:num_set option) v =
        let len = if (arch_width_bits c.arch_width) < 64 then 2 else 1 in
        (case encode_header c 3 len of
           | NONE => (Halt 127w,l,add_err err header_err)
           | SOME header =>
             if len = 1 then
               (list_Seq [LoadWord64 c 3 (adjust_var v);
                          Assign 1 (ShiftN Lsr (Var 3) 62);
                          If Equal 1 (Imm 0)
                            (Assign (adjust_var dest) (ShiftN Lsl (Var 3) 1))
                            (WriteWord64 c header dest 3)], l,err)
             else
              (case encode_header c 3 1 of
               | NONE => (Halt 127w,l,add_err err header_err)
               | SOME header1 =>
                 (list_Seq [
                  Assign 15 (real_addr c (adjust_var v));
                  Assign 13 (Load (Op Add [Var 15; Const (& (arch_bytes c.arch_width))]));
                  Assign 11 (Load (Op Add [Var 15; Const (2 * & (arch_bytes c.arch_width))]));
                  If NotEqual 13 (Imm 0)
                    (WriteWord64_on_32 c header dest 13 11)
                    (list_Seq [
                      Assign 1 (ShiftN Lsr (Var 11) 30);
                      If Equal 1 (Imm 0)
                        (Assign (adjust_var dest) (ShiftN Lsl (Var 11) 1))
                        (WriteWord32_on_32 c header1 dest 11)])],l,err)))
      : wordLang$prog # num # mlstring option`;

val def = assign_Define `
  assign_FFI ffi_index (c:data_to_word$config) (secn:num)
             (l:num) (dest:num) (names:num_set option) v1 v2 =
      if ¬c.call_empty_ffi ∧ ffi_index = «» then (Assign (adjust_var dest) Unit,l) else
        let addr1 = real_addr c (adjust_var v1) in
        let header1 = Load addr1 in
        let k = (arch_width_bits c.arch_width) - arch_shift c.arch_width - c.len_size in
        let fakelen1 = ShiftN Lsr header1 k in
        let addr2 = real_addr c (adjust_var v2) in
        let header2 = Load addr2 in
        let fakelen2 = ShiftN Lsr header2 k in
        (list_Seq [
          Assign 1 (Op Add [addr1; Const (& (arch_bytes c.arch_width))]);
          Assign 3 (Op Sub [fakelen1; Const (& (arch_bytes c.arch_width))]);
          Assign 5 (if ffi_index = «» then Const 0 else (Op Add [addr2; Const (& (arch_bytes c.arch_width))]));
          Assign 7 (if ffi_index = «» then Const 0 else (Op Sub [fakelen2; Const (& (arch_bytes c.arch_width))]));
          FFI ffi_index 1 3 5 7 (adjust_sets (case names of SOME names => names | NONE => LN));
          Assign (adjust_var dest) Unit]
        , l)
      : wordLang$prog # num`;

val def = assign_Define `
  assign_EqualConst p (c:data_to_word$config) (secn:num)
             (l:num) (dest:num) (names:num_set option) v =
    case part_to_words c LN p 0 of
    | SOME ((F,w),_) =>
        (If Equal (adjust_var v) (Imm (w))
                    (Assign (adjust_var dest) TRUE_CONST)
                    (Assign (adjust_var dest) FALSE_CONST),l)
    | SOME (_,words) =>
        ((case p of
          | Int _ => If Test (adjust_var v) (Imm 1)
                       (Assign (adjust_var dest) FALSE_CONST)
                       (data_to_word$list_Seq
                          [Assign 1 FALSE_CONST;
                           Assign 3 (real_addr c (adjust_var v));
                           MemEqList c 0 (MAP SND words);
                           Assign (adjust_var dest) (Var 1)])
          | W64 _ => (data_to_word$list_Seq
                          [Assign 1 FALSE_CONST;
                           Assign 3 (Op Add [real_addr c (adjust_var v);
                                             Const (& (arch_bytes c.arch_width))]);
                           MemEqList c 0 (MAP SND (TL words));
                           Assign (adjust_var dest) (Var 1)])
          | Str _ => (data_to_word$list_Seq
                          [Assign 1 FALSE_CONST;
                           Assign 3 (real_addr c (adjust_var v));
                           MemEqList c 0 (MAP SND words);
                           Assign (adjust_var dest) (Var 1)])
          | _ => Skip),l)
    | _ => (Assign (adjust_var dest) FALSE_CONST,l)
      : wordLang$prog # num`;

val def = assign_Define `
  assign_Install (c:data_to_word$config) (secn:num)
             (l:num) (dest:num) (names:num_set option) v1 v2 v3 =
        (list_Seq [BignumHalt (adjust_var v3); (* length must be smallint *)
                   Assign 1 (Lookup BitmapBuffer);
                   Assign 3 (Op Sub [Lookup BitmapBufferEnd; Var 1]);
                   Assign 5 (ShiftVar (arch_width_bits c.arch_width) Lsr (adjust_var v3) 1);
                   Assign 3 (ShiftVar (arch_width_bits c.arch_width) Lsr 3 (arch_shift c.arch_width));
                   If Lower 3 (Reg 5) (* too little data space *) (Halt 5w) Skip;
                   Assign 1 (Lookup CodeBuffer);
                   Assign 3 (Op Sub [Lookup CodeBufferEnd; Var 1]);
                   Assign 5 (real_addr c (adjust_var v1));
                   Assign 5 (ShiftN Lsr (Load (Var 5))
                               ((arch_width_bits c.arch_width) - arch_shift c.arch_width - c.len_size));
                   Assign 5 (Op Sub [Var 5; Const (& (arch_bytes c.arch_width))]);
                   If Lower 3 (Reg 5) (* too little code space *) (Halt 4w) Skip;
                   Assign 1 (Lookup BitmapBuffer);
                   MustTerminate
                    (Call (SOME ([adjust_var dest],
                       adjust_sets (get_names names),Skip,secn,l))
                    (SOME InstallData_location)
                      [1; adjust_var v2; adjust_var v1] NONE)],l+1)
      : wordLang$prog # num`;

val def = assign_Define `
  assign_FP_cmp fpc (c:data_to_word$config) (secn:num)
             (l:num) (err:mlstring option) (dest:num) (names:num_set option) v1 v2 =
       (if ~c.has_fp_ops then (Halt 127w,l,add_err err fp_err) else
        if (arch_width_bits c.arch_width) = 64 then
           ((list_Seq [
               Assign 3 (Load (Op Add
                           [real_addr c (adjust_var v1); Const (& (arch_bytes c.arch_width))]));
               Assign 5 (Load (Op Add
                           [real_addr c (adjust_var v2); Const (& (arch_bytes c.arch_width))]));
               Inst (FP (FPMovFromReg 0 3 3));
               Inst (FP (FPMovFromReg 1 5 5));
               Inst (FP (fp_cmp_inst fpc));
               Assign (adjust_var dest) (ShiftVar (arch_width_bits c.arch_width) Lsl 3 1)],l,err))
        else
           ((list_Seq [
               Assign 15 (real_addr c (adjust_var v1));
               Assign 17 (real_addr c (adjust_var v2));
               Assign 11 (Load (Op Add [Var 15; Const (& (arch_bytes c.arch_width))]));
               Assign 13 (Load (Op Add [Var 15; Const (2 * & (arch_bytes c.arch_width))]));
               Assign 21 (Load (Op Add [Var 17; Const (& (arch_bytes c.arch_width))]));
               Assign 23 (Load (Op Add [Var 17; Const (2 * & (arch_bytes c.arch_width))]));
               Inst (FP (FPMovFromReg 0 13 11));
               Inst (FP (FPMovFromReg 1 23 21));
               Inst (FP (fp_cmp_inst fpc));
               Assign (adjust_var dest) (ShiftVar (arch_width_bits c.arch_width) Lsl 3 1)],l,err)))
      : wordLang$prog # num # mlstring option`;

val def = assign_Define `
  assign_FP_top fpt (c:data_to_word$config) (secn:num)
              (l:num) (err:mlstring option) (dest:num) (names:num_set option) v1 v2 v3 =
       (if ~c.has_fp_ops \/ ~c.has_fp_tern then (Halt 127w,l,add_err err fp_err) else
        if (arch_width_bits c.arch_width) = 64 then
         (case encode_header c word64_tag 1 of
          | NONE => (Halt 127w,l,add_err err header_err)
          | SOME header =>
            (list_Seq [
               Assign 3 (Load (Op Add
                           [real_addr c (adjust_var v1); Const (& (arch_bytes c.arch_width))]));
               Assign 5 (Load (Op Add
                           [real_addr c (adjust_var v2); Const (& (arch_bytes c.arch_width))]));
               Assign 7 (Load (Op Add
                           [real_addr c (adjust_var v3); Const (& (arch_bytes c.arch_width))]));
               Inst (FP (FPMovFromReg 0 3 3));
               Inst (FP (FPMovFromReg 1 5 5));
               Inst (FP (FPMovFromReg 2 7 7));
               Inst (FP (fp_top_inst fpt));
               Inst (FP (FPMovToReg 3 5 0));
               WriteWord64 c header dest 3],l,err))
        else
         (case encode_header c word64_tag 2 of
          | NONE => (Halt 127w,l,add_err err header_err)
          | SOME header =>
            (list_Seq [
               Assign 15 (real_addr c (adjust_var v1));
               Assign 17 (real_addr c (adjust_var v2));
               Assign 19 (real_addr c (adjust_var v3));
               Assign 11 (Load (Op Add [Var 15; Const (& (arch_bytes c.arch_width))]));
               Assign 13 (Load (Op Add [Var 15; Const (2 * & (arch_bytes c.arch_width))]));
               Assign 21 (Load (Op Add [Var 17; Const (& (arch_bytes c.arch_width))]));
               Assign 23 (Load (Op Add [Var 17; Const (2 * & (arch_bytes c.arch_width))]));
               Assign 31 (Load (Op Add [Var 19; Const (& (arch_bytes c.arch_width))]));
               Assign 33 (Load (Op Add [Var 19; Const (2 * & (arch_bytes c.arch_width))]));
               Inst (FP (FPMovFromReg 0 13 11));
               Inst (FP (FPMovFromReg 1 23 21));
               Inst (FP (FPMovFromReg 2 33 31));
               Inst (FP (fp_top_inst fpt));
               Inst (FP (FPMovToReg 5 3 0));
               WriteWord64_on_32 c header dest 5 3],l,err)))
      : wordLang$prog # num # mlstring option`;

val def = assign_Define `
  assign_FP_bop fpb (c:data_to_word$config) (secn:num)
             (l:num) (err:mlstring option) (dest:num) (names:num_set option) v1 v2 =
       (if ~c.has_fp_ops then (Halt 127w,l,add_err err fp_err) else
        if (arch_width_bits c.arch_width) = 64 then
         (case encode_header c word64_tag 1 of
          | NONE => (Halt 127w,l,add_err err header_err)
          | SOME header =>
            (list_Seq [
               Assign 3 (Load (Op Add
                           [real_addr c (adjust_var v1); Const (& (arch_bytes c.arch_width))]));
               Assign 5 (Load (Op Add
                           [real_addr c (adjust_var v2); Const (& (arch_bytes c.arch_width))]));
               Inst (FP (FPMovFromReg 0 3 3));
               Inst (FP (FPMovFromReg 1 5 5));
               Inst (FP (fp_bop_inst fpb));
               Inst (FP (FPMovToReg 3 5 0));
               WriteWord64 c header dest 3],l,err))
        else
         (case encode_header c word64_tag 2 of
          | NONE => (Halt 127w,l,add_err err header_err)
          | SOME header =>
            (list_Seq [
               Assign 15 (real_addr c (adjust_var v1));
               Assign 17 (real_addr c (adjust_var v2));
               Assign 11 (Load (Op Add [Var 15; Const (& (arch_bytes c.arch_width))]));
               Assign 13 (Load (Op Add [Var 15; Const (2 * & (arch_bytes c.arch_width))]));
               Assign 21 (Load (Op Add [Var 17; Const (& (arch_bytes c.arch_width))]));
               Assign 23 (Load (Op Add [Var 17; Const (2 * & (arch_bytes c.arch_width))]));
               Inst (FP (FPMovFromReg 0 13 11));
               Inst (FP (FPMovFromReg 1 23 21));
               Inst (FP (fp_bop_inst fpb));
               Inst (FP (FPMovToReg 5 3 0));
               WriteWord64_on_32 c header dest 5 3],l,err)))
      : wordLang$prog # num # mlstring option`;

val def = assign_Define `
  assign_FP_uop fpu (c:data_to_word$config) (secn:num)
             (l:num) (err:mlstring option) (dest:num) (names:num_set option) v1 =
       (if ~c.has_fp_ops then (Halt 127w,l,add_err err fp_err) else
        if (arch_width_bits c.arch_width) = 64 then
         (case encode_header c word64_tag 1 of
          | NONE => (Halt 127w,l,add_err err header_err)
          | SOME header =>
            (list_Seq [
               Assign 3 (Load (Op Add
                           [real_addr c (adjust_var v1); Const (& (arch_bytes c.arch_width))]));
               Inst (FP (FPMovFromReg 0 3 3));
               Inst (FP (fp_uop_inst fpu));
               Inst (FP (FPMovToReg 3 5 1));
               WriteWord64 c header dest 3],l,err))
        else
         (case encode_header c word64_tag 2 of
          | NONE => (Halt 127w,l,add_err err header_err)
          | SOME header =>
            (list_Seq [
               Assign 15 (real_addr c (adjust_var v1));
               Assign 11 (Load (Op Add [Var 15; Const (& (arch_bytes c.arch_width))]));
               Assign 13 (Load (Op Add [Var 15; Const (2 * & (arch_bytes c.arch_width))]));
               Inst (FP (FPMovFromReg 0 13 11));
               Inst (FP (fp_uop_inst fpu));
               Inst (FP (FPMovToReg 5 3 1));
               WriteWord64_on_32 c header dest 5 3],l,err)))
      : wordLang$prog # num # mlstring option`;

val def = assign_Define `
  assign_FinaliseCons (l:num) (dest:num) v1 =
                 (Assign (adjust_var dest) (Var (adjust_var v1)),l)
      : wordLang$prog # num`;

Definition SmallnumCompare_def:
  SmallnumCompare cmp dest v1 v2 =
    If cmp (adjust_var v1) (Reg (adjust_var v2))
      (Assign (adjust_var dest) TRUE_CONST)
      (Assign (adjust_var dest) FALSE_CONST) : wordLang$prog
End

Definition SmallnumMul_def:
  SmallnumMul c dest v1 v2 =
    list_Seq [
      Assign 1 (ShiftVar (arch_width_bits c.arch_width) Asr (adjust_var v1) 1);
      if c.has_imul then Inst (Arith (IMul 1 1 (adjust_var v2) 3))
      else Inst (Arith (LongMul 3 1 1 (adjust_var v2)));
      Assign (adjust_var dest) (Var 1)]
End

(* Tagged inputs 2i and 2j give the tagged result 2 * int_shift i j. A shift
   amount n >= 0 that is at least the word width yields 0 directly; a right
   shift by m is clamped to bits - 2, which does not change the result for
   small i. *)
Definition SmallnumShift_def:
  SmallnumShift c dest v1 v2 =
    If Less (adjust_var v2) (Imm 0)
      (list_Seq [Assign 1 (Op Sub [Const 0; Var (adjust_var v2)]);
                 Assign 1 (ShiftN Lsr (Var 1) 1);
                 If Lower 1 (Imm (& (arch_width_bits c.arch_width - 2))) Skip
                   (Assign 1 (Const (& (arch_width_bits c.arch_width - 2))));
                 Assign 1 (Op Add [Var 1; Const 1]);
                 Assign (adjust_var dest)
                   (ShiftN Lsl (Shift Asr (Var (adjust_var v1)) (Var 1)) 1)])
      (list_Seq [Assign 1 (ShiftN Lsr (Var (adjust_var v2)) 1);
                 If Lower 1 (Imm (& (arch_width_bits c.arch_width)))
                   (Assign (adjust_var dest)
                      (Shift Lsl (Var (adjust_var v1)) (Var 1)))
                   (Assign (adjust_var dest) (Const 0))]) : wordLang$prog
End

val def = assign_Define `
  assign_Smallnum c secn op (l:num) dest names v1 v2 =
    ((case op of
       | backend_common$SmallAdd =>
           Assign (adjust_var dest) (Op Add [Var (adjust_var v1); Var (adjust_var v2)])
       | SmallSub =>
           Assign (adjust_var dest) (Op Sub [Var (adjust_var v1); Var (adjust_var v2)])
       | SmallMult => SmallnumMul c dest v1 v2
       | SmallDiv => SmallnumDiv c F secn l dest names v1 v2
       | SmallMod => SmallnumDiv c T secn l dest names v1 v2
       | backend_common$SmallLess => SmallnumCompare Less dest v1 v2
       | SmallLessEq => SmallnumCompare NotLess dest v2 v1
       | SmallGreater => SmallnumCompare Less dest v2 v1
       | SmallGreaterEq => SmallnumCompare NotLess dest v1 v2
       | SmallEqual => SmallnumCompare Equal dest v1 v2
       | SmallAnd =>
           Assign (adjust_var dest) (Op And [Var (adjust_var v1); Var (adjust_var v2)])
       | SmallOr =>
           Assign (adjust_var dest) (Op Or [Var (adjust_var v1); Var (adjust_var v2)])
       | SmallXor =>
           Assign (adjust_var dest) (Op Xor [Var (adjust_var v1); Var (adjust_var v2)])
       | SmallShift => SmallnumShift c dest v1 v2),
      l + if ~c.has_idiv /\ (op = SmallDiv \/ op = SmallMod) then 1 else 0) : wordLang$prog # num`;

Theorem all_assign_defs =
  LIST_CONJ (!assign_defs)

Definition assign_def:
  assign (c:data_to_word$config) (secn:num) (l:num) (err:mlstring option)
    (dest:num) (op:closLang$op)
    (args:num list) (names:num_set option) =
    case op of
    | IntOp (Const i) => with_err err (assign_Const i l dest)
    | IntOp (IsSmallnum allow_neg) =>
        with_err err
          (arg1 args (assign_IsSmallnum c.arch_width allow_neg l dest) (Skip,l))
    | IntOp (closLang$Smallnum smallop) =>
        with_err err
          (case args of
           | [v1; v2] => assign_Smallnum c secn smallop l dest names v1 v2
           | [v1; v2; witness] => assign_Smallnum c secn smallop l dest names v1 v2
           | _ => (Skip,l))
    | GlobOp GlobalsPtr => with_err err (Assign (adjust_var dest) (Lookup Globals),l)
    | GlobOp SetGlobalsPtr => with_err err (arg1 args (assign_SetGlobalsPtr c l dest) (Skip,l))
    | GlobOp (SetGlobal n) => with_err err (arg1 args (assign_SetGlobal c n l dest) (Skip,l))
    | GlobOp (Global n) => with_err err (assign_Global c n l dest)
    | MemOp El => with_err err (arg2 args (assign_El c l dest) (Skip,l))
    | BlockOp (ElemAt n) => with_err err (arg1 args (assign_ElemAt c n l dest) (Skip,l))
    | MemOp (ScanByte neq) => with_err err (arg4 args (assign_ScanByte c secn l dest names neq) (Skip,l))
    | MemOp DerefByte => with_err err (arg2 args (assign_DerefByte c l dest) (Skip,l))
    | MemOp DerefBit => with_err err (arg2 args (assign_DerefBit c l dest) (Skip,l))
    | MemOp Update => with_err err (arg3 args (assign_Update c l dest) (Skip,l))
    | MemOp UpdateCons => with_err err (arg3 args (assign_Update c l dest) (Skip,l))
    | MemOp UpdateByte => with_err err (arg3 args (assign_UpdateByte c l dest) (Skip,l))
    | MemOp UpdateBit => with_err err (arg3 args (assign_UpdateBit c l dest) (Skip,l))
    | MemOp FinaliseCons => with_err err (arg1 args (assign_FinaliseCons l dest) (Skip,l))
    | BlockOp ListAppend => arg2 args (assign_ListAppend c secn l err dest names) (Skip,l,err)
    | BlockOp (Cons tag) => assign_Cons c l err dest tag args
    | MemOp (MutCons tag _) => assign_MutCons c l err dest tag args
    | MemOp ConfigGC => with_err err (arg2 args (assign_ConfigGC c secn l dest names) (Skip,l))
    | BlockOp (Build parts) => assign_Build c secn l err dest names parts
    | BlockOp (ConsExtend tag) => assign_ConsExtend c secn l err dest names tag args
    | MemOp Ref => assign_Ref c secn l err dest names args
    | ThunkOp (AllocThunk ev) => arg1 args (assign_AllocThunk ev c secn l err dest names) (Skip,l,err)
    | ThunkOp (UpdateThunk ev) => arg2 args (assign_UpdateThunk ev c l err dest) (Skip,l,err)
    | MemOp (RefByte imm) => with_err err (arg2 args (assign_RefByte c secn l dest names imm) (Skip,l))
    | MemOp XorByte => with_err err (arg2 args (assign_XorByte c secn l dest names) (Skip,l))
    | MemOp (StringCmp Equal) => with_err err (arg2 args (assign_StringEq c secn l dest names) (Skip,l))
    | MemOp (StringCmp (Compare cmp)) =>
        with_err err
          (arg2 args (assign_StringCmp c secn l dest names F cmp) (Skip,l))
    | MemOp (StringCmp (AltCompare cmp)) =>
        with_err err
          (arg2 args (assign_StringCmp c secn l dest names T cmp) (Skip,l))
    | Label n => with_err err (LocValue (adjust_var dest) n,l)
    | MemOp (CopyWord alloc_new) => assign_CopyWord c secn l err dest names args
    | MemOp (CopyByte alloc_new) => with_err err (assign_CopyByte c secn l dest names args)
    | MemOp RefArray => with_err err (arg2 args (assign_RefArray c secn l dest names) (Skip,l))
    | BlockOp (BoolTest test) => with_err err (arg2 args (assign_BoolTest l dest test) (Skip,l))
    | BlockOp PtrEqual => with_err err (arg2 args (assign_PtrEq l dest) (Skip,l))
    | BlockOp BoolNot => with_err err (arg1 args (assign_BoolNot l dest) (Skip,l))
    | WordOp (WordTest W8 test) => with_err err (arg2 args (assign_WordTest l dest test) (Skip,l))
    | WordOp (WordTest W64 test) => with_err err (arg2 args (assign_Word64Eq c l dest) (Skip,l))
    | BlockOp (FromList tag) => arg2 args (assign_FromList c secn l err dest names tag) (Skip,l,err)
    | MemOp (BoundsCheckByte leq) =>
        with_err err
          (arg2 args (assign_BoundsCheckByte c secn l dest names leq) (Skip,l))
    | MemOp BoundsCheckArray =>
        with_err err
          (arg2 args (assign_BoundsCheckArray c secn l dest names) (Skip,l))
    | MemOp BoundsCheckBit =>
        with_err err
          (arg2 args (assign_BoundsCheckBit c secn l dest names) (Skip,l))
    | BlockOp BoundsCheckBlock =>
        with_err err
          (arg2 args (assign_BoundsCheckBlock c secn l dest names) (Skip,l))
    | BlockOp Equal => with_err err (arg2 args (assign_Equal c secn l dest names) (Skip,l))
    | BlockOp PolyCompare => with_err err (arg2 args (assign_PolyCompare c secn l dest names) (Skip,l))
    | IntOp Less => with_err err (arg2 args (assign_Less c secn l dest names) (Skip,l))
    | IntOp LessEq => with_err err (arg2 args (assign_LessEq c secn l dest names) (Skip,l))
    | IntOp IntEq => with_err err (arg2 args (assign_IntEq c secn l dest names) (Skip,l))
    | BlockOp LengthBlock => with_err err (arg1 args (assign_LengthBlock c secn l dest names) (Skip,l))
    | MemOp Length => with_err err (arg1 args (assign_Length c secn l dest names) (Skip,l))
    | MemOp LengthByte => with_err err (arg1 args (assign_LengthByte c secn l dest names) (Skip,l))
    | BlockOp (TagLenEq tag len) =>
        with_err err
          (arg1 args (assign_TagLenEq c secn l dest names tag len) (Skip,l))
    | BlockOp (LenEq len) => with_err err (arg1 args (assign_LenEq c secn l dest names len) (Skip,l))
    | BlockOp (TagEq tag) => with_err err (arg1 args (assign_TagEq c secn l dest names tag) (Skip,l))
    | IntOp Add => with_err err (arg2 args (assign_Add c secn l dest names) (Skip,l))
    | IntOp Sub => with_err err (arg2 args (assign_Sub c secn l dest names) (Skip,l))
    | IntOp Mult => with_err err (arg2 args (assign_Mult c secn l dest names) (Skip,l))
    | IntOp Div => with_err err (arg2 args (assign_Div c secn l dest names) (Skip,l))
    | IntOp Mod => with_err err (arg2 args (assign_Mod c secn l dest names) (Skip,l))
    | IntOp IntAnd => (Halt 127w,l,add_err err «integer bitwise and is not supported»)
    | IntOp IntOr => (Halt 127w,l,add_err err «integer bitwise or is not supported»)
    | IntOp IntXor => (Halt 127w,l,add_err err «integer bitwise xor is not supported»)
    | IntOp IntShift => (Halt 127w,l,add_err err «integer shifts are not supported»)
    | IntOp (SmallLsl k) => with_err err (arg1 args (assign_SmallLsl c.arch_width k l dest) (Skip,l))
    | IntOp (SmallAsr k) => with_err err (arg1 args (assign_SmallAsr c.arch_width k l dest) (Skip,l))
    | WordOp (WordOpw W8 opw) => with_err err (arg2 args (assign_WordOpW8 opw c secn l dest names) (Skip,l))
    | WordOp (WordOpw W64 opw) => arg2 args (assign_WordOpW64 opw c secn l err dest names) (Skip,l,err)
    | WordOp (WordShift W8 sh n) => with_err err (arg1 args (assign_WordShiftW8 sh n c secn l dest names) (Skip,l))
    | WordOp (WordShift W64 sh n) => arg1 args (assign_WordShiftW64 sh n c secn l err dest names) (Skip,l,err)
    | WordOp (WordShiftVar W8 sh) => with_err err (arg2 args (assign_WordShiftVarW8 sh c secn l dest names) (Skip,l))
    | WordOp (WordShiftVar W64 sh) => arg2 args (assign_WordShiftVarW64 sh c secn l err dest names) (Skip,l,err)
    | WordOp (WordFromWord b) => arg1 args (assign_WordFromWord b c secn l err dest names) (Skip,l,err)
    | WordOp (WordFromInt) => arg1 args (assign_WordFromInt c secn l err dest names) (Skip,l,err)
    | WordOp (WordToInt) => arg1 args (assign_WordToInt c secn l err dest names) (Skip,l,err)
    | FFI ffi_index => with_err err (arg2 args (assign_FFI ffi_index c secn l dest names) (Skip,l))
    | BlockOp (EqualConst p) => with_err err (arg1 args (assign_EqualConst p c secn l dest names) (Skip,l))
    | Install => with_err err (arg3 args (assign_Install c secn l dest names) (Skip,l))
    | WordOp (FP_cmp fpc) => arg2 args (assign_FP_cmp fpc c secn l err dest names) (Skip,l,err)
    | WordOp (FP_top fpt) => arg3 args (assign_FP_top fpt c secn l err dest names) (Skip,l,err)
    | WordOp (FP_bop fpb) => arg2 args (assign_FP_bop fpb c secn l err dest names) (Skip,l,err)
    | WordOp (FP_uop fpu) => arg1 args (assign_FP_uop fpu c secn l err dest names) (Skip,l,err)
    | _ => (Skip,l,err)
End


Definition force_thunk_def:
  force_thunk (c:data_to_word$config) secn (l:num) (err:mlstring option) ret loc v1 =
    (case encode_header c (8 + 6) 1 of
     | NONE => (Halt 127w,l,add_err err header_err)
     | SOME header =>
     If Test (adjust_var v1) (Imm 1)
       (case ret of
        | NONE => Return 0 [adjust_var v1]
        | SOME (dest,_) => Assign (adjust_var dest) (Var (adjust_var v1)))
       (list_Seq
          [Assign 1 (real_addr c (adjust_var v1));
           Assign 3 (Op And [Load (Var 1); Const 60]);
           If Equal 3 (Imm (&((8 + 6) * 4)))
             (case ret of
              | NONE =>
                 list_Seq
                   [Assign 1 (Load (Op Add [Var 1; Const (& (arch_bytes c.arch_width))]));
                    Return 0 [1]]
              | SOME (dest,_) =>
                  Assign (adjust_var dest)
                         (Load (Op Add [Var 1; Const (& (arch_bytes c.arch_width))]))) $
           If NotEqual 3 (Imm (&((0 + 6) * 4)))
             (case ret of
              | NONE => Return 0 [adjust_var v1]
              | SOME (dest,_) => Assign (adjust_var dest) (Var (adjust_var v1)))
             (list_Seq
                [Assign 5 (Load (Op Add [Var 1; Const (& (arch_bytes c.arch_width))]));
                 (case ret of
                  | NONE => Call NONE (SOME loc) [0; adjust_var v1; 5] NONE
                  | SOME (r,ns) => Call (SOME ([adjust_var r],adjust_sets ns,Skip,secn,l))
                                     (SOME loc) [adjust_var v1; 5] NONE)])]),l+1,err)
      : wordLang$prog # num # mlstring option
End

Definition comp_def:
  comp c (secn:num) (l:num) (err:mlstring option) (js:num list) (p:dataLang$prog) =
    case p of
    | Skip => (Skip:wordLang$prog,l,err)
    | Tick => (Tick,l,err)
    | Raise n => (Raise (adjust_var n),l,err)
    | Return ns => (Return 0 (MAP adjust_var ns),l,err)
    | Move n1 n2 => (Move 0 [(adjust_var n1 ,adjust_var n2)],l,err)
    | Seq p1 p2 =>
        let (q1,l1,err1) = comp c secn l err js p1 in
        let (q2,l2,err2) = comp c secn l1 err1 js p2 in
          (Seq q1 q2,l2,err2)
    | If n p1 p2 =>
        let (q1,l1,err1) = comp c secn l err js p1 in
        let (q2,l2,err2) = comp c secn l1 err1 js p2 in
          (If Equal (adjust_var n) (Imm 2) q1 q2,l2,err2)
    | MakeSpace n names =>
        let k = arch_bytes c.arch_width in
        let w = if n * k < (2 ** arch_width_bits c.arch_width) then &(n * k) else -1 in
          (Seq (Assign 1 (Op Sub [Lookup TriggerGC; Lookup NextFree]))
               (If Lower 1 (Imm w)
                 (list_Seq [SilentFFI c 3 (adjust_sets names);
                            Assign 1 (Const w);
                            Alloc 1 (adjust_sets names);
                            SilentFFI c 3 (adjust_sets names)])
                Skip),l,err)
    | Assign dest op args names => assign c secn l err dest op args names
    | Exit k => (Break (any_el k js 0),l,err)
    | Join names0 p1 names1 p2 names2 =>
        (* neither loop is ever repeated: body jumps to p2 by leaving the inner
           loop; js maps each enclosing Join to the number of loops to leave *)
        let (q1,l1,err1) = comp c secn l err (0 :: MAP (λk. k+2) js) p1 in
        let (q2,l2,err2) = comp c secn l1 err1 (MAP (λk. k+1) js) p2 in
          (Loop NONE
             (Seq (Loop NONE (Seq q1 (Break 1))
                        (insert 0 () (adjust_set names1)))
                  q2)
             (insert 0 () (adjust_set names2)),l2,err2)
    | Force ret loc v => force_thunk c secn l err ret loc v
    | Call ret target args handler =>
        case ret of
        | NONE => (Call NONE target (0::MAP adjust_var args) NONE,l,err)
        | SOME (ns,names) =>
            let ret = SOME (MAP adjust_var ns, adjust_sets names, Skip, secn, l) in
              case handler of
              | NONE => (Call ret target (MAP adjust_var args) NONE, l+1, err)
              | SOME (n,p) =>
                  let (q1,l1,err1) = comp c secn (l+2) err js p in
                  let handler = SOME (adjust_var n, q1, secn, l+1) in
                    (Call ret target (MAP adjust_var args) handler, l1, err1)
End

Definition compile_part_def:
  compile_part c (n,arg_count,p,md) = (n,arg_count+1n,FST (comp c n 2 NONE [] p),md)
End

Definition in_function_def:
  in_function (Metadata name _) =
    if name = «» then «» else concat [« (in function »; name; «)»]
End

(* compiles each function, keeping the first error found *)
Definition compile_parts_def:
  compile_parts c [] = ([],NONE) ∧
  compile_parts c ((n,arg_count,p,md)::ps) =
    let (q,_,err) = comp c n 2 NONE [] p in
    let (qs,errs) = compile_parts c ps in
      ((n,arg_count+1n,q,md)::qs,
       case err of
       | NONE => errs
       | SOME msg => SOME (msg ^ in_function md))
End

Theorem FST_compile_parts:
  ∀ps. FST (compile_parts c ps) = MAP (compile_part c) ps
Proof
  Induct \\ simp [compile_parts_def,FORALL_PROD,compile_part_def]
  \\ rpt gen_tac \\ rpt (pairarg_tac \\ gvs [])
QED

Definition MemCopy_code_def:
  MemCopy_code c =
    If Test 2 (Reg 2) (Return 0 [8])
        (list_Seq [Assign 1 (Load (Var 4));
                   Assign 2 (Op Sub [Var 2; Const 2]);
                   Assign 4 (Op Add [Var 4; Const (& (arch_bytes c.arch_width))]);
                   Store (Var 6) 1;
                   Assign 6 (Op Add [Var 6; Const (& (arch_bytes c.arch_width))]);
                   Call NONE (SOME MemCopy_location) [0;2;4;6;8] NONE])
      :wordLang$prog
End

(* Fast byte copying: vars 0,2,4,6,8 hold return loc, length, source,
   destination and result; the word loop also keeps a carry word (10)
   and the shifts (12,14) that realign source words to the destination *)

Definition ByteCopyWords_code_def:
  ByteCopyWords_code c =
    let k = &(arch_bytes c.arch_width) in
    list_Seq [
      Assign 1 (Load (Var 4));
      Assign 3 (Load (Op Add [Var 4; Const k]));
      Assign 5 (Load (Op Add [Var 4; Const (2 * k)]));
      Store (Var 6) 1;
      Store (Op Add [Var 6; Const k]) 3;
      Store (Op Add [Var 6; Const (2 * k)]) 5] :wordLang$prog
End

(* each stored word is the carry plus the start of the next source word;
   the rest of that source word becomes the new carry *)
Definition ByteCopyShiftWords_code_def:
  ByteCopyShiftWords_code c =
    let k = &(arch_bytes c.arch_width) in
    let push = if c.be then Lsr else Lsl in
    let pull = if c.be then Lsl else Lsr in
    list_Seq [
      Assign 1 (Load (Var 4));
      Assign 3 (Load (Op Add [Var 4; Const k]));
      Assign 5 (Load (Op Add [Var 4; Const (2 * k)]));
      Assign 7 (Op Or [Var 10; Shift push (Var 1) (Var 12)]);
      Store (Var 6) 7;
      Assign 7 (Op Or [Shift pull (Var 1) (Var 14);
                       Shift push (Var 3) (Var 12)]);
      Store (Op Add [Var 6; Const k]) 7;
      Assign 7 (Op Or [Shift pull (Var 3) (Var 14);
                       Shift push (Var 5) (Var 12)]);
      Store (Op Add [Var 6; Const (2 * k)]) 7;
      Assign 10 (Shift pull (Var 5) (Var 14))] :wordLang$prog
End

(* copy bytes until the source is aligned; then round the destination
   down and keep its leading bytes as the initial carry *)
Definition ByteCopyAlign_code_def:
  ByteCopyAlign_code c =
    let k = &(arch_bytes c.arch_width) in
    let pull = if c.be then Lsl else Lsr in
    If Lower 2 (Imm (3 * k))
      (Call NONE (SOME ByteCopyAdd_location) [0;2;4;6;8] NONE)
      (If Test 4 (Imm (k - 1))
        (list_Seq [
          Assign 12 (ShiftN Lsl (Op And [Var 6; Const (k - 1)]) 3);
          Assign 14 (Op Sub [Const (&(arch_width_bits c.arch_width)); Var 12]);
          If Equal 12 (Imm 0)
            (list_Seq [Assign 10 (Const 0); Assign 14 (Const 0)])
            (list_Seq [
              Assign 6 (Op And [Var 6; Const (-k)]);
              Assign 10 (Op And [Load (Var 6);
                                 Shift pull (Const (-1)) (Var 14)])]);
          Call NONE (SOME ByteCopyLoop_location) [0;2;4;6;8;10;12;14] NONE])
        (list_Seq [
          Inst (Mem Load8 1 (Addr 4 0));
          Inst (Mem Store8 1 (Addr 6 0));
          Assign 2 (Op Sub [Var 2; Const 1]);
          Assign 4 (Op Add [Var 4; Const 1]);
          Assign 6 (Op Add [Var 6; Const 1]);
          Call NONE (SOME ByteCopyAlign_location) [0;2;4;6;8] NONE]))
      :wordLang$prog
End

(* three words per iteration; at the end, flush the carry into the
   destination and copy the remaining bytes one at a time *)
Definition ByteCopyLoop_code_def:
  ByteCopyLoop_code c =
    let k = &(arch_bytes c.arch_width) in
    let push = if c.be then Lsr else Lsl in
    If Lower 2 (Imm (3 * k))
      (list_Seq [
        If Equal 12 (Imm 0) Skip
          (list_Seq [
            Assign 1 (Op Or [Var 10; Op And [Load (Var 6);
                              Shift push (Const (-1)) (Var 12)]]);
            Store (Var 6) 1;
            Assign 6 (Op Add [Var 6; ShiftN Lsr (Var 12) 3])]);
        Call NONE (SOME ByteCopyAdd_location) [0;2;4;6;8] NONE])
      (list_Seq [
        If Equal 12 (Imm 0) (ByteCopyWords_code c) (ByteCopyShiftWords_code c);
        Assign 2 (Op Sub [Var 2; Const (3 * k)]);
        Assign 4 (Op Add [Var 4; Const (3 * k)]);
        Assign 6 (Op Add [Var 6; Const (3 * k)]);
        Call NONE (SOME ByteCopyLoop_location) [0;2;4;6;8;10;12;14] NONE])
      :wordLang$prog
End

Definition ByteCopy_code_def:
  ByteCopy_code c =
    let fast = Call NONE (SOME ByteCopyAlign_location) [0;6;2;8;1] NONE in
    let slow =
      If Lower 4 (Reg 10)
        (list_Seq [Assign 3 (Op Sub [Var 6; Const 1]);
                   Assign 2 (Op Add [Var 2; Var 3]);
                   Assign 8 (Op Add [Var 8; Var 3]);
                   Call NONE (SOME ByteCopySub_location) [0;6;2;8;1] NONE])
        (Call NONE (SOME ByteCopyAdd_location) [0;6;2;8;1] NONE)
    in list_Seq [
      Assign 4 (ShiftVar (arch_width_bits c.arch_width) Lsr 4 1);
      Assign 6 (ShiftVar (arch_width_bits c.arch_width) Lsr 6 1);
      Assign 10 (ShiftVar (arch_width_bits c.arch_width) Lsr 10 1);
      Assign 1 Unit;
      Assign 2 (Op Add [real_addr c 2; Const (& (arch_bytes c.arch_width)); Var 4]);
      Assign 8 (Op Add [real_addr c 8; Const (& (arch_bytes c.arch_width)); Var 10]);
      Assign 3 (Op Sub [Var 8; Var 2]);
      Assign 5 (Op Sub [Var 2; Var 8]);
      (* fast unless the source and destination ranges overlap *)
      If NotLower 3 (Reg 6) (If NotLower 5 (Reg 6) fast slow) slow]
      :wordLang$prog
End

Definition ByteCopyAdd_code_def:
  ByteCopyAdd_code =
  If Lower 2 (Imm 4) (* n <+ 4w *)
    (
      If Lower 2 (Imm 2) (* n <+ 2w *)
      (
        If Equal 2 (Imm 0) (Return 0 [8]) (* n = 0w *)
        (
          list_Seq[
            Inst (Mem Load8 1 (Addr 4 0));
            Inst (Mem Store8 1(Addr 6 0));
            Return 0 [8]
          ]
        )
      )
      (list_Seq [
        Inst (Mem Load8 1 (Addr 4 0));
        Inst (Mem Load8 3 (Addr 4 1));
        If Equal 2 (Imm 2)
          (list_Seq [
            Inst (Mem Store8 1 (Addr 6 0));
            Inst (Mem Store8 3 (Addr 6 1));
            Return 0 [8]
          ])
          (list_Seq [
            Inst (Mem Load8 5 (Addr 4 2));
            Inst (Mem Store8 1 (Addr 6 0));
            Inst (Mem Store8 3 (Addr 6 1));
            Inst (Mem Store8 5 (Addr 6 2));
            Return 0 [8]
          ])
      ])
    )
    (list_Seq [
     Inst (Mem Load8 1 (Addr 4 0));
     Inst (Mem Load8 3 (Addr 4 1));
     Inst (Mem Load8 5 (Addr 4 2));
     Inst (Mem Load8 7 (Addr 4 3));
     Inst (Mem Store8 1 (Addr 6 0));
     Inst (Mem Store8 3 (Addr 6 1));
     Inst (Mem Store8 5 (Addr 6 2));
     Inst (Mem Store8 7 (Addr 6 3));
     Assign 9 (Op Sub [Var 2; Const 4]);
     Assign 11 (Op Add [Var 4; Const 4]);
     Assign 13 (Op Add [Var 6; Const 4]);
     Call NONE (SOME ByteCopyAdd_location) [0;9;11;13;8] NONE
    ])
End

Definition ByteCopySub_code_def:
  ByteCopySub_code =
  If Lower 2 (Imm 4) (* n <+ 4w *)
    (
      If Lower 2 (Imm 2) (* n <+ 2w *)
      (
        If Equal 2 (Imm 0) (Return 0 [8]) (* n = 0w *)
        (
          list_Seq[
            Inst (Mem Load8 1 (Addr 4 0));
            Inst (Mem Store8 1(Addr 6 0));
            Return 0 [8]
          ]
        )
      )
      (list_Seq [
        Inst (Mem Load8 1 (Addr 4 0));
        Inst (Mem Load8 3 (Addr 4 (-1)));
        If Equal 2 (Imm 2)
          (list_Seq [
            Inst (Mem Store8 1 (Addr 6 0));
            Inst (Mem Store8 3 (Addr 6 (-1)));
            Return 0 [8]
          ])
          (list_Seq [
            Inst (Mem Load8 5 (Addr 4 (-2)));
            Inst (Mem Store8 1 (Addr 6 0));
            Inst (Mem Store8 3 (Addr 6 (-1)));
            Inst (Mem Store8 5 (Addr 6 (-2)));
            Return 0 [8]
          ])
      ])
    )
    (list_Seq [
     Inst (Mem Load8 1 (Addr 4 0));
     Inst (Mem Load8 3 (Addr 4 (-1)));
     Inst (Mem Load8 5 (Addr 4 (-2)));
     Inst (Mem Load8 7 (Addr 4 (-3)));
     Inst (Mem Store8 1 (Addr 6 0));
     Inst (Mem Store8 3 (Addr 6 (-1)));
     Inst (Mem Store8 5 (Addr 6 (-2)));
     Inst (Mem Store8 7 (Addr 6 (-3)));
     Assign 9 (Op Sub [Var 2; Const 4]);
     Assign 11 (Op Sub [Var 4; Const 4]);
     Assign 13 (Op Sub [Var 6; Const 4]);
     Call NONE (SOME ByteCopySub_location) [0;9;11;13;8] NONE
    ])
End

(* write the header of the new byte array, then zero the words the copy
   may read back: the first one and the last four, which also zeroes the
   padding *)
Definition ByteCopyNewInit_code_def:
  ByteCopyNewInit_code c =
    let k = &(arch_bytes c.arch_width) in
    let h = Op Add [ShiftN Lsr (Var 6) 1; Const k] in
    list_Seq [
      Assign 9 (Lookup NextFree);
      Assign 5 (Op Or [Const 7;
        ShiftN Lsl h (arch_width_bits c.arch_width - arch_shift c.arch_width - c.len_size)]);
      Store (Var 9) 5;
      Assign 7 (ShiftN Lsr h (arch_shift c.arch_width));
      Assign 11 (Op Add [Var 9; ShiftN Lsl (Var 7) (arch_shift c.arch_width)]);
      Assign 13 (Const 0);
      Store (Var 11) 13;
      If Lower 7 (Imm 2) Skip
        (Store (Op Sub [Var 11; Const k]) 13);
      If Lower 7 (Imm 3) Skip
        (Store (Op Sub [Var 11; Const (2 * k)]) 13);
      If Lower 7 (Imm 4) Skip
        (Store (Op Sub [Var 11; Const (3 * k)]) 13);
      Store (Op Add [Var 9; Const k]) 13;
      Set NextFree (Op Add [Var 11; Const k])] :wordLang$prog
End

Definition ByteCopyNew_code_def:
  ByteCopyNew_code c =
    let k = &(arch_bytes c.arch_width) in
    let limit = MIN (2 ** c.len_size) ((2 ** arch_width_bits c.arch_width) DIV 16) in
    let h = Op Add [ShiftN Lsr (Var 6) 1; Const k] in
    list_Seq [
      BignumHalt 6;
      Assign 1 (SmallLsr h (arch_shift c.arch_width - 1));
      AllocVar c limit (fromList [();();()]);
      ByteCopyNewInit_code c;
      Assign 8 (Op Or [Const 1;
        ShiftN Lsl (Op Sub [Var 9; Lookup CurrHeap])
          (shift_length c - arch_shift c.arch_width)]);
      Assign 4 (Op Add [real_addr c 2; Const k; ShiftN Lsr (Var 4) 1]);
      Assign 6 (ShiftN Lsr (Var 6) 1);
      Assign 9 (Op Add [Var 9; Const k]);
      Call NONE (SOME ByteCopyAlign_location) [0;6;4;9;8] NONE] :wordLang$prog
End

(* Arguments: tagged count, source, destination, result. *)
Definition WordCopy_code_def:
  WordCopy_code c =
    If Equal 2 (Imm 0) (Return 0 [8])
      (list_Seq [
        Assign 1 (ShiftN Lsl (Var 2) (arch_shift c.arch_width - 1));
        Assign 3 (Op Sub [Var 6; Var 4]);
        If Lower 3 (Reg 1)
          (list_Seq [
            Assign 4 (Op Add [Var 4; Var 1]);
            Assign 6 (Op Add [Var 6; Var 1]);
            Call NONE (SOME WordCopySub_location) [0;2;4;6;8] NONE])
          (list_Seq [
            Assign 3 (Op Sub [Var 4; Var 6]);
            If Lower 3 (Reg 1)
              (Call NONE (SOME WordCopyAdd_location) [0;2;4;6;8] NONE)
              (Call NONE (SOME WordCopyLoop_location) [0;2;4;6;8] NONE)])])
      :wordLang$prog
End

Definition WordCopyLoop_code_def:
  WordCopyLoop_code c =
    If Lower 2 (Imm 12)
      (Call NONE (SOME WordCopyAdd_location) [0;2;4;6;8] NONE)
      (list_Seq (
        GENLIST (\i. Assign (2 * i + 1)
          (Load (Op Add [Var 4; Const (& (i * arch_bytes c.arch_width))]))) 6 ++
        GENLIST (\i. Store
          (Op Add [Var 6; Const (& (i * arch_bytes c.arch_width))])
          (2 * i + 1)) 6 ++
        [Assign 2 (Op Sub [Var 2; Const 12]);
         Assign 4 (Op Add [Var 4; Const (& (6 * arch_bytes c.arch_width))]);
         Assign 6 (Op Add [Var 6; Const (& (6 * arch_bytes c.arch_width))]);
         Call NONE (SOME WordCopyLoop_location) [0;2;4;6;8] NONE]))
      :wordLang$prog
End

Definition WordCopyAdd_code_def:
  WordCopyAdd_code c =
    If Equal 2 (Imm 0) (Return 0 [8])
      (list_Seq [
        Assign 1 (Load (Var 4));
        Store (Var 6) 1;
        Assign 2 (Op Sub [Var 2; Const 2]);
        Assign 4 (Op Add [Var 4; Const (& (arch_bytes c.arch_width))]);
        Assign 6 (Op Add [Var 6; Const (& (arch_bytes c.arch_width))]);
        Call NONE (SOME WordCopyAdd_location) [0;2;4;6;8] NONE])
      :wordLang$prog
End

Definition WordCopySub_code_def:
  WordCopySub_code c =
    If Equal 2 (Imm 0) (Return 0 [8])
      (list_Seq [
        Assign 4 (Op Sub [Var 4; Const (& (arch_bytes c.arch_width))]);
        Assign 6 (Op Sub [Var 6; Const (& (arch_bytes c.arch_width))]);
        Assign 1 (Load (Var 4));
        Store (Var 6) 1;
        Assign 2 (Op Sub [Var 2; Const 2]);
        Call NONE (SOME WordCopySub_location) [0;2;4;6;8] NONE])
      :wordLang$prog
End

(* Equality of two heap objects that are equal iff their headers and all the
   words that follow are equal, i.e. immutable strings and bignums. *)
Definition WordsEq_code_def:
  WordsEq_code c =
    list_Seq [
      Assign 2 (real_addr c 2);
      Assign 4 (real_addr c 4);
      Assign 1 (Load (Var 2));
      Assign 3 (Load (Var 4));
      If Equal 1 (Reg 3) Skip (Seq (Assign 2 FALSE_CONST) (Return 0 [2]));
      Assign 6 (ShiftN Lsr (Var 1) (arch_width_bits c.arch_width - c.len_size));
      Assign 2 (Op Add [Var 2; Const (& (arch_bytes c.arch_width))]);
      Assign 4 (Op Add [Var 4; Const (& (arch_bytes c.arch_width))]);
      Call NONE (SOME WordsEqLoop_location) [0;2;4;6] NONE]
      :wordLang$prog
End

Definition WordsEqLoop_code_def:
  WordsEqLoop_code c =
    If Equal 6 (Imm 0) (Seq (Assign 2 TRUE_CONST) (Return 0 [2]))
      (list_Seq [
        Assign 1 (Load (Var 2));
        Assign 3 (Load (Var 4));
        If Equal 1 (Reg 3) Skip (Seq (Assign 2 FALSE_CONST) (Return 0 [2]));
        Assign 2 (Op Add [Var 2; Const (& (arch_bytes c.arch_width))]);
        Assign 4 (Op Add [Var 4; Const (& (arch_bytes c.arch_width))]);
        Assign 6 (Op Sub [Var 6; Const 1]);
        Call NONE (SOME WordsEqLoop_location) [0;2;4;6] NONE])
      :wordLang$prog
End

Definition stubs_def:
  stubs data_conf = [
    (FromList_location,4n,(FromList_code data_conf):wordLang$prog );
    (FromList1_location,6n,FromList1_code data_conf);
    (RefByte_location,4n,RefByte_code data_conf);
    (RefArray_location,3n,RefArray_code data_conf);
    (Replicate_location,5n,Replicate_code data_conf);
    (AnyArith_location,4n,AnyArith_code data_conf);
    (Add_location,3n,Add_code);
    (Sub_location,3n,Sub_code);
    (Mul_location,3n,Mul_code);
    (Div_location,3n,Div_code);
    (Mod_location,3n,Mod_code);
    (Compare1_location,4n,Compare1_code data_conf);
    (Compare_location,3n,Compare_code data_conf);
    (Equal1_location,4n,Equal1_code data_conf);
    (Equal_location,3n,Equal_code data_conf);
    (LongDiv1_location,7n,LongDiv1_code data_conf);
    (LongDiv_location,4n,LongDiv_code data_conf);
    (Install_location,3n,Install_code data_conf);
    (ByteCopyAlign_location,5n,ByteCopyAlign_code data_conf);
    (InstallData_location,4n,InstallData_code data_conf);
    (Append_location,3n,Append_code data_conf);
    (AppendMainLoop_location,6n,AppendMainLoop_code data_conf);
    (AppendLenLoop_location,3n,AppendLenLoop_code data_conf);
    (XorLoop_location,4n,XorLoop_code data_conf);
    (SmallnumDivMod_location,3n,SmallnumDivMod_code data_conf);
    (StringCmpLoop_location,6n,StringCmpLoop_code data_conf);
    (ScanEq_location,5n,ScanEq_code data_conf);
    (ScanNeq_location,5n,ScanNeq_code data_conf);
    (MemCopy_location,5n,MemCopy_code data_conf);
    (ByteCopy_location,6n,ByteCopy_code data_conf);
    (ByteCopyAdd_location,5n,ByteCopyAdd_code);
    (ByteCopySub_location,5n,ByteCopySub_code);
    (ByteCopyNew_location,4n,ByteCopyNew_code data_conf);
    (WordCopy_location,5n,WordCopy_code data_conf);
    (WordCopyLoop_location,5n,WordCopyLoop_code data_conf);
    (WordCopyAdd_location,5n,WordCopyAdd_code data_conf);
    (WordCopySub_location,5n,WordCopySub_code data_conf);
    (WordsEq_location,3n,WordsEq_code data_conf);
    (WordsEqLoop_location,4n,WordsEqLoop_code data_conf);
    (ByteCopyLoop_location,8n,ByteCopyLoop_code data_conf)
  ] ++ generated_bignum_stubs (arch_width_bits data_conf.arch_width) Bignum_location
End

Definition stub_names_def:
  stub_names () = [
    (FromList_location,«_FromList»);
    (FromList1_location,«_FromList1»);
    (RefByte_location,«_RefByte»);
    (RefArray_location,«_RefArray»);
    (Replicate_location,«_Replicate»);
    (AnyArith_location,«_AnyArith»);
    (Add_location,«_Add»);
    (Sub_location,«_Sub»);
    (Mul_location,«_Mul»);
    (Div_location,«_Div»);
    (Mod_location,«_Mod»);
    (Compare1_location,«_Compare1»);
    (Compare_location,«_Compare»);
    (Equal1_location,«_Equal1»);
    (Equal_location,«_Equal»);
    (LongDiv1_location,«_LongDiv1»);
    (LongDiv_location,«_LongDiv»);
    (Install_location,«_Install»);
    (ByteCopyAlign_location,«_ByteCopyAlign»);
    (InstallData_location,«_InstallData»);
    (Append_location,«_Append»);
    (AppendMainLoop_location,«_AppendMainLoop»);
    (AppendLenLoop_location,«_AppendLenLoop»);
    (XorLoop_location,«_XorLoop»);
    (SmallnumDivMod_location,«_SmallnumDivMod»);
    (StringCmpLoop_location,«_StringCmpLoop»);
    (ScanEq_location,«_ScanEq»);
    (ScanNeq_location,«_ScanNeq»);
    (MemCopy_location,«_MemCopy»);
    (ByteCopy_location,«_ByteCopy»);
    (ByteCopyAdd_location,«_ByteCopyAdd»);
    (ByteCopySub_location,«_ByteCopySub»);
    (ByteCopyNew_location,«_ByteCopyNew»);
    (WordCopy_location,«_WordCopy»);
    (WordCopyLoop_location,«_WordCopyLoop»);
    (WordCopyAdd_location,«_WordCopyAdd»);
    (WordCopySub_location,«_WordCopySub»);
    (WordsEq_location,«_WordsEq»);
    (WordsEqLoop_location,«_WordsEqLoop»);
    (ByteCopyLoop_location,«_ByteCopyLoop»)
  ] ++ GENLIST (\i. (i + Bignum_location, «_Bignum»))
    (data_num_stubs - Bignum_location)
End

(* the stubs, with metadata attached; the name of each stub is looked up in
   stub_names so that the names are not written down twice *)
Definition stubs_md_def:
  stubs_md data_conf =
    MAP (λ(n,arg_count,p).
           (n, arg_count, p,
            Metadata (case ALOOKUP (stub_names ()) n of
                      | SOME s => s
                      | NONE => strlit "") [Stub]))
        (stubs data_conf : (num # num # wordLang$prog) list)
End

Theorem check_stubs_length:
   word_num_stubs + LENGTH (stubs c) = data_num_stubs
Proof
  simp [stubs_def,word_bignumTheory.generated_bignum_stubs_eq]
  \\ EVAL_TAC
QED

Theorem check_LongDiv_location:
   LongDiv_location = word_bignum$div_location
Proof
  EVAL_TAC
QED

Definition compile_def:
  compile data_conf word_conf asm_conf prog =
    let data_conf =
      (data_conf with <| has_fp_ops := (1 < asm_conf.fp_reg_count);
                      has_fp_tern := (asm_conf.ISA = ARMv7 /\ 2 < asm_conf.fp_reg_count) |>) in
    let p = stubs_md data_conf ++ MAP (compile_part data_conf) prog in
      word_to_word$compile word_conf (asm_conf:asm_config) p
End

(* compile_err is compile but it fails with an error message if some part
   of the input program cannot be compiled *)
Definition compile_err_def:
  compile_err data_conf word_conf asm_conf prog =
    let data_conf =
      (data_conf with <| has_fp_ops := (1 < asm_conf.fp_reg_count);
                      has_fp_tern := (asm_conf.ISA = ARMv7 /\ 2 < asm_conf.fp_reg_count) |>) in
    let (p,err) = compile_parts data_conf prog in
      case err of
      | SOME msg => INL msg
      | NONE => INR (word_to_word$compile word_conf (asm_conf:asm_config)
                       (stubs_md data_conf ++ p))
End

Theorem compile_err_thm:
  compile_err data_conf word_conf asm_conf prog =
    let dc =
      (data_conf with <| has_fp_ops := (1 < asm_conf.fp_reg_count);
                      has_fp_tern := (asm_conf.ISA = ARMv7 /\ 2 < asm_conf.fp_reg_count) |>) in
    case SND (compile_parts dc prog) of
    | SOME msg => INL msg
    | NONE => INR (compile data_conf word_conf asm_conf prog)
Proof
  simp [compile_err_def,compile_def,GSYM FST_compile_parts]
  \\ qmatch_goalsub_abbrev_tac `compile_parts dc p`
  \\ Cases_on `compile_parts dc p` \\ simp []
  \\ CASE_TAC \\ simp []
QED

Definition compile_0_def:
  compile_0 data_conf (asm_conf:asm_config) prog =
    let data_conf = (data_conf with
                      <| has_fp_ops := (1 < asm_conf.fp_reg_count);
                         has_fp_tern := (asm_conf.ISA = ARMv7 /\
                                         2 < asm_conf.fp_reg_count) |>)
    in
      stubs_md data_conf ++ MAP (compile_part data_conf) prog
End

(* Compute the call graph without evaluating integer constant payloads. *)
val call_graph_EVAL = computeLib.RESTR_EVAL_CONV
  [``int_bitwise$int_or``,``int_bitwise$int_and``,``int_bitwise$int_xor``];

val th_FF = call_graph_EVAL ``full_call_graph AnyArith_location
       (fromAList (stubs_md (data_conf with <| call_empty_ffi := F ;
                                                     has_longdiv := F |>)))``
val th_FT = call_graph_EVAL ``full_call_graph AnyArith_location
       (fromAList (stubs_md (data_conf with <| call_empty_ffi := F ;
                                                     has_longdiv := T |>)))``
val th_TF = call_graph_EVAL ``full_call_graph AnyArith_location
       (fromAList (stubs_md (data_conf with <| call_empty_ffi := T ;
                                                     has_longdiv := F |>)))``
val th_TT = call_graph_EVAL ``full_call_graph AnyArith_location
       (fromAList (stubs_md (data_conf with <| call_empty_ffi := T ;
                                                     has_longdiv := T |>)))``

Definition AnyArith_call_tree_def:
  AnyArith_call_tree = ^(th_FF |> concl |> rand )
End

Definition structure_le_def:
  structure_le Leaf _ = T /\
  structure_le _ Unknown = T /\
  structure_le (Const k1 t1) (Const k2 t2) =
    (k1 <= k2 /\ structure_le t1 t2) /\
  structure_le (Call n1 t2) (Call m1 u2) =
    (n1 = m1 /\ structure_le t2 u2) /\
  structure_le (Branch t1 t2) (Branch u1 u2) =
    (structure_le t1 u1 /\ structure_le t2 u2) /\
  structure_le _ _ = F
End

Theorem AnyArith_call_tree_thm:
  structure_le
    (full_call_graph AnyArith_location (fromAList (stubs_md (data_conf))))
    AnyArith_call_tree
Proof
  Cases_on `data_conf.call_empty_ffi`
  \\ Cases_on `data_conf.has_longdiv`
  THEN1
   (`data_conf = data_conf with <| call_empty_ffi := T ;
                                    has_longdiv := T |>`
      by fs [fetch "-" "config_component_equality"]
    \\ pop_assum (fn th => once_rewrite_tac [th])
    \\ rewrite_tac [th_TT,AnyArith_call_tree_def,structure_le_def])
  THEN1
   (`data_conf = data_conf with <| call_empty_ffi := T ;
                                    has_longdiv := F |>`
      by fs [fetch "-" "config_component_equality"]
    \\ pop_assum (fn th => once_rewrite_tac [th])
    \\ rewrite_tac [th_TF,AnyArith_call_tree_def,structure_le_def])
  THEN1
   (`data_conf = data_conf with <| call_empty_ffi := F ;
                                    has_longdiv := T |>`
      by fs [fetch "-" "config_component_equality"]
    \\ pop_assum (fn th => once_rewrite_tac [th])
    \\ rewrite_tac [th_FT,AnyArith_call_tree_def,structure_le_def])
  THEN1
   (`data_conf = data_conf with <| call_empty_ffi := F ;
                                    has_longdiv := F |>`
      by fs [fetch "-" "config_component_equality"]
    \\ pop_assum (fn th => once_rewrite_tac [th])
    \\ rewrite_tac [th_FF,AnyArith_call_tree_def,structure_le_def])
QED
