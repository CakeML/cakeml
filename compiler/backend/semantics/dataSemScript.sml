(*
  The formal semantics of dataLang
*)
Theory dataSem
Ancestors
  data_simp data_live data_space dataLang bvlSem raised
  data_to_word (* TODO: immoral, semantics shouldn't depend on compiler *)
Libs
  preamble

val _ = numLib.prefer_num ();

Datatype:
  v = Number int              (* integer *)
    | Word64 word64           (* 64-bit word *)
    | Block num num (v list)  (* cons block: timestamp, tag and payload *)
    | CodePtr num             (* code pointer *)
    | RefPtr bool num         (* pointer to ref cell *)
End

Definition Boolv_def:
  Boolv b = Block 0 (bool_to_tag b) []
End

Definition Unit_def:
  Unit = Block 0 (tuple_tag) []
End

(* Stack frame with:
   -  A stack frame size `ss` (NONE when unbounded)
   -  The local environment `env`
   -  Possibly a `handler`

  *)
Datatype:
       (* Env  ss           env  *)
  stack = Env (num option) (v num_map)
       (* Exc  ss           env        handler*)
        | Exc (num option) (v num_map) num
End

Datatype:
  limits =
    <| heap_limit   : num;    (* number of words in the heap *)
       length_limit : num;    (* length field in a Block *)
       stack_limit  : num;    (* max stack size *)
       arch_64_bit  : bool;   (* the arch is either 64-bit or 32-bit *)
       has_fp_ops   : bool;   (* the arch supports float ops *)
       has_fp_tops  : bool    (* the arch supports float ops *)
       |>
End

Datatype:
  state =
    <| locals      : v num_map
     ; locals_size : num option  (* size of locals when pushed to stack, NONE if unbounded *)
     ; stack       : stack list
     ; stack_max   : num option  (* largest stack seen so far, NONE if unbounded *)
     ; stack_frame_sizes : num num_map (* stack frame sizes, unbounded if unmapped *)
     ; global      : num option
     ; handler     : num
     ; refs        : v ref num_map
     ; compile     : 'c -> (num # num # dataLang$prog # metadata) list -> (mlstring # word64 list # 'c) option
     ; clock       : num
     ; arch_width  : asm$arch_width
     ; code        : (num # dataLang$prog # metadata) num_map
     ; ffi         : 'ffi ffi_state
     ; space       : num
     ; tstamps     : num option
     ; limits      : limits
     ; safe_for_space   : bool
     ; peak_heap_length : num
     ; compile_oracle   : num -> 'c # (num # num # dataLang$prog # metadata) list
     ; ptr_eq_oracle    : num -> num -> bool |>
End

val s = ``(s:('c,'ffi) dataSem$state)``
val vs = ``(vs:dataSem$v list)``

Definition arch_size_def:
  arch_size lims = if lims.arch_64_bit then 64 else 32:num
End

Definition check_res_def:
  check_res r (n, refs, seen) =
    if sptree$size refs <= sptree$size r then (n, refs, seen) else (n, r, seen)
End

Theorem check_res_IMP:
  !y. (n,r,s) = check_res t y ==> size r <= size t
Proof
  fs [FORALL_PROD,check_res_def] \\ rw []
QED

Definition small_num_def:
  small_num arch64 (i:int) =
    if arch64 then -(2 ** 62) <= i /\ i < (2 ** 62)
              else -(2 ** 30) <= i /\ i < (2 ** 30)
End

Definition bignum_digits_def:
  bignum_digits arch64 n =
    if n = 0 then 0 else
      let d = if arch64 then 64 else 32 in
        1n + bignum_digits arch64 (n DIV 2 ** d)
End

Definition bignum_size_def:
  bignum_size arch64 i =
    1 + bignum_digits arch64 (Num (ABS i))
End

Definition size_of_def:
  (size_of lims [] refs seen = (0, refs, seen)) /\
  (size_of lims (x::y::ys) refs seen =
    let (n1,refs1,seen1) = check_res refs (size_of lims (y::ys) refs seen) in
    let (n2,refs2,seen2) = size_of lims [x] refs1 seen1 in
      (n1+n2,refs2,seen2)) /\
  (size_of lims [Word64 _] refs seen = (3, refs, seen)) /\
  (size_of lims [Number i] refs seen =
    (if small_num lims.arch_64_bit i then 0 else bignum_size lims.arch_64_bit i, refs, seen)) /\
  (size_of lims [CodePtr _] refs seen = (0, refs, seen)) /\
  (size_of lims [RefPtr _ r] refs seen =
     case sptree$lookup r refs of
     | NONE => (0, refs, seen)
     | SOME (ByteArray _ bs) => (LENGTH bs DIV (arch_size lims DIV 8) + 2, delete r refs, seen)
     | SOME (ValueArray vs) => let (n,refs,seen) = size_of lims vs (delete r refs) seen in
                                 (n + LENGTH vs + 1, refs, seen)
     | SOME (Thunk _ v) => let (n,refs,seen) = size_of lims [v] (delete r refs) seen in
                             (n + 2, refs, seen)
     | SOME (MutBlock tg fin ls c rs) =>
         let (n,refs,seen) = size_of lims (ls ++ [c] ++ rs) (delete r refs) seen in
           (n + LENGTH ls + LENGTH rs + 2, refs, seen)) /\
  (size_of lims [Block ts tag []]) refs seen =
     (if is_exn_tag tag then 1 else 0, refs, seen) /\
  (size_of lims [Block ts tag vs] refs seen =
     if IS_SOME (sptree$lookup ts seen) then (0, refs, seen) else
       let (n,refs,seen) = size_of lims vs refs (insert ts () seen) in
         (n + LENGTH vs + 1, refs, seen))
Termination
  WF_REL_TAC `(inv_image (measure I LEX measure (list_size v_size))
                          (\(lims,vs,refs,seen). (sptree$size refs,vs)))`
  \\ rpt strip_tac \\ fs [sptreeTheory.size_delete]
  \\ imp_res_tac miscTheory.lookup_zero \\ fs []
  \\ rw [] \\ fs []
  \\ imp_res_tac check_res_IMP \\ fs []
End

Theorem check_res_size_of[local]:
  check_res refs (size_of lims vs refs seen) = size_of lims vs refs seen
Proof
  qsuff_tac
    `!lims vs refs seen. size (( \ (n,refs,seen). refs) (size_of lims vs refs seen)) <= size refs`
  THEN1 (rw [] \\ pop_assum (assume_tac o SPEC_ALL) \\ pairarg_tac \\ fs [check_res_def])
  \\ ho_match_mp_tac size_of_ind \\ fs [size_of_def] \\ rw []
  \\ rpt (pairarg_tac \\ fs []) \\ rveq \\ fs[]
  \\ fs [check_res_def,bool_case_eq,option_case_eq,pair_case_eq,CaseEq"ref"]
  \\ rveq \\ fs [] \\ rpt (pairarg_tac \\ fs []) \\ rveq \\ fs[] \\ fs [size_delete]
QED

Theorem size_of_def[allow_rebind,compute] = REWRITE_RULE [check_res_size_of] size_of_def
Theorem size_of_ind[allow_rebind] = REWRITE_RULE [check_res_size_of] size_of_ind

Definition extract_stack_def:
  extract_stack (Env _ env) = toList env /\
  extract_stack (Exc _ env _) = toList env
End

Definition global_to_vs_def:
  global_to_vs NONE = [] /\
  global_to_vs (SOME n) = [RefPtr T n]
End

Definition stack_to_vs_def:
  stack_to_vs ^s =
    toList s.locals ++ FLAT (MAP extract_stack s.stack) ++ global_to_vs s.global
End

(* Measures the amount of space everything in a dataLang "heap" would need
   to fit in wordLang memory (over-approximation) *)
Definition size_of_heap_def:
  size_of_heap ^s =
    let (n,_,_) = size_of s.limits (stack_to_vs ^s) ^s.refs LN in
      n
End

Definition no_thunks_in_refs_def:
  no_thunks_in_refs refs ⇔ ∀k e v. lookup k refs ≠ SOME (Thunk e v)
End

Overload add_space_safe =
  ``λk ^s. s.safe_for_space
           ∧ no_thunks_in_refs s.refs
           ∧ size_of_heap s + k <= s.limits.heap_limit``

Overload heap_peak =
  ``λk ^s. MAX (s.peak_heap_length) (size_of_heap s + k)``

Definition add_space_def:
  add_space ^s k =
    s with <| space := k
            ; safe_for_space   := add_space_safe k s
            ; peak_heap_length := heap_peak k s |>
End

(* Args-aware variant: cost reflects op_args + non-arg locals as the
   GC-root set, matching wordSem's view at the op's inner Alloc.
   stack_to_vs already covers s.locals (which, when the dataLang
   evaluator hands the state to do_app, is the NARROW cut without args). *)
Definition size_of_heap_args_def:
  size_of_heap_args op_args ^s =
    let (n,_,_) = size_of s.limits (op_args ++ stack_to_vs ^s) ^s.refs LN in
      n
End

Overload add_space_safe_args =
  ``λk op_args ^s. s.safe_for_space
                  ∧ size_of_heap_args op_args s + k <= s.limits.heap_limit``

Overload heap_peak_args =
  ``λk op_args ^s. MAX (s.peak_heap_length) (size_of_heap_args op_args s + k)``

Definition consume_space_def:
  consume_space k ^s =
    if s.space < k then NONE else SOME (s with space := s.space - k)
End

(* Determines which operations are safe for space *)
Definition allowed_op_def:
  allowed_op op _ = (op <> closLang$Install /\ !t i. op <> MemOp (MutCons t i))
End

Definition v_to_list_def:
  (v_to_list (Block ts tag []) =
     if tag = nil_tag then SOME [] else NONE) ∧
  (v_to_list (Block ts tag [h;bt]) =
     if tag = cons_tag then
       (case v_to_list bt of
        | SOME t => SOME (h::t)
        | _ => NONE )
     else NONE) ∧
  (v_to_list _ = NONE)
End

Overload bignum_limit[local] =
  ``\i1 i2 s.
      let il = bignum_size s.limits.arch_64_bit i1 in
      let jl = bignum_size s.limits.arch_64_bit i2 in
        2 * il + 2 * jl``;

(* Gives an upper bound to the memory consuption of an operation *)
Definition space_consumed_def:
  (space_consumed ^s (BlockOp (ConsExtend tag)) (Block _ _ xs'::Number lower::Number len::Number tot::xs) =
   LENGTH (xs++TAKE (Num len) (DROP (Num lower) xs')) + 1
  ) /\
  (space_consumed s (MemOp (CopyWord T)) [src;off;Number len] =
    if len = 0 then 0 else Num len + 1) /\
  (space_consumed s (MemOp RefArray) [Number len; _] = Num len + 1) /\
  (space_consumed s (MemOp (RefByte _)) [Number len; _] = Num len DIV (arch_size s.limits DIV 8) + 2) /\
  (space_consumed s (MemOp (CopyByte T)) [_; _; Number len] =
    Num len DIV (arch_size s.limits DIV 8) + 2) /\
  (space_consumed s (BlockOp (FromList n)) [Number len;lv] = Num len + 1) /\
  (space_consumed s (IntOp Add) [Number i1; Number i2] =
    if small_num s.limits.arch_64_bit i1 /\
       small_num s.limits.arch_64_bit i2 /\
       small_num s.limits.arch_64_bit (i1 + i2)
    then 0 else bignum_limit i1 i2 s) /\
  (space_consumed s (IntOp Sub) [Number i1; Number i2] =
    if small_num s.limits.arch_64_bit i1 /\
       small_num s.limits.arch_64_bit i2 /\
       small_num s.limits.arch_64_bit (i1 - i2)
    then 0 else bignum_limit i1 i2 s) /\
  (space_consumed s (IntOp Mult) [Number i1; Number i2] =
    if small_num s.limits.arch_64_bit i1 /\ 0 <= i1 /\
       small_num s.limits.arch_64_bit i2 /\ 0 <= i2 /\
       small_num s.limits.arch_64_bit (i1 * i2)
    then 0 else bignum_limit i1 i2 s) /\
  (space_consumed s (IntOp Div) [Number i1; Number i2] =
    if small_num s.limits.arch_64_bit i1 /\ 0 <= i1 /\
       small_num s.limits.arch_64_bit i2 /\ 0 <= i2 /\
       small_num s.limits.arch_64_bit (i1 / i2)
    then 0 else bignum_limit i1 i2 s) /\
  (space_consumed s (IntOp Mod) [Number i1; Number i2] =
    if small_num s.limits.arch_64_bit i1 /\ 0 <= i1 /\
       small_num s.limits.arch_64_bit i2 /\ 0 <= i2 /\
       small_num s.limits.arch_64_bit (i1 % i2)
    then 0 else bignum_limit i1 i2 s) /\
  (space_consumed s (BlockOp ListAppend) [lv1; lv2] =
   case v_to_list lv1 of
    SOME l => SUC(LENGTH l) * 3
   | NONE => 0
  ) /\
  (space_consumed s (op:closLang$op) (vs:v list) = 0:num)
End

Definition vb_size_def:
  (vb_size (Block ts t ls) = 1 + t + SUM (MAP vb_size ls) + LENGTH ls) ∧
  (vb_size _ = 1n)
End

Definition vs_depth_def:
  (vs_depth (Block ts t ls) = vs_depth_list ls) ∧
  (vs_depth _ = 0) ∧
  (vs_depth_list [] = 0) ∧
  (vs_depth_list (x::xs) = MAX (1 + vs_depth x) (vs_depth_list xs))
End

Definition eq_code_stack_max_def:
  eq_code_stack_max n tsz =
  OPTION_MAP ($* n)
    (OPTION_MAP2 MAX
      (sptree$lookup Equal_location tsz)
      (OPTION_MAP2 MAX
        (lookup Equal1_location tsz)
        (OPTION_MAP2 MAX
          (lookup Compare_location tsz)
          (lookup Compare1_location tsz))))
End

Definition stack_consumed_def:
  (stack_consumed sfs lims (IntOp (Smallnum op)) vs =
    if allowed_op (IntOp (Smallnum op)) (LENGTH vs) then
      if op = SmallDiv \/ op = SmallMod
      then lookup SmallnumDivMod_location sfs else SOME 0
    else NONE) /\
  (stack_consumed sfs lims (MemOp (CopyWord _)) vs =
    OPTION_MAP2 MAX (sptree$lookup WordCopy_location sfs)
      (OPTION_MAP2 MAX (lookup WordCopyLoop_location sfs)
        (OPTION_MAP2 MAX (lookup WordCopyAdd_location sfs)
          (lookup WordCopySub_location sfs)))) /\
  (stack_consumed sfs lims (MemOp (CopyByte new)) vs =
    OPTION_MAP2 MAX
     (lookup (if new then ByteCopyNew_location else ByteCopy_location) sfs)
     (OPTION_MAP2 MAX
       (lookup ByteCopyAlign_location sfs)
       (OPTION_MAP2 MAX
         (lookup ByteCopyLoop_location sfs)
         (OPTION_MAP2 MAX
           (lookup ByteCopyAdd_location sfs)
           (if new then SOME 0 else lookup ByteCopySub_location sfs))))) /\
  (stack_consumed sfs lims (MemOp (RefByte _)) vs =
    OPTION_MAP2 MAX
     (lookup RefByte_location sfs)
     (lookup Replicate_location sfs)) /\
  (stack_consumed sfs lims (MemOp (RefArray)) vs =
    OPTION_MAP2 MAX
     (lookup RefArray_location sfs)
     (lookup Replicate_location sfs)) /\
  (stack_consumed sfs lims (MemOp (ScanByte neq)) vs =
    lookup (if neq then ScanNeq_location else ScanEq_location) sfs) /\
  (stack_consumed sfs lims (MemOp XorByte) vs =
    lookup XorLoop_location sfs) /\
  (stack_consumed sfs lims (MemOp (StringCmp test)) vs =
    if test = Equal then
      OPTION_MAP2 MAX (lookup WordsEq_location sfs)
        (lookup WordsEqLoop_location sfs)
    else lookup StringCmpLoop_location sfs) /\
  (stack_consumed sfs lims (IntOp IntEq) vs =
    OPTION_MAP2 MAX (lookup WordsEq_location sfs)
      (lookup WordsEqLoop_location sfs)) /\
  (stack_consumed sfs lims (BlockOp (ConsExtend _)) vs =
    lookup MemCopy_location sfs) /\
    (* MemCopy looks not always necessary. Could be refined for more precise bounds. *)
  (stack_consumed sfs lims (BlockOp (FromList _)) vs =
    OPTION_MAP2 MAX
     (lookup FromList_location sfs)
     (lookup FromList1_location sfs)) /\
  (stack_consumed sfs lims (BlockOp ListAppend) vs =
    OPTION_MAP2 MAX
     (lookup Append_location sfs)
     (OPTION_MAP2 MAX
       (lookup AppendLenLoop_location sfs)
       (lookup AppendMainLoop_location sfs))
  ) /\
  (stack_consumed sfs lims (IntOp Div) [Number n1; Number n2] =
    if small_num lims.arch_64_bit n1 /\ 0 <= n1 /\
       small_num lims.arch_64_bit n2 /\ 0 <= n2 /\
       small_num lims.arch_64_bit (n1 / n2)
    then
      lookup SmallnumDivMod_location sfs
    else
      OPTION_MAP2 MAX (lookup Div_location sfs)
        (max_depth sfs AnyArith_call_tree)) /\
  (stack_consumed sfs lims (IntOp Mod) [Number n1; Number n2] =
    if small_num lims.arch_64_bit n1 /\ 0 <= n1 /\
       small_num lims.arch_64_bit n2 /\ 0 <= n2 /\
       small_num lims.arch_64_bit (n1 % n2)
    then
      lookup SmallnumDivMod_location sfs
    else
      OPTION_MAP2 MAX (lookup Mod_location sfs)
        (max_depth sfs AnyArith_call_tree)) /\
  (stack_consumed sfs lims (IntOp Mult) [Number n1; Number n2] =
    if small_num lims.arch_64_bit n1 /\ 0 <= n1 /\
       small_num lims.arch_64_bit n2 /\ 0 <= n2 /\
       small_num lims.arch_64_bit (n1 * n2)
    then SOME 0 else
      OPTION_MAP2 MAX (lookup Mul_location sfs)
        (max_depth sfs AnyArith_call_tree)) /\
  (stack_consumed sfs lims (BlockOp Equal) [v1;v2] =
   (eq_code_stack_max (MIN (vs_depth v1 + 1) (vs_depth v2 + 1)) sfs)) /\
  (stack_consumed sfs lims (BlockOp PolyCompare) [v1;v2] =
   (eq_code_stack_max (MIN (vs_depth v1 + 1) (vs_depth v2 + 1)) sfs)) /\
  (stack_consumed sfs lims (IntOp Sub) [Number n1; Number n2] =
    if small_num lims.arch_64_bit n1 /\
       small_num lims.arch_64_bit n2 /\
       small_num lims.arch_64_bit (n1 - n2)
    then SOME 0 else
      OPTION_MAP2 MAX (lookup Sub_location sfs)
        (max_depth sfs AnyArith_call_tree)) /\
  (stack_consumed sfs lims (IntOp Add) [Number n1; Number n2] =
    if small_num lims.arch_64_bit n1 /\
       small_num lims.arch_64_bit n2 /\
       small_num lims.arch_64_bit (n1 + n2)
    then SOME 0 else
      OPTION_MAP2 MAX (lookup Add_location sfs)
        (max_depth sfs AnyArith_call_tree)) /\
  (stack_consumed sfs lims (IntOp LessEq) vs =
    (* This is a conservative estimate --- no calls happen for smallnums *)
    OPTION_MAP2 MAX
     (lookup Compare_location sfs)
     (lookup Compare1_location sfs)) /\
  (stack_consumed sfs lims (IntOp Less) vs =
    (* This is a conservative estimate --- no calls happen for smallnums *)
    OPTION_MAP2 MAX
     (lookup Compare_location sfs)
     (lookup Compare1_location sfs)) /\
  (* TODO: add more clauses as the need arises *)
  (stack_consumed sfs lims p vs =
     if allowed_op p (LENGTH vs) then SOME 0 else NONE)
End

Overload do_space_safe =
  ``λop vs ^s. if op_space_reset op
              then s.safe_for_space
                   ∧ no_thunks_in_refs s.refs
                   ∧ size_of_heap_args vs s
                       + space_consumed s op vs
                     <= s.limits.heap_limit
              else s.safe_for_space``;

Overload do_space_peak =
  ``λop vs ^s. if op_space_reset op
              then heap_peak_args (space_consumed s op vs) vs s
              else s.peak_heap_length``;

Definition do_space_def:
  do_space op vs ^s =
    if op_space_reset op
    then  SOME (s with <| space := 0
                        ; safe_for_space := do_space_safe op vs s
                        ; peak_heap_length := do_space_peak op vs s
                        |>)
    else if op_space_req op (LENGTH vs) = 0 then SOME s
         else consume_space (op_space_req op (LENGTH vs)) s
End

Definition size_of_stack_frame_def:
  size_of_stack_frame (Env n _)  = n
∧ size_of_stack_frame (Exc n _ _) = OPTION_MAP ($+ 3) n
End

Definition size_of_stack_def:
  size_of_stack = FOLDR (OPTION_MAP2 $+ o size_of_stack_frame) (SOME 1)
End

Definition do_stack_def:
  do_stack op vs ^s =
  let new_stack = OPTION_MAP2 $+ (stack_consumed s.stack_frame_sizes s.limits op vs)
                      (OPTION_MAP2 $+ (size_of_stack s.stack) s.locals_size)
  in
    s with <| safe_for_space := (s.safe_for_space
                                ∧ the F (OPTION_MAP ($> s.limits.stack_limit) new_stack))
              ; stack_max := OPTION_MAP2 MAX s.stack_max new_stack |>
End

Definition v_to_mlstring_def:
  v_to_mlstring refs lv =
    case lv of
    | RefPtr _ p =>
        (case lookup p refs of
         | SOME (ByteArray T bs) => SOME (bytes_to_mlstring bs)
         | _ => NONE)
    | _ => NONE
End

Definition v_to_words_def:
  v_to_words lv = some ns. v_to_list lv = SOME (MAP Word64 ns)
End

(* TODO: move this stuff *)
Definition isClos_def:
  isClos t1 l1 = (((t1 = closure_tag) \/ (t1 = partial_app_tag)) /\ l1 <> [])
End

Definition do_cmp_def[simp]:
  (do_cmp _ (CodePtr _) _ = Cmp_type_error) ∧
  (do_cmp _ _ (CodePtr _) = Cmp_type_error) ∧
  (do_cmp _ (Number n1) (Number n2) = Cmp_val (compare_int n1 n2)) ∧
  (do_cmp _ (Number _) _ = Cmp_type_error) ∧
  (do_cmp _ _ (Number _) = Cmp_type_error) ∧
  (do_cmp _ (Word64 w1) (Word64 w2) = Cmp_val (compare_int (&w2n w1) (&w2n w2))) ∧
  (do_cmp _ (Word64 _) _ = Cmp_type_error) ∧
  (do_cmp _ _ (Word64 _) = Cmp_type_error) ∧
  (do_cmp refs (RefPtr b1 n1) (RefPtr b2 n2) =
    if b1 ∧ b2 then
      (case (sptree$lookup n1 refs, sptree$lookup n2 refs) of
         (SOME (ByteArray T bs1), SOME (ByteArray T bs2)) =>
           compare_lit (StrLit (bytes_to_mlstring bs1)) (StrLit (bytes_to_mlstring bs2))
       | (SOME (ByteArray T bs1), _) => Cmp_type_error
       | (_, SOME (ByteArray T bs2)) => Cmp_type_error
       | _ => Cmp_val (if n1 = n2 then 0 else 1))
    else Cmp_type_error) ∧
  (do_cmp _ (RefPtr _ _) _ = Cmp_type_error) ∧
  (do_cmp _ _ (RefPtr _ _) = Cmp_type_error) ∧
  (do_cmp refs (Block _ t1 l1) (Block _ t2 l2) =
    if isClos t1 l1 ∨ isClos t2 l2 then
      if isClos t1 l1 ∧ isClos t2 l2 then Cmp_val 0 else Cmp_type_error
    else if t1 = t2 ∧ LENGTH l1 = LENGTH l2 then do_cmp_list refs l1 l2
    else if is_exn_tag t1 then Cmp_val 1
    else if t1 = t2 then Cmp_val (compare_int (&LENGTH l1) (&LENGTH l2))
    else if NULL l1 ∧ ¬NULL l2 then Cmp_val (-1)
    else if ¬NULL l1 ∧ NULL l2 then Cmp_val 1
    else Cmp_val (compare_int (&t1) (&t2))) ∧
  (do_cmp_list _ [] [] = Cmp_val 0) ∧
  (do_cmp_list _ [] (_::ys) = Cmp_val (-1)) ∧
  (do_cmp_list _ (_::xs) [] = Cmp_val 1) ∧
  (do_cmp_list refs (v1::vs1) (v2::vs2) =
    case do_cmp refs v1 v2 of
      Cmp_val n => if n = 0 then do_cmp_list refs vs1 vs2 else Cmp_val n
    | bad => bad)
End

Overload Error[local] =
  ``(Rerr(Rabort Rtype_error)):(dataSem$v#('c,'ffi) dataSem$state, dataSem$v raised)result``

Definition do_install_def:
  do_install vs ^s =
      (case vs of
       | [v1;v2;vl2] =>
           (case (v_to_mlstring s.refs v1, v_to_words v2) of
            | (SOME bytes, SOME data) =>
               if vl2 <> Number (& LENGTH data)
               then Rerr(Rabort Rtype_error) else
               let (cfg,progs) = s.compile_oracle 0 in
               let new_oracle = shift_seq 1 s.compile_oracle in
                 (case s.compile cfg progs, progs of
                  | SOME (bytes',data',cfg'), (k,_)::_ =>
                      if bytes = bytes' ∧ data = data' ∧ FST(new_oracle 0) = cfg' then
                        let s' =
                          s with <|
                             safe_for_space := F ;
                             code := union s.code (fromAList progs) ;
                             compile_oracle := new_oracle ;
                             ptr_eq_oracle := shift_seq 1 s.ptr_eq_oracle |>
                        in
                          Rval (CodePtr k, s')
                      else Rerr(Rabort Rtype_error)
                  | _ => Rerr(Rabort Rtype_error))
            | _ => Rerr(Rabort Rtype_error))
       | _ => Rerr(Rabort Rtype_error))
End

Definition list_to_v_def:
  list_to_v ts t [] = t ∧
  list_to_v ts t (h::l) = Block ts cons_tag [h; list_to_v (ts+1) t l]
End

Overload Block_nil = ``Block 0 nil_tag []``

Definition with_fresh_ts_def:
  with_fresh_ts ^s n f = case s.tstamps of
                           SOME ts => f ts (s with <| tstamps := SOME (ts + n) |>)
                         | NONE    => f 0 s
End

Definition lim_safe_part_def[simp]:
  (lim_safe_part lims (Con tag xs) ⇔ if xs = [] /\ ~is_exn_tag tag
                             then tag < 2 ** (arch_size lims) DIV 16
                             else
                               LENGTH xs < 2 ** lims.length_limit /\
                               LENGTH xs < 2 ** (arch_size lims - 4) /\
                               4 * tag < 2 ** (arch_size lims) DIV 16 /\
                               4 * tag < 2 ** (arch_size lims - lims.length_limit - 2)) ∧
  (lim_safe_part lims (Int i) ⇔
     (if small_num lims.arch_64_bit i
      then T else
        let il = bignum_size lims.arch_64_bit i in
          il <= 2 ** lims.length_limit)) ∧
  (lim_safe_part lims (Str s) ⇔
     (let i = strlen s in
        i DIV (arch_size lims DIV 8) < 2 ** (arch_size lims) DIV arch_size lims /\
        i DIV (arch_size lims DIV 8) + 1 < 2 ** lims.length_limit /\
        small_num lims.arch_64_bit (& i))) ∧
  (lim_safe_part lims (W64 w) ⇔ 1 < lims.length_limit)
End

Definition lim_safe_def[simp]:
  (lim_safe lims (BlockOp (Cons tag)) xs =
    if xs = [] /\ ~is_exn_tag tag
    then tag < 2 ** (arch_size lims) DIV 16
    else
      LENGTH xs < 2 ** lims.length_limit /\
      LENGTH xs < 2 ** (arch_size lims - 4) /\
      4 * tag < 2 ** (arch_size lims) DIV 16 /\
      4 * tag < 2 ** (arch_size lims - lims.length_limit - 2)
      )
∧ (lim_safe lims (MemOp (MutCons tag i)) xs =
      (LENGTH xs < 2 ** lims.length_limit /\
       LENGTH xs < 2 ** (arch_size lims - 4) /\
       4 * tag < 2 ** (arch_size lims) DIV 16 /\
       4 * tag < 2 ** (arch_size lims - lims.length_limit - 2)))
∧ (lim_safe lims (BlockOp (FromList tag)) xs =
   (case xs of
    | [len;lv] =>
      (case v_to_list lv of
      | SOME n  =>
          if len = Number (& (LENGTH n))
          then small_num lims.arch_64_bit (&(LENGTH n)) /\
               LENGTH n < 2 ** lims.length_limit /\
               LENGTH n < arch_size lims DIV 16 /\
               4 * tag < 2 ** (arch_size lims - lims.length_limit - 2) /\
               4 * tag < 2 ** (arch_size lims) DIV 16
          else T
      | _ => T)
    | _ => T))
∧ (lim_safe lims (BlockOp ListAppend) [x1;x2] =
   (case (v_to_list x1, v_to_list x2) of
    | (SOME xs, SOME ys) =>
        1 < lims.length_limit /\
        3 * (SUC (LENGTH xs)) < 2 ** (arch_size lims) DIV 8
    | _ => T))
∧ (lim_safe lims (BlockOp (ConsExtend tag)) (Block _ _ xs'::Number lower::Number len::Number tot::xs) =
        if lower < 0 ∨ len < 0 ∨ lower + len > &LENGTH xs' ∨
           tot = 0 ∨ tot ≠ &LENGTH xs + len then T
        else LENGTH (xs++TAKE (Num len) (DROP (Num lower) xs')) < 2 ** lims.length_limit /\
             LENGTH (xs++TAKE (Num len) (DROP (Num lower) xs')) < 2 ** (arch_size lims) DIV 16 /\
             4 * tag < 2 ** (arch_size lims) DIV 16 /\
             4 * tag < 2 ** (arch_size lims - lims.length_limit - 2))
∧ (lim_safe lims (IntOp Add) [Number i1; Number i2] =
   (if small_num lims.arch_64_bit i1 /\
       small_num lims.arch_64_bit i2 /\
       small_num lims.arch_64_bit (i1 + i2)
    then T else
      let il = bignum_size lims.arch_64_bit i1 in
      let jl = bignum_size lims.arch_64_bit i2 in
        il + jl <= 2 ** lims.length_limit)
  )
∧ (lim_safe lims (IntOp Sub) [Number i1; Number i2] =
   (if small_num lims.arch_64_bit i1 /\
       small_num lims.arch_64_bit i2 /\
       small_num lims.arch_64_bit (i1 - i2)
    then T else
      let il = bignum_size lims.arch_64_bit i1 in
      let jl = bignum_size lims.arch_64_bit i2 in
        il + jl <= 2 ** lims.length_limit)
  )
∧ (lim_safe lims (IntOp Mult) [Number i1; Number i2] =
   (if small_num lims.arch_64_bit i1 /\ 0 <= i1 /\
       small_num lims.arch_64_bit i2 /\ 0 <= i2 /\
       small_num lims.arch_64_bit (i1 * i2)
    then T else
      let il = bignum_size lims.arch_64_bit i1 in
      let jl = bignum_size lims.arch_64_bit i2 in
        il + jl <= 2 ** lims.length_limit)
  )
∧ (lim_safe lims (IntOp Div) [Number i1; Number i2] =
   (if small_num lims.arch_64_bit i1 /\ 0 <= i1 /\
       small_num lims.arch_64_bit i2 /\ 0 <= i2 /\
       small_num lims.arch_64_bit (i1 / i2)
    then T else
      let il = bignum_size lims.arch_64_bit i1 in
      let jl = bignum_size lims.arch_64_bit i2 in
        il + jl <= 2 ** lims.length_limit)
  )
∧ (lim_safe lims (IntOp Mod) [Number i1; Number i2] =
   (if small_num lims.arch_64_bit i1 /\ 0 <= i1 /\
       small_num lims.arch_64_bit i2 /\ 0 <= i2 /\
       small_num lims.arch_64_bit (i1 % i2)
    then T else
      let il = bignum_size lims.arch_64_bit i1 in
      let jl = bignum_size lims.arch_64_bit i2 in
        il + jl <= 2 ** lims.length_limit)
  )
∧ (lim_safe lims (MemOp (CopyWord T)) [src;off;Number len] =
   (len = 0 ∨
    (0 ≤ len ∧ Num len < 2 ** (arch_size lims) DIV 16 ∧
     Num len < 2 ** lims.length_limit)))
∧ (lim_safe lims (MemOp RefArray) [Number i; v] =
   (0 <= i /\
    Num i < 2 ** (arch_size lims) DIV 16 /\
    Num i < 2 ** lims.length_limit)
  )
∧ (lim_safe lims (MemOp (RefByte _)) (Number i::xs) =
   (0 <= i /\
    Num i DIV (arch_size lims DIV 8) < 2 ** (arch_size lims) DIV arch_size lims /\
    Num i DIV (arch_size lims DIV 8) + 1 < 2 ** lims.length_limit /\
    small_num lims.arch_64_bit i)
  )
∧ (lim_safe lims (MemOp (CopyByte T)) [_; _; Number i] =
   (0 <= i /\
    Num i DIV (arch_size lims DIV 8) < 2 ** (arch_size lims) DIV arch_size lims /\
    Num i DIV (arch_size lims DIV 8) + 1 < 2 ** lims.length_limit /\
    small_num lims.arch_64_bit i)
  )
∧ (lim_safe lims (MemOp Ref) xs =
   (LENGTH xs < 2 ** lims.length_limit /\
    LENGTH xs < 2 ** arch_size lims DIV 16)
  )
∧ (lim_safe lims (BlockOp (Build parts)) _ =
   EVERY (lim_safe_part lims) parts
  )
∧ (lim_safe lims (WordOp WordToInt) _ =
   (1 < lims.length_limit)
  )
∧ (lim_safe lims (WordOp WordFromInt) _ =
   (1 < lims.length_limit)
  )
∧ (lim_safe lims (WordOp (WordOpw W64 _)) _ =
   (1 < lims.length_limit)
  )
∧ (lim_safe lims (WordOp (WordShift W64 _ _)) _ =
   (1 < lims.length_limit)
  )
∧ (lim_safe lims (WordOp (WordShiftVar W64 _)) _ =
   (1 < lims.length_limit)
  )
∧ (lim_safe lims (WordOp (WordFromWord _)) _ =
   (1 < lims.length_limit)
  )
∧ (lim_safe lims (WordOp (FP_cmp _)) _ =
   lims.has_fp_ops
  )
∧ (lim_safe lims (WordOp (FP_uop _)) _ =
   (lims.has_fp_ops /\ (lims.arch_64_bit \/ 1 < lims.length_limit))
  )
∧ (lim_safe lims (WordOp (FP_bop _)) _ =
   (lims.has_fp_ops /\ (lims.arch_64_bit \/ 1 < lims.length_limit))
  )
∧ (lim_safe lims (WordOp (FP_top _)) _ =
   (lims.has_fp_ops /\ lims.has_fp_tops /\ (lims.arch_64_bit \/ 1 < lims.length_limit))
  )
∧ (lim_safe lims (IntOp IntAnd) _ = F)
∧ (lim_safe lims (IntOp IntOr) _ = F)
∧ (lim_safe lims (IntOp IntXor) _ = F)
∧ (lim_safe lims (IntOp IntShift) _ = F)
∧ (lim_safe lims _ _ = T)
End

Definition do_lim_safe[simp]:
  do_lim_safe ^s op vs =
  s with safe_for_space := (lim_safe s.limits op vs
                            ∧ s.safe_for_space)
End

Definition check_lim_def:
  check_lim ^s n =
     s with safe_for_space := (n < 2 ** s.limits.length_limit ∧
                               s.safe_for_space)
End

Definition do_part_def:
  do_part m (Int i) s ts = (Number i, s, ts) ∧
  do_part m (W64 w) s ts = (Word64 w, s, ts) ∧
  do_part m (Con t ns) s ts =
    (if ns = [] then (Block 0 t [],s,ts)
                else case ts of
                     | NONE => (Block 0 t (MAP m ns),s,ts)
                     | SOME n => (Block n t (MAP m ns),s,SOME (n+1:num))) ∧
  do_part m (Str t) s ts =
    let ptr = (LEAST ptr. ¬(ptr IN domain s)) in
    let bytes = MAP (n2w o ORD) (mlstring$explode t) in
      (RefPtr T ptr, insert ptr (ByteArray T bytes) s, ts)
End

Definition do_build_def:
  do_build m i [] s ts = (m (i-1), s, ts) ∧
  do_build m i (p::rest) s ts =
    let (x,s1,ts1) = do_part m p s ts in
      do_build ((i =+ x) m) (i+1) rest s1 ts1
End

Definition do_build_const_def:
  do_build_const xs s ts = do_build (λx. Number 0) 0 xs s ts
End

(* a list also bounds indices up to three times its length *)
Definition smallnum_witness_length_def:
  smallnum_witness_length refs (Block ts tag xs) =
    (if tag = 0 then
       SOME (MAX (256 * LENGTH xs)
                 (case v_to_list (Block ts tag xs) of
                  | SOME vs => 3 * LENGTH vs
                  | NONE => 0))
     else NONE) /\
  smallnum_witness_length refs (RefPtr _ ptr) =
    (case lookup ptr refs of
       SOME (ValueArray xs) => SOME (256 * LENGTH xs)
     | SOME (ByteArray _ xs) => SOME (32 * LENGTH xs)
     | _ => NONE) /\
  smallnum_witness_length refs v = NONE
End

Definition do_int_app_def:
  do_int_app (Const n) [] =
    (if small_enough_int n then SOME (Number n)
    else NONE) /\
  do_int_app (Add) [Number n1;Number n2] = SOME (Number (n1 + n2)) /\
  do_int_app (Sub) [Number n1;Number n2] = SOME (Number (n1 - n2)) /\
  do_int_app (Mult) [Number n1;Number n2] = SOME (Number (n1 * n2)) /\
  do_int_app (Div) [Number n1;Number n2] =
      (if n2 = 0 then NONE else SOME (Number (n1 / n2))) /\
  do_int_app (Mod) [Number n1;Number n2] =
      (if n2 = 0 then NONE else SOME (Number (n1 % n2))) /\
  do_int_app (Less) [Number n1;Number n2] = SOME (Boolv (n1 < n2)) /\
  do_int_app (LessEq) [Number n1;Number n2] = SOME (Boolv (n1 <= n2)) /\
  do_int_app (Greater) [Number n1;Number n2] = SOME (Boolv (n1 > n2)) /\
  do_int_app (GreaterEq) [Number n1;Number n2] = SOME (Boolv (n1 >= n2)) /\
  do_int_app (IntEq) [Number n1;Number n2] = SOME (Boolv (n1 = n2)) /\
  do_int_app IntAnd [Number n1;Number n2] = SOME (Number (int_and n1 n2)) /\
  do_int_app IntOr [Number n1;Number n2] = SOME (Number (int_or n1 n2)) /\
  do_int_app IntXor [Number n1;Number n2] = SOME (Number (int_xor n1 n2)) /\
  do_int_app IntShift [Number n1;Number n2] = SOME (Number (int_shift n1 n2)) /\
  do_int_app (SmallLsl k) [Number n] =
    (if semanticPrimitives$index_in_bounds NONE n /\
        semanticPrimitives$index_in_bounds NONE (n * 2 ** k)
     then SOME (Number (n * 2 ** k)) else NONE) /\
  do_int_app (SmallAsr k) [Number n] =
    (if semanticPrimitives$index_in_bounds NONE n /\
        semanticPrimitives$index_in_bounds NONE (n / 2 ** k)
     then SOME (Number (n / 2 ** k)) else NONE) /\
  do_int_app (op:closLang$int_op) (vs:dataSem$v list) = NONE
End

Definition do_word_app_def:
  (do_word_app (WordOpw W8 opw) [Number n1; Number n2] =
       (case some (w1:word8,w2:word8). n1 = &(w2n w1) ∧ n2 = &(w2n w2) of
        | NONE => NONE
        | SOME (w1,w2) => SOME (Number &(w2n (opw_lookup opw w1 w2))))) /\
  do_word_app (WordOpw W64 opw) [Word64 w1; Word64 w2] =
        SOME (Word64 (opw_lookup opw w1 w2)) /\
  do_word_app (WordTest W8 test) [Number n1; Number n2] =
       (if 0 ≤ n1 ∧ n1 < 256 ∧ 0 ≤ n2 ∧ n2 < 256 then
          (case test of
           | Equal       => SOME (Boolv (n1 = n2))
           | Compare Lt  => SOME (Boolv (n1 < n2))
           | Compare Leq => SOME (Boolv (n1 <= n2))
           | _           => NONE)
        else NONE) /\
  do_word_app (WordTest W64 Equal) [Word64 w1; Word64 w2] =
       SOME (Boolv (w1 = w2)) /\
  do_word_app (WordShift W8 sh n) [Number i] =
       (case some (w:word8). i = &(w2n w) of
        | NONE => NONE
        | SOME w => SOME (Number &(w2n (shift_lookup sh w n)))) /\
  do_word_app (WordShift W64 sh n) [Word64 w] =
       SOME (Word64 (shift_lookup sh w n)) /\
  do_word_app (WordShiftVar W8 sh) [Number i; Number n] =
       (case some (w:word8,count:word8). i = &(w2n w) /\ n = &(w2n count) of
        | NONE => NONE
        | SOME (w,count) => SOME (Number &(w2n (shift_lookup sh w (w2n count))))) /\
  do_word_app (WordShiftVar W64 sh) [Word64 w; Word64 count] =
       SOME (Word64 (shift_lookup sh w (w2n count))) /\
  do_word_app (WordFromInt) [Number i] =
       SOME (Word64 (i2w i)) /\
  do_word_app WordToInt [Word64 w] =
       SOME (Number (&(w2n w))) /\
  do_word_app (WordFromWord T) [Word64 w] =
       SOME (Number (&(w2n ((w2w:word64->word8) w)))) /\
  do_word_app (WordFromWord F) [Number n] =
       (case some (w:word8). n = &(w2n w) of
        | NONE => NONE
        | SOME w => SOME (Word64 (w2w w))) /\
  do_word_app (FP_top t_op) ws =
        (case ws of
         | [Word64 w1; Word64 w2; Word64 w3] =>
             (SOME (Word64 (fp_top_comp t_op w1 w2 w3)))
         | _ => NONE) /\
  do_word_app (FP_bop bop) ws =
        (case ws of
         | [Word64 w1; Word64 w2] => (SOME (Word64 (fp_bop_comp bop w1 w2)))
         | _ => NONE) /\
  do_word_app (FP_uop uop) ws =
        (case ws of
         | [Word64 w] => (SOME (Word64 (fp_uop_comp uop w)))
         | _ => NONE) /\
  do_word_app (FP_cmp cmp) ws =
        (case ws of
         | [Word64 w1; Word64 w2] => (SOME (Boolv (fp_cmp_comp cmp w1 w2)))
         | _ => NONE) /\
  do_word_app (op:closLang$word_op) (vs:dataSem$v list) = NONE
End

Definition dest_Boolv_def:
  dest_Boolv (Block _ tag xs) =
    (if xs = [] ∧ tag < 2 then SOME (tag = 1) else NONE) ∧
  dest_Boolv _ = NONE
End

Datatype:
  dest_thunk_ret
    = BadRef
    | NotThunk
    | IsThunk thunk_mode v
End

Definition dest_thunk_def:
  dest_thunk (RefPtr b ptr) refs =
    (case lookup ptr refs of
     | NONE => BadRef
     | SOME (Thunk Evaluated v) =>
         if b then BadRef else IsThunk Evaluated v
     | SOME (Thunk NotEvaluated v) =>
         if b then BadRef else IsThunk NotEvaluated v
     | SOME _ => NotThunk) ∧
  dest_thunk v refs = NotThunk
End

Definition bad_thunk_update_def:
  bad_thunk_update m v refs ⇔
    m = Evaluated ∧ dest_thunk v refs ≠ NotThunk
End

(* mirrors bviSem$finalise_cons, but threads the timestamp counter so that
   each block produced by the finalisation gets a fresh time stamp *)
Definition finalise_cons_def:
  (finalise_cons (RefPtr b ptr) refs ts =
    case lookup ptr refs of
    | SOME (MutBlock tag finalised l c r) =>
        if ~finalised then
          (case finalise_cons c (delete ptr refs) ts of
           | SOME (c',refs',ts') =>
               SOME (Block (case ts' of NONE => 0 | SOME n => n) tag (l ++ [c'] ++ r),
                     insert ptr (MutBlock tag T l c r) refs',
                     OPTION_MAP SUC ts')
           | NONE => NONE)
        else NONE
    | SOME res => SOME (RefPtr b ptr,refs,ts)
    | NONE => NONE) ∧
  (finalise_cons v refs ts = SOME (v,refs,ts))
Termination
  WF_REL_TAC ‘measure (sptree$size o FST o SND)’
  \\ rw [] \\ imp_res_tac miscTheory.lookup_zero
  \\ fs [sptreeTheory.size_delete]
End

Definition do_app_aux_def:
  do_app_aux op ^vs ^s =
    case (op,vs) of
    (* bvi part *)
    | (Label l,xs) =>
        (case xs of
         | [] => if l IN domain s.code then
                   Rval (CodePtr l, s)
                 else Error
         | _ => Error)
    | (GlobOp GlobalsPtr,xs) =>
        (case xs of
         | [] => (case s.global of
                  | SOME p => Rval (RefPtr T p, s)
                  | NONE => Error)
         | _ => Error)
    | (GlobOp (Global n),xs) =>
        (case xs of
         | [] => (case s.global of
                  | SOME ptr =>
                      (case sptree$lookup ptr s.refs of
                       | SOME (ValueArray xs) =>
                           (if n < LENGTH xs
                            then Rval (EL n xs, s)
                            else Error)
                       | _ => Error)
                  | NONE => Error)
         | _ => Error)
    | (GlobOp (SetGlobal n),xs) =>
        (case xs of
         | [x] => (case s.global of
                   | SOME ptr =>
                       (case lookup ptr s.refs of
                        | SOME (ValueArray xs) =>
                            (if n < LENGTH xs
                             then Rval (Unit, s with refs := insert ptr
                                          (ValueArray (LUPDATE x n xs)) s.refs)
                             else Error)
                        | _ => Error)
                   | NONE => Error)
         | _ => Error)
    | (GlobOp (SetGlobalsPtr),xs) =>
        (case xs of
         | [RefPtr T p] => Rval (Unit, s with global := SOME p)
         | _ => Error)
    | (BlockOp (FromList n), xs) =>
        (case xs of
         | [len;lv] =>
            (case v_to_list lv of
             | SOME [] => if len = Number 0
                          then Rval (Block 0 n [],s)
                          else Error
             | SOME vs => if len = Number (& (LENGTH vs))
                          then with_fresh_ts s 1
                            (λts s'. Rval (Block ts n vs,
                                          check_lim (s') (LENGTH vs)))
                          else Error
             | _ => Error)
         | _ => Error)
    | (MemOp (RefByte f), xs) =>
        (case xs of
          | [Number i; Number b] =>
            if 0 ≤ i ∧ (∃w:word8. b = & (w2n w)) then
              let ptr = (LEAST ptr. ¬(ptr IN domain s.refs)) in
                Rval (RefPtr T ptr, s with <|refs := insert ptr
                  (ByteArray f (REPLICATE (Num i) (i2w b))) s.refs|>)
            else Rerr (Rabort Rtype_error)
          | _ => Rerr (Rabort Rtype_error))
    | (GlobOp AllocGlobal, _)  => Rerr (Rabort Rtype_error)
    | (MemOp FromListByte, _)  => Rerr (Rabort Rtype_error)
    | (MemOp ConcatByteVec, _) => Rerr (Rabort Rtype_error)
    (* bvl part *)
    | (BlockOp (Build parts),[]) =>
        (case do_build_const parts s.refs s.tstamps of
         | (v,s1,ts1) => Rval (v,s with <| refs := s1 ; tstamps := ts1 |>))
    | (BlockOp (Cons tag),xs) => (if xs = []
                        then Rval (Block 0 tag [],s)
                        else with_fresh_ts s 1
                               (λts s'. Rval (Block ts tag xs,
                                              check_lim s' (LENGTH xs))))
    | (BlockOp (ConsExtend tag),Block x y xs'::Number lower::Number len::Number tot::xs) =>
        if lower < 0 ∨ len < 0 ∨ lower + len > &LENGTH xs' ∨
           tot = 0 ∨ tot ≠ &LENGTH xs + len then
          Error
        else with_fresh_ts s 1
                           (λts s'.
                                    let l = (xs++TAKE (Num len) (DROP (Num lower) xs'))
                                    in Rval (Block ts tag l,
                                             check_lim s' (LENGTH l)))
    | (BlockOp (ConsExtend tag),_) => Error
    | (MemOp El,[Block _ tag xs; Number i]) =>
        if 0 ≤ i ∧ Num i < LENGTH xs then Rval (EL (Num i) xs, s) else Error
    | (MemOp El,[RefPtr _ ptr; Number i]) =>
        (case lookup ptr s.refs of
         | SOME (ValueArray xs) =>
            (if 0 <= i /\ i < & (LENGTH xs)
             then Rval (EL (Num i) xs, s)
             else Error)
         | _ => Error)
    | (BlockOp (ElemAt n),[Block _ tag xs]) =>
        if n < LENGTH xs then Rval (EL n xs, s) else Error
    | (BlockOp (ElemAt n),[RefPtr _ ptr]) =>
        (case lookup ptr s.refs of
         | SOME (ValueArray xs) =>
            (if n < LENGTH xs
             then Rval (EL n xs, s)
             else Error)
         | _ => Error)
    | (BlockOp (BoolTest test),[v1;v2]) =>
        (case (dest_Boolv v1, dest_Boolv v2) of
         | (SOME b1, SOME b2) => Rval (Boolv (b1 = b2), s)
         | _ => Error)
    | (BlockOp BoolNot,[v1]) =>
        (case dest_Boolv v1 of
         | SOME b1 => Rval (Boolv (~b1), s)
         | _ => Error)
    | (BlockOp ListAppend,[x1;x2]) =>
        (case (v_to_list x1, v_to_list x2) of
         | (SOME xs, SOME ys) =>
             with_fresh_ts ^s (LENGTH xs)
             (λts s'. Rval (list_to_v ts x2 xs,
                           check_lim (s') 2))
         | _ => Error)
    | (BlockOp LengthBlock,[Block _ tag xs]) =>
        Rval (Number (&LENGTH xs), s)
    | (MemOp Length,[RefPtr _ ptr]) =>
        (case lookup ptr s.refs of
          | SOME (ValueArray xs) =>
              Rval (Number (&LENGTH xs), s)
          | _ => Error)
    | (MemOp LengthByte,[RefPtr _ ptr]) =>
        (case lookup ptr s.refs of
          | SOME (ByteArray _ xs) =>
              Rval (Number (&LENGTH xs), s)
          | _ => Error)
    | (MemOp RefArray,[Number i;v]) =>
        if 0 ≤ i then
          let ptr = (LEAST ptr. ¬(ptr IN domain s.refs)) in
            Rval (RefPtr T ptr,
                  s with <|refs := insert ptr
                                          (ValueArray (REPLICATE (Num i) v)) s.refs|>)
         else Error
    | (MemOp (ScanByte neq),[Number start; Number end; Number b; RefPtr _ ptr]) =>
        (case lookup ptr s.refs of
         | SOME (ByteArray _ ws) =>
             if 0 ≤ start ∧ start ≤ &LENGTH ws ∧ 0 ≤ end ∧ end ≤ &LENGTH ws ∧
                0 ≤ b ∧ b < 256 then
               Rval (Number (&(if Num end ≤ Num start then Num end else Num start +
                 LENGTH (FST (SPLITP (\w. (w = i2w b) ⇔ ¬neq)
                   (DROP (Num start) (TAKE (Num end) ws)))))),s)
             else Error
         | _ => Error)
    | (MemOp DerefByte,[RefPtr _ ptr; Number i]) =>
        (case lookup ptr s.refs of
         | SOME (ByteArray _ ws) =>
            (if 0 ≤ i ∧ i < &LENGTH ws
             then Rval (Number (& (w2n (EL (Num i) ws))),s)
             else Error)
         | _ => Error)
    | (MemOp DerefBit,[RefPtr _ ptr; Number i]) =>
        (case lookup ptr s.refs of
         | SOME (ByteArray _ ws) =>
            (if 0 ≤ i ∧ i < 8 * &LENGTH ws
             then Rval (Block 0 (multiword$b2n ((EL (Num i DIV 8) ws) ' (Num i MOD 8))) [],s)
             else Error)
         | _ => Error)
    | (MemOp UpdateByte,[RefPtr _ ptr; Number i; Number b]) =>
        (case lookup ptr s.refs of
         | SOME (ByteArray f bs) =>
            (if 0 ≤ i ∧ i < &LENGTH bs ∧ (∃w:word8. b = & (w2n w))
             then
               Rval (Unit, s with refs := insert ptr
                 (ByteArray f (LUPDATE (i2w b) (Num i) bs)) s.refs)
             else Error)
         | _ => Error)
    | (MemOp UpdateBit,[RefPtr _ ptr; Number i; v]) =>
        (case (lookup ptr s.refs, dest_Boolv v) of
         | (SOME (ByteArray f bs), SOME b) =>
            (if 0 ≤ i ∧ i < 8 * &LENGTH bs
             then
               Rval (Unit, s with refs := insert ptr
                 (ByteArray f (LUPDATE (((Num i MOD 8) :+ b) (EL (Num i DIV 8) bs))
                                       (Num i DIV 8) bs)) s.refs)
             else Error)
         | _ => Error)
    | (MemOp XorByte,[RefPtr _ dst; RefPtr _ src]) =>
        (case (lookup src s.refs, lookup dst s.refs) of
         | (SOME (ByteArray _ ws),SOME (ByteArray f ds)) =>
           (case xor_bytes ws ds of
            | SOME ds1 => Rval (Unit, s with refs := insert dst (ByteArray f ds1) s.refs)
            | NONE => Error)
         | _ => Error)
    | (MemOp (StringCmp test),[RefPtr _ s1; RefPtr _ s2]) =>
        (case (lookup s1 s.refs, lookup s2 s.refs) of
         | (SOME (ByteArray f1 ws1),SOME (ByteArray f2 ws2)) =>
             if test = Equal ∧ ¬(f1 ∧ f2) then Error else
             (let s1 = implode (MAP (CHR o w2n) ws1) in
              let s2 = implode (MAP (CHR o w2n) ws2) in
                Rval (Boolv (backendProps$str_test test s1 s2), s))
         | _ => Error)
    | (MemOp (CopyByte T),[RefPtr _ src; Number srcoff; Number len]) =>
        (case lookup src s.refs of
         | SOME (ByteArray _ ws) =>
           (case copy_array (ws,srcoff) len NONE of
            | SOME ds =>
              let ptr = (LEAST ptr. ~(ptr IN domain s.refs)) in
                Rval (RefPtr T ptr, s with refs := insert ptr (ByteArray T ds) s.refs)
            | NONE => Error)
         | _ => Error)
    | (MemOp (CopyWord F),[Block ts tag ws; Number srcoff; Number len; RefPtr _ dst; Number dstoff]) =>
        (case lookup dst s.refs of
         | SOME (ValueArray ds) =>
           (case copy_array (ws,srcoff) len (SOME(ds,dstoff)) of
            | SOME ds => Rval (Unit, s with refs := insert dst (ValueArray ds) s.refs)
            | NONE => Error)
         | _ => Error)
    | (MemOp (CopyWord F),[RefPtr _ src; Number srcoff; Number len; RefPtr _ dst; Number dstoff]) =>
        (case (lookup src s.refs, lookup dst s.refs) of
         | (SOME (ValueArray ws), SOME (ValueArray ds)) =>
           (case copy_array (ws,srcoff) len (SOME(ds,dstoff)) of
            | SOME ds => Rval (Unit, s with refs := insert dst (ValueArray ds) s.refs)
            | NONE => Error)
         | _ => Error)
    | (MemOp (CopyWord T),[Block ts tag ws; Number srcoff; Number len]) =>
        (case copy_array (ws,srcoff) len NONE of
         | SOME ds => if ds = [] then Rval (Block 0 0 [],s) else
             with_fresh_ts s 1 (λts next. Rval (Block ts 0 ds,next))
         | NONE => Error)
    | (MemOp (CopyWord T),[RefPtr _ src; Number srcoff; Number len]) =>
        (case lookup src s.refs of
         | SOME (ValueArray ws) =>
           (case copy_array (ws,srcoff) len NONE of
            | SOME ds => if ds = [] then Rval (Block 0 0 [],s) else
             with_fresh_ts s 1 (λts next. Rval (Block ts 0 ds,next))
            | NONE => Error)
         | _ => Error)
    | (MemOp (CopyByte F),[RefPtr _ src; Number srcoff; Number len; RefPtr _ dst; Number dstoff]) =>
        (case (lookup src s.refs, lookup dst s.refs) of
         | (SOME (ByteArray _ ws), SOME (ByteArray fl ds)) =>
           (case copy_array (ws,srcoff) len (SOME(ds,dstoff)) of
                              (* no time-stamp *)
            | SOME ds => Rval (Unit, s with refs := insert dst (ByteArray fl ds) s.refs)
            | NONE => Error)
         | _ => Error)
    | (BlockOp (TagEq n),[Block _ tag xs]) =>
        Rval (Boolv (tag = n), s)
    | (BlockOp (LenEq l),[Block _ tag xs]) =>
        Rval (Boolv (LENGTH xs = l),s)
    | (BlockOp (TagLenEq n l),[Block _ tag xs]) =>
        Rval (Boolv (tag = n ∧ LENGTH xs = l),s)
    | (BlockOp (EqualConst p),[x1]) =>
        (case p of
         | Int i => (case x1 of Number j => Rval (Boolv (i = j), s) | _ => Error)
         | W64 i => (case x1 of Word64 j => Rval (Boolv (i = j), s) | _ => Error)
         | Str i => (case x1 of RefPtr _ p =>
                       (case lookup p s.refs of SOME (ByteArray T j) =>
                          Rval (Boolv (j = MAP (n2w ∘ ORD) (explode i)), s)
                        | _ => Error)
                     | _ => Error)
         | _ => Error)
    | (BlockOp PolyCompare,[x1;x2]) =>
        (case do_cmp s.refs x1 x2 of
         | Cmp_val n => Rval (Number n, s)
         | _ => Error)
    | (BlockOp Equal,[x1;x2]) =>
        (case do_cmp s.refs x1 x2 of
         | Cmp_val n => Rval (Boolv (n = 0), s)
         | _ => Error)
    | (BlockOp PtrEqual,[x1;x2]) =>
        (case do_cmp s.refs x1 x2 of
         | Cmp_val n =>
             Rval (Boolv (n = 0 ∧ s.ptr_eq_oracle 0 0),
                   s with ptr_eq_oracle :=
                     (0 =+ shift_seq 1 (s.ptr_eq_oracle 0)) s.ptr_eq_oracle)
         | _ => Error)
    | (MemOp Ref,xs) =>
        let ptr = (LEAST ptr. ~(ptr IN domain s.refs)) in
          Rval (RefPtr T ptr, s with <| refs := insert ptr (ValueArray xs) s.refs|>)
    | (MemOp Update,[RefPtr _ ptr; Number i; x]) =>
        (case lookup ptr s.refs of
         | SOME (ValueArray xs) =>
            (if 0 <= i /\ i < & (LENGTH xs)
             then Rval (Unit, s with refs := insert ptr
                              (ValueArray (LUPDATE x (Num i) xs)) s.refs)
             else Error)
         | _ => Error)
    | (MemOp (MutCons tag i),xs) =>
        (let ptr = (LEAST ptr. ~(ptr IN domain s.refs)) in
           if i >= LENGTH xs then Error else
             let l = TAKE i xs in
             let c = EL i xs in
             let r = DROP (i+1) xs in
               Rval (RefPtr F ptr,
                     s with refs := insert ptr (MutBlock tag F l c r) s.refs))
    | (MemOp UpdateCons,[RefPtr _ ptr; Number i; x]) =>
        (case lookup ptr s.refs of
         | SOME (MutBlock tag finalised l c r) =>
             if i <> & LENGTH l \/ finalised then Error else
               Rval (Unit, s with refs := insert ptr (MutBlock tag F l x r) s.refs)
         | _ => Error)
    | (MemOp FinaliseCons,[x]) =>
        (case finalise_cons x s.refs s.tstamps of
         | SOME (v,refs',ts') =>
             Rval (v, s with <| refs := refs' ; tstamps := ts' |>)
         | NONE => Error)
    | (IntOp (Smallnum smallop), [Number i; Number j]) =>
        (case backendProps$arch_smallnum_app s.arch_width smallop i j of
         | NONE => Error
         | SOME (INL n) => Rval (Number n,s)
         | SOME (INR b) => Rval (Boolv b,s))
    | (IntOp (Smallnum smallop), [Number i; Number j; witness]) =>
        (case smallnum_witness_length s.refs witness of
           NONE => Error
         | SOME len =>
             case backendProps$bounded_smallnum_app (SOME len) smallop i j of
               NONE => Error
             | SOME (INL n) => Rval (Number n,s)
             | SOME (INR b) => Rval (Boolv b,s))
    | (IntOp (IsSmallnum allow_neg), [Number i]) =>
        Rval (Boolv (is_smallnum s.arch_width i /\ (allow_neg \/ 0 <= i)),s)
    | (IntOp intop, vs) =>
        (case do_int_app intop vs of
        | SOME res => Rval (res ,s)
        | _ => Error)
    | (WordOp wordop, vs) =>
        (case do_word_app wordop vs of
        | SOME res => Rval (res ,s)
        | _ => Error)
    | (FFI n, [RefPtr _ cptr; RefPtr _ ptr]) =>
        (case (lookup cptr s.refs, lookup ptr s.refs) of
         | SOME (ByteArray T cws), SOME (ByteArray F ws) =>
           (case call_FFI s.ffi (ExtCall n) cws ws of
            | FFI_return ffi' ws' =>
                Rval (Unit,
                      s with <| refs := insert ptr (ByteArray F ws') s.refs
                              ; ffi   := ffi'|>)
            | FFI_final outcome =>
                Rerr (Rabort (Rffi_error outcome)))
         | _ => Error)
    | (BlockOp BoundsCheckBlock,xs) =>
        (case xs of
         | [Block _ tag ys; Number i] =>
               Rval (Boolv (0 <= i /\ i < & LENGTH ys),s)
         | _ => Error)
    | (MemOp (BoundsCheckByte loose),xs) =>
        (case xs of
         | [RefPtr _ ptr; Number i] =>
          (case lookup ptr s.refs of
           | SOME (ByteArray _ ws) =>
               Rval (Boolv (0 <= i /\ (if loose then $<= else $<) i (& LENGTH ws)),s)
           | _ => Error)
         | _ => Error)
    | (MemOp BoundsCheckBit,xs) =>
        (case xs of
         | [RefPtr _ ptr; Number i] =>
          (case lookup ptr s.refs of
           | SOME (ByteArray _ ws) =>
               Rval (Boolv (0 <= i /\ i < 8 * & LENGTH ws),s)
           | _ => Error)
         | _ => Error)
    | (MemOp BoundsCheckArray,xs) =>
        (case xs of
         | [RefPtr _ ptr; Number i] =>
          (case lookup ptr s.refs of
           | SOME (ValueArray ws) =>
               Rval (Boolv (0 <= i /\ i < & LENGTH ws),s)
           | _ => Error)
         | _ => Error)
    | (MemOp ConfigGC,[Number _; Number _]) => (Rval (Unit, s))
    | (ThunkOp th_op,vs) =>
        (case (th_op,vs) of
         | (AllocThunk m, [v]) =>
             (if bad_thunk_update m v s.refs then Error else
              let ptr = (LEAST ptr. ptr ∉ domain s.refs) in
                Rval (RefPtr F ptr,
                      s with refs := insert ptr (Thunk m v) s.refs))
         | (UpdateThunk m, [RefPtr F ptr; v]) =>
             (if bad_thunk_update m v s.refs then Error else
              case lookup ptr s.refs of
              | SOME (Thunk NotEvaluated _) =>
                 Rval (Unit,s with refs := insert ptr (Thunk m v) s.refs)
              | _ => Error)
         | _ => Error)
    | _ => Error
End

Overload do_app_safe =
  ``λop vs s. if allowed_op op (LENGTH vs)
              then (do_space_safe op vs s ∧ lim_safe s.limits op vs
                    ∧ the F (OPTION_MAP ($> s.limits.stack_limit)
                           (OPTION_MAP2 $+ (stack_consumed s.stack_frame_sizes s.limits op vs)
                             (OPTION_MAP2 $+ (size_of_stack s.stack) s.locals_size))))
              else F
              ``;

Overload do_app_peak =
  ``λop vs s. if op = Install
              then s.peak_heap_length
              else if MEM op [IntOp Greater; IntOp GreaterEq] then s.peak_heap_length
              else do_space_peak op vs s``;

Definition do_app_def:
  do_app op vs ^s =
    if op = Install then do_install vs (s with <|stack_max := NONE; stack_frame_sizes := LN|>) else
    if MEM op [IntOp Greater; IntOp GreaterEq] then Error else
    case do_space op vs s of
    | NONE => Error
    | SOME s1 => do_app_aux op vs (do_stack op vs (do_lim_safe s1 op vs))
End

Definition get_var_def:
  get_var v = sptree$lookup v
End

Definition get_vars_def:
  (get_vars [] s = SOME []) /\
  (get_vars (v::vs) s =
     case get_var v s of
     | NONE => NONE
     | SOME x => (case get_vars vs s of
                  | NONE => NONE
                  | SOME xs => SOME (x::xs)))
End

Definition set_var_def:
set_var v x s = (s with locals := (insert v x s.locals))
End

Definition dec_clock_def:
dec_clock s = s with clock := s.clock -1
End

Definition fix_clock_def:
  fix_clock s (res,s1) = (res,s1 with clock := MIN s.clock s1.clock)
End

Theorem fix_clock_IMP[local]:
  fix_clock s x = (res,s1) ==> s1.clock <= s.clock
Proof
  Cases_on `x` \\ fs [fix_clock_def] \\ rw [] \\ fs []
QED

Theorem LESS_EQ_dec_clock[local]:
  r.clock <= (dec_clock s).clock ==> r.clock <= s.clock
Proof
  SRW_TAC [] [dec_clock_def] \\ DECIDE_TAC
QED

Definition flush_state_def:
   flush_state T ^s = s with <| locals := LN
                              ; stack := []
                              ; locals_size := SOME 0 |>
∧  flush_state F ^s = s with <| locals := LN
                              ; locals_size := SOME 0 |>
End

Definition call_env_def:
  call_env args size ^s =
    let new_stack_max  = OPTION_MAP2 MAX s.stack_max
                             (OPTION_MAP2 $+ (size_of_stack s.stack) size);
        stack_safe = the F (OPTION_MAP ($> s.limits.stack_limit) new_stack_max)
    in
      s with <| locals := fromList args
              ; locals_size := size
              ; stack_max := new_stack_max
              ; safe_for_space := (s.safe_for_space ∧ stack_safe)
                               |>
End

Definition push_env_def:
  (push_env env F ^s =
    let stack      = Env s.locals_size env :: s.stack;
        stack_max  = OPTION_MAP2 MAX s.stack_max (size_of_stack stack);
        stack_safe = the F (OPTION_MAP ($> s.limits.stack_limit) stack_max)
    in s with <| stack := stack
               ; stack_max := stack_max
               ; safe_for_space := (s.safe_for_space ∧ stack_safe) |>)
∧ (push_env env T ^s =
   let stack     = Exc s.locals_size env s.handler :: s.stack;
       stack_max = OPTION_MAP2 MAX s.stack_max (size_of_stack stack);
       stack_safe = the F (OPTION_MAP ($> s.limits.stack_limit) stack_max)
   in s with <| stack := stack
              ; stack_max := stack_max
              ; handler := LENGTH s.stack
              ; safe_for_space := (s.safe_for_space ∧ stack_safe) |>)
End

Definition pop_env_def:
  pop_env ^s =
    case s.stack of
    | (Env ss e::xs) =>
        SOME (s with <| locals      := e
                      ; stack       := xs
                      ; locals_size := ss |>)
    | (Exc ss e n::xs) =>
        SOME (s with <| locals      := e
                      ; stack       := xs
                      ; locals_size := ss
                      ; handler     := n |>)
    | _ => NONE
End

Definition jump_exc_def:
  jump_exc ^s =
    if s.handler < LENGTH s.stack then
      case LASTN (s.handler+1) s.stack of
      | Exc ss e n :: xs =>
          SOME (s with <| handler     := n
                        ; locals      := e
                        ; stack       := xs
                        ; locals_size := ss|>)
      | _ => NONE
    else NONE
End

Definition cut_env_def:
  cut_env (name_set:num_set) env =
    if domain name_set SUBSET domain env
    then SOME (mk_wf (inter env name_set))
    else NONE
End

Definition cut_state_def:
  cut_state names ^s =
    case cut_env names s.locals of
    | NONE => NONE
    | SOME env => SOME (s with locals := env)
End

Definition cut_state_opt_def:
  cut_state_opt names s =
    case names of
    | NONE => SOME s
    | SOME names => cut_state names s
End

Theorem pop_env_clock[local]:
  (pop_env s = SOME s1) ==> (s1.clock = s.clock)
Proof
  full_simp_tac(srw_ss())[pop_env_def]
  \\ REPEAT BasicProvers.FULL_CASE_TAC \\ full_simp_tac(srw_ss())[]
  \\ SRW_TAC [] [] \\ full_simp_tac(srw_ss())[]
QED

Theorem push_env_clock[local]:
  (push_env env b s).clock = s.clock
Proof
  Cases_on `b` \\ full_simp_tac(srw_ss())[push_env_def]
  \\ REPEAT BasicProvers.FULL_CASE_TAC \\ full_simp_tac(srw_ss())[]
  \\ SRW_TAC [] [] \\ full_simp_tac(srw_ss())[]
QED

Definition find_code_def:
  (find_code (SOME p) args code ssize =
     case sptree$lookup p code of
     | NONE => NONE
     | SOME (arity,exp,md) =>
        if LENGTH args = arity
        then SOME (args,exp,lookup p ssize)
        else NONE)
∧ (find_code NONE args code ssize =
     if args = [] then NONE else
       case LAST args of
       | CodePtr loc =>
           (case sptree$lookup loc code of
            | NONE => NONE
            | SOME (arity,exp,md) =>
               if LENGTH args = arity + 1
               then SOME (FRONT args,exp,lookup loc ssize)
               else NONE)
       | other => NONE)
End

Definition isBool_def:
  isBool b (Block _ tag []) = (bool_to_tag b = tag)
∧ isBool _ _                = F
End

Definition install_sfs_def[simp]:
  install_sfs op ^s = s with safe_for_space := (op ≠ closLang$Install ∧ s.safe_for_space)
End

Definition set_vars_def:
  set_vars ns vs s = (s with locals := union (fromAList (ZIP (ns,vs))) s.locals)
End

Definition evaluate_def:
  (evaluate (Skip,^s) = (NONE,s)) /\
  (evaluate (Move dest src,s) =
     case get_var src s.locals of
     | NONE => (SOME (Rerr(Rabort Rtype_error)),s)
     | SOME v => (NONE, set_var dest v s)) /\
  (evaluate (Assign dest op args names_opt,s) =
     if op_requires_names op = IS_NONE names_opt then
       (SOME (Rerr(Rabort Rtype_error)),s)
     else
       case get_vars args s.locals of
       | NONE => (SOME (Rerr(Rabort Rtype_error)),s)
       | SOME xs =>
           case cut_state_opt names_opt s of
           | NONE => (SOME (Rerr(Rabort Rtype_error)),s)
           | SOME s =>
               case do_app op xs s of
               | Rerr e => (SOME (Rerr e),flush_state T (install_sfs op s))
               | Rval (v,s) =>
                   (NONE, set_var dest v (install_sfs op s))) /\
  (evaluate (Tick,s) =
     if s.clock = 0 then (SOME (Rerr(Rabort Rtimeout_error)),flush_state T s)
                    else (NONE,dec_clock s)) /\
  (evaluate (MakeSpace k names,s) =
     case cut_env names s.locals of
     | NONE => (SOME (Rerr(Rabort Rtype_error)),s)
     | SOME env => (NONE,add_space (s with locals := env) k)) /\
  (evaluate (Raise n,s) =
     case get_var n s.locals of
     | NONE => (SOME (Rerr(Rabort Rtype_error)),s)
     | SOME x =>
       (case jump_exc s of
        | NONE => (SOME (Rerr(Rabort Rtype_error)),s)
        | SOME s => (SOME (Rerr(Rraise (Exn x))),s))) /\
  (evaluate (Return ns,s) =
     case get_vars ns s.locals of
     | NONE => (SOME (Rerr(Rabort Rtype_error)),s)
     | SOME xs => (SOME (Rval xs),flush_state F s)) /\
  (evaluate (Seq c1 c2,s) =
     let (res,s1) = fix_clock s (evaluate (c1,s)) in
       if res = NONE then evaluate (c2,s1) else (res,s1)) /\
  (evaluate (If n c1 c2,s) =
     case get_var n s.locals of
     | NONE => (SOME (Rerr(Rabort Rtype_error)),s)
                        (* no time stamp *)
     | SOME x => if isBool T x then evaluate (c1,s) else
                 if isBool F x then evaluate (c2,s) else
                   (SOME (Rerr(Rabort Rtype_error)),s)) /\
  (evaluate (Force ret loc src,s) =
     case get_var src s.locals of
     | NONE => (SOME (Rerr(Rabort Rtype_error)),s)
     | SOME thunk_v =>
       (case dest_thunk thunk_v s.refs of
        | BadRef => (SOME (Rerr (Rabort Rtype_error)),s)
        | NotThunk => (SOME (Rerr (Rabort Rtype_error)),s)
        | IsThunk Evaluated v =>
          (case ret of
           | NONE => (SOME (Rval [v]),flush_state F s)
           | SOME (dest,names) =>
             (case cut_env names s.locals of
              | NONE => (SOME (Rerr(Rabort Rtype_error)),s)
              | SOME env => (NONE, set_var dest v (s with locals := env))))
        | IsThunk NotEvaluated f =>
           (case find_code (SOME loc) [thunk_v; f] s.code s.stack_frame_sizes of
            | NONE => (SOME (Rerr (Rabort Rtype_error)),s)
            | SOME (args1,prog,ss) =>
              (case ret of
               | NONE =>
                  (if s.clock = 0 then
                     (SOME (Rerr(Rabort Rtimeout_error)),
                           s with <| stack := [] ; locals := LN |>)
                   else
                     (case evaluate (prog, call_env args1 ss (dec_clock s)) of
                      | (NONE,s) => (SOME (Rerr(Rabort Rtype_error)),s)
                      | (SOME (Rerr(Rraise (ExitTo _ _))),s) =>
                          (SOME (Rerr(Rabort Rtype_error)),s)
                      | (SOME res,s) => (SOME res,s)))
               | SOME (dest,names) =>
                 (case cut_env names s.locals of
                  | NONE => (SOME (Rerr(Rabort Rtype_error)),s)
                  | SOME env =>
                      let s1 = call_env args1 ss (push_env env F (dec_clock s)) in
                        if s.clock = 0 then
                          (SOME (Rerr(Rabort Rtimeout_error)),
                           s1 with <| stack := [] ; locals := LN |>)
                        else
                          (case fix_clock s1 (evaluate (prog, s1)) of
                           | (SOME (Rval xs),s2) =>
                             (if LENGTH xs = 1 then
                                case pop_env s2 of
                                | NONE => (SOME (Rerr(Rabort Rtype_error)),s2)
                                | SOME s1 => (NONE, set_var dest (HD xs) s1)
                              else
                                (SOME (Rerr(Rabort Rtype_error)),s2))
                           | (NONE,s) => (SOME (Rerr(Rabort Rtype_error)),s)
                           | (SOME (Rerr(Rraise (ExitTo _ _))),s) =>
                               (SOME (Rerr(Rabort Rtype_error)),s)
                           | res => res)))))) /\
  (evaluate (Join names0 c1 names1 c2 names2,s) =
     case cut_env names0 s.locals of
     | NONE => (SOME (Rerr(Rabort Rtype_error)),s)
     | SOME env =>
       (case fix_clock s (evaluate (c1,s with locals := env)) of
        | (NONE,s1) =>
            (case cut_env names2 s1.locals of
             | NONE => (SOME (Rerr(Rabort Rtype_error)),s1)
             | SOME env => (NONE,s1 with locals := env))
        | (SOME (Rerr(Rraise (ExitTo k vs))),s1) =>
            if k ≠ 0 then (SOME (Rerr(Rraise (ExitTo (k-1) vs))),s1) else
              (case cut_env names1 s1.locals of
               | NONE => (SOME (Rerr(Rabort Rtype_error)),s1)
               | SOME env =>
                 (case evaluate (c2,s1 with locals := env) of
                  | (NONE,s2) =>
                      (case cut_env names2 s2.locals of
                       | NONE => (SOME (Rerr(Rabort Rtype_error)),s2)
                       | SOME env => (NONE,s2 with locals := env))
                  | res => res))
        | res => res)) /\
  (evaluate (Exit k,s) = (SOME (Rerr(Rraise (ExitTo k []))),s)) /\
  (evaluate (Call ret dest args handler,s) =
     case get_vars args s.locals of
     | NONE => (SOME (Rerr(Rabort Rtype_error)),s)
     | SOME xs =>
       (case find_code dest xs s.code s.stack_frame_sizes of
        | NONE => (SOME (Rerr(Rabort Rtype_error)),s)
        | SOME (args1,prog,ss) =>
          (case ret of
           | NONE (* tail call *) =>
             if handler = NONE then
               if s.clock = 0
               then (SOME (Rerr(Rabort Rtimeout_error)),
                     flush_state T s)
               else
                 (case evaluate (prog, call_env args1 ss (dec_clock s)) of
                  | (NONE,s) => (SOME (Rerr(Rabort Rtype_error)),s)
                  | (SOME (Rerr(Rraise (ExitTo _ _))),s) =>
                      (SOME (Rerr(Rabort Rtype_error)),s)
                  | (SOME res,s) => (SOME res,s))
               else (SOME (Rerr(Rabort Rtype_error)),s)
           | SOME (ns,names) (* returning call, returns into var n *) =>
             if ¬ALL_DISTINCT ns then (SOME (Rerr(Rabort Rtype_error)),s) else
             (case cut_env names s.locals of
              | NONE => (SOME (Rerr(Rabort Rtype_error)),s)
              | SOME env =>
                let s1 = call_env args1 ss
                        (push_env env (IS_SOME handler) (dec_clock s))
                in if s.clock = 0
                   then (SOME (Rerr(Rabort Rtimeout_error)),
                        s1 with <| stack := [] ; locals := LN |>)
                   else (case fix_clock s1 (evaluate (prog, s1)) of
                         | (SOME (Rval xs),s2) =>
                           (if LENGTH xs = LENGTH ns then
                              (case pop_env s2 of
                               | NONE => (SOME (Rerr(Rabort Rtype_error)),s2)
                               | SOME s1 => (NONE, set_vars ns xs s1))
                            else
                              (SOME (Rerr(Rabort Rtype_error)),s2))
                         | (SOME (Rerr(Rraise (Exn x))),s2) =>
                           (* if handler is present, then handle exc *)
                           (case handler of
                            | NONE => (SOME (Rerr(Rraise (Exn x))),s2)
                            | SOME (n,h) => evaluate (h, set_var n x s2))
                         | (NONE,s) => (SOME (Rerr(Rabort Rtype_error)),s)
                         | (SOME (Rerr(Rraise (ExitTo _ _))),s) =>
                             (SOME (Rerr(Rabort Rtype_error)),s)
                         | res => res)))))
Termination
  WF_REL_TAC `(inv_image (measure I LEX measure prog_size)
                         (\(xs,s). (s.clock,xs)))`
  \\ rpt strip_tac
  \\ simp[dec_clock_def]
  \\ imp_res_tac fix_clock_IMP
  \\ imp_res_tac (GSYM fix_clock_IMP)
  \\ FULL_SIMP_TAC (srw_ss()) [set_var_def,push_env_clock, call_env_def,LET_THM]
  \\ fs [dec_clock_def]
End

val evaluate_ind = theorem"evaluate_ind";

Definition evaluate_safe_def:
  evaluate_safe c s = let (x,s1) = evaluate (c,s)
                      in s1.safe_for_space
End

Definition evaluate_peak_def:
  evaluate_peak c s = let (x,s1) = evaluate (c,s)
                      in s1.peak_heap_length
End

(* We prove that the clock never increases. *)

Theorem case_eq_thms =
  (pair_case_eq::
   bool_case_eq::
   (List.map TypeBase.case_eq_of
             [``:'a list``, ``:'a option``, ``:closLang$op``, ``:v``, ``:'a ref``,
              ``:word_size``, ``:cmp_result``, ``:'a ffi_result``]))
  |> LIST_CONJ

Theorem do_stack_clock:
   (dataSem$do_stack op args s1).clock = s1.clock
Proof
  rw[do_stack_def] >>
  PURE_TOP_CASE_TAC >> rw[] >>
  PURE_TOP_CASE_TAC >> rw[]
QED

Theorem do_app_clock:
  (dataSem$do_app op args s1 = Rval (res,s2)) ==> s2.clock <= s1.clock
Proof
  rw[ do_app_def
    , do_app_aux_def
    , do_space_def
    , consume_space_def
    , do_install_def
    , AllCaseEqs()
    , PULL_EXISTS
    , with_fresh_ts_def
    , UNCURRY
    , check_lim_def
    ]
  \\ rw[do_stack_clock]
QED

Theorem set_vars_clock[local,simp]:
  (set_vars ns vs s).clock = s.clock
Proof
  simp [set_vars_def]
QED

Theorem evaluate_clock:
  !xs s1 vs s2. (evaluate (xs,s1) = (vs,s2)) ==> s2.clock <= s1.clock
Proof
  recInduct evaluate_ind >> rw[evaluate_def] >>
  rpt (pairarg_tac >> gvs []) >>
  gvs [AllCaseEqs()] >>
  imp_res_tac fix_clock_IMP >>
  imp_res_tac pop_env_clock >>
  imp_res_tac do_app_clock >>
  gvs [set_var_def, cut_state_opt_def, cut_state_def, call_env_def,
       dec_clock_def, add_space_def, jump_exc_def, push_env_clock,
       flush_state_def, AllCaseEqs()]
QED

Theorem fix_clock_evaluate:
   fix_clock s (evaluate (xs,s)) = evaluate (xs,s)
Proof
  Cases_on `evaluate (xs,s)` \\ fs [fix_clock_def]
  \\ imp_res_tac evaluate_clock
  \\ fs [MIN_DEF,theorem "state_component_equality"]
QED

Theorem fix_clock_evaluate_locals[local]:
  fix_clock s (evaluate (xs,s with locals := env)) =
  evaluate (xs,s with locals := env)
Proof
  Cases_on ‘evaluate (xs,s with locals := env)’ \\ fs [fix_clock_def]
  \\ imp_res_tac evaluate_clock
  \\ fs [MIN_DEF,theorem "state_component_equality"]
QED

(* Finally, we remove fix_clock from the induction and definition theorems. *)

Theorem evaluate_def[compute,allow_rebind] =
  REWRITE_RULE [fix_clock_evaluate,fix_clock_evaluate_locals] evaluate_def;

Theorem evaluate_ind[allow_rebind] =
  REWRITE_RULE [fix_clock_evaluate,fix_clock_evaluate_locals] evaluate_ind;

(* observational semantics *)

Definition initial_state_def:
  initial_state ffi code coracle cc pe aw stamps lims ss k = <|
    locals := LN
  ; locals_size := SOME 0
  ; stack := []
  ; stack_max := SOME 1
  ; global := NONE
  ; handler := 0
  ; refs := LN
  ; clock := k
  ; arch_width := aw
  ; code := code
  ; compile := cc
  ; compile_oracle := coracle
  ; ptr_eq_oracle := pe
  ; ffi := ffi
  ; space := 0
  ; tstamps := if stamps then SOME 0 else NONE
  ; safe_for_space := if stamps then T else F
  ; peak_heap_length := 0
  ; stack_frame_sizes := ss
  ; limits := lims
  |>
End

Definition semantics_def:
  semantics init_ffi code coracle cc pe aw lims ss start  =
  let p = Call NONE (SOME start) [] NONE in
  let init = initial_state init_ffi code coracle cc pe aw T lims ss in
    if ∃k. case FST(evaluate (p,init k)) of
             | SOME (Rerr e) => e ≠ Rabort Rtimeout_error /\ (!f. e ≠ Rabort(Rffi_error f))
             | NONE => T | _ => F
      then Fail
    else
    case some res.
      ∃k s r outcome.
        evaluate (p,init k) = (SOME r,s) ∧
        (case r of
         | Rerr (Rabort (Rffi_error e)) => outcome = FFI_outcome e
         | Rval _ => outcome = Success
         | _ => F) ∧
        res = Terminate outcome s.ffi.io_events
    of SOME res => res
     | NONE =>
       Diverge
         (build_lprefix_lub
           (IMAGE (λk. fromList (SND (evaluate (p,init k))).ffi.io_events) UNIV))
End

Definition data_lang_safe_for_space_def:
  data_lang_safe_for_space init_ffi pe code (lims:dataSem$limits) (ss:num num_map) start =
    !ck.
      let p = Call NONE (SOME start) [] NONE in
      let init = initial_state init_ffi code ARB ARB pe
        (if lims.arch_64_bit then Arch64 else Arch32) T lims ss in
      let (res,s) = dataSem$evaluate (p,(init ck): (unit,'ffi) dataSem$state) in
        s.safe_for_space
End

Definition compute_limits_def:
  compute_limits len_bits a64 fpops fptops stack_heap_limit =
     <| stack_limit := FST stack_heap_limit
      ; heap_limit := SND stack_heap_limit
      ; length_limit := len_bits
      ; arch_64_bit := a64
      ; has_fp_ops := fpops
      ; has_fp_tops := fptops
      |>
End

(* clean up *)

val _ = map delete_binding ["evaluate_AUX_def", "evaluate_primitive_def"];
