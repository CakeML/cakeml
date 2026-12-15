(*
  Definitions that are common for many parts of the compiler backend.
*)
Theory backend_common
Ancestors
  asm
  sptree (* for delete *)
  mlstring (* for bytes_to_mlstring *)
Libs
  preamble

Definition is_smallnum_def:
  is_smallnum aw i <=>
    -&(2 ** arch_width_bits aw DIV 4) <= i /\
    i < &(2 ** arch_width_bits aw DIV 4):int
End

Datatype:
  smallnum_op = SmallAdd | SmallSub | SmallMult | SmallDiv | SmallMod
              | SmallLess | SmallLessEq | SmallGreater | SmallGreaterEq
              | SmallEqual | SmallAnd | SmallOr | SmallXor | SmallShift
End

Datatype:
  annotation = MustInline | Stub | BVI_Worker
End

Datatype:
  metadata = Metadata mlstring (annotation list)
End

Definition empty_metadata_def:
  empty_metadata = Metadata (strlit "") []
End

Definition add_annotation_def:
  add_annotation a (Metadata s annots) = Metadata s (annots ++ [a])
End

Definition add_metadata_def:
  add_metadata md xs = MAP (\(n,args,e). (n,args,e,md)) xs
End

Datatype:
  opw = Andw | Orw | Xor | Add | Sub
End

(* Small general definition *)
Definition small_enough_int_def:
  small_enough_int i <=> -268435457 <= i /\ i <= 268435457:int
End

val _ = numLib.temp_prefer_num();

(* these must match what the prim_types_program generates *)

Definition bind_tag_def:
  bind_tag      = 0
End
Definition chr_tag_def:
  chr_tag       = 1
End
Definition div_tag_def:
  div_tag       = 2
End
Definition subscript_tag_def:
  subscript_tag = 3
End

Definition false_tag_def:
  false_tag = 0
End
Definition true_tag_def:
  true_tag  = 1
End

Definition nil_tag_def:
  nil_tag   = 0
End
Definition cons_tag_def:
  cons_tag  = 0
End

Definition none_tag_def:
  none_tag  = 0
End
Definition some_tag_def:
  some_tag  = 0
End

Definition tuple_tag_def:
  tuple_tag = 0
End

(* Tags below 10 are unchanged; even tags from 10 distinguish exceptions. *)
Definition runtime_ctor_tag_def:
  runtime_ctor_tag (tag:num) = if tag < 10 then tag else 2 * (tag - 10) + 11
End

Definition runtime_exn_tag_def:
  runtime_exn_tag (tag:num) = 2 * tag + 10
End

Definition is_exn_tag_def:
  is_exn_tag (tag:num) ⇔ 10 ≤ tag ∧ tag MOD 2 = 0
End

Theorem runtime_ctor_tag_lt:
  runtime_ctor_tag tag1 < runtime_ctor_tag tag2 ⇔ tag1 < tag2
Proof
  rw [runtime_ctor_tag_def] >> decide_tac
QED

Theorem runtime_ctor_tag_eq:
  runtime_ctor_tag tag1 = runtime_ctor_tag tag2 ⇔ tag1 = tag2
Proof
  rw [runtime_ctor_tag_def] >> decide_tac
QED

Theorem is_exn_tag_ctor:
  ¬is_exn_tag (runtime_ctor_tag tag)
Proof
  rw [is_exn_tag_def, runtime_ctor_tag_def, MOD_MULTIPLE_ZERO] >> decide_tac
QED

Theorem is_exn_tag_exn:
  is_exn_tag (runtime_exn_tag tag)
Proof
  simp [is_exn_tag_def, runtime_exn_tag_def] >>
  once_rewrite_tac [MULT_COMM] >> simp [MOD_TIMES]
QED

Definition closure_tag_def:
  closure_tag = 30:num
End
Definition partial_app_tag_def:
  partial_app_tag = 31:num
End
Definition clos_tag_shift_def:
  clos_tag_shift tag = if tag < 30 then tag:num else tag+2
End

Theorem clos_tag_shift_lt:
  clos_tag_shift tag1 < clos_tag_shift tag2 ⇔ tag1 < tag2
Proof
  rw [clos_tag_shift_def] >> decide_tac
QED

Theorem is_exn_tag_shift:
  is_exn_tag (clos_tag_shift tag) ⇔ is_exn_tag tag
Proof
  rw [clos_tag_shift_def, is_exn_tag_def] >>
  once_rewrite_tac [GSYM MOD_PLUS] >> simp [] >> decide_tac
QED

(* Trace of an expression through the compiler, for exploring transformations *)
Datatype:
  tra =
    | SourceLoc num (* start-row *) num (* start-col *) num (* end-row *) num (* end-col *)
    | Cons tra num
    | Union tra tra
    | None (* Dead trace, do not make traces at all *)
End

(* The code below replaces "Cons" in hol output with the chosen symbol *)
val _ = set_fixity "▷" (Infixl 480);
Overload "▷" = ``backend_common$Cons``

(* An "orphan" expression is one that originates directly from a declaration.
* This happens in source_to_mod, and in con_to_dec. It is an orphan because
* declarations don't come annotated with their source program locations right
* now point (but they might in the future).
* This is a trace that can be used as a basis for traces for orphan expressions.
* It's structure guarantees it will not conflict with any trace originating from
* source, since the always start with four Cons, indicating source position. *)
Definition orphan_trace_def:
  orphan_trace = SourceLoc 2 2 1 1
End

(* Create new Cons trace, unless original trace is `None`, indicating traces are
* turned off. *)
Definition mk_cons_def:
  mk_cons tr n =
    case tr of
       | None => None
       | _    => Cons tr n
End

val _ = set_fixity "§" (Infixl 480);
Overload "§" = ``backend_common$mk_cons``

(* Create new Cons trace, unless any of the original traces are `None`,
* indicating traces are turned off. *)
Definition mk_union_def:
  mk_union tr1 tr2 =
    case tr1 of
       | None => None
       | _    => case tr2 of
                  | None  => None
                  | _     => Union tr1 tr2
End

Definition bool_to_tag_def:
  bool_to_tag b = if b then true_tag else false_tag
End

Definition stack_num_stubs_def:
  stack_num_stubs = 5n
End

Definition word_num_stubs_def:
  word_num_stubs = stack_num_stubs + 1 (* raise *) + 1 (* store consts *)
End

Definition data_num_stubs_def:
  data_num_stubs = word_num_stubs + (* general: *) 38 + (* bignum: *) 23
End

Definition bvl_num_stubs_def:
  bvl_num_stubs = data_num_stubs + 8 + (* dummy to make it a multiple of 4 *) 4
End

Definition bvl_to_bvi_namespaces_def:
  bvl_to_bvi_namespaces = 4n
End

Theorem data_num_stubs_EVEN:
  EVEN data_num_stubs
Proof
  EVAL_TAC
QED

Theorem bvl_num_stub_MOD:
  bvl_num_stubs MOD bvl_to_bvi_namespaces = 0
Proof
  EVAL_TAC
QED

(* shift values, per word width *)
Definition word_shift_def:
  word_shift (bits:num) =
    (* this could be defined as LOG 2 bits - 3, but I want
       to be sure that LOG doesn't unnecessarily end up in the
       generated CakeML code *)
    if bits = 32 then 2 else 3:num
End

(* The evaluator stores each target word in a 64-bit data slot. *)
Definition upper_n2w_def:
  upper_n2w aw (n:num) =
    n2w (if aw = Arch32 then n * 2 ** 32 else n):word64
End

(* TODO: prefer this over `FOLDR delete`? Consider upstreaming this and
   its associated lemmas (e.g. `domain_list_delete` in loop_liveProof). *)
Definition list_delete_def:
  list_delete [] s = s ∧
  list_delete (v::vs) s = list_delete vs (delete v s)
End

Theorem lookup_list_delete:
  !xs l n. lookup n (list_delete xs l) =
           if MEM n xs then NONE else lookup n l
Proof
  Induct >> rw [list_delete_def, lookup_delete] >> fs []
QED

(* The Install oracle carries the compiled code as a string; the values that
   hold it below closLang carry it as bytes. *)
Definition bytes_to_mlstring_def:
  bytes_to_mlstring (bs:word8 list) = implode (MAP (λw. CHR (w2n w)) bs)
End

Theorem bytes_to_mlstring_explode:
  bytes_to_mlstring (MAP (n2w o ORD) (explode s)) = s
Proof
  rw [bytes_to_mlstring_def, MAP_MAP_o, combinTheory.o_DEF]
  \\ `!c. CHR (ORD c MOD 256) = c` by simp [ORD_BOUND, CHR_ORD]
  \\ simp [implode_explode]
QED
