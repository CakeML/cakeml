(*
  Bignum and operation implementation in Pancake
*)
Theory bignum_and
Ancestors
  errorLogMonad panPtreeConversion panLang panStatic multiword multiword_ext
  stackTest set_sep set_sep_ext address backend_common wordLang integer_word wordSem panSem
Libs
  stringLib numLib intLib preamble helperLib set_sep_extLib

(* TODO Mentioned by Magnus:
   Is (xs_len - 1) * @biw? compiled efficiently?
   Maybe it would be better if all lengths are represented as n2w
     (LENGTH xs) * bytes_in_word? *)
(* TODO Make sure our calls are inlined *)
(* TODO Instead of function calls, can we somehow directly inline
     (but have neat proofs somehow?) *)
(* TODO Ask LLM for general improvements once we have finished *)
(* TODO Probably want to turn most theorems into local *)
(* TODO Use el_addr where possible (e.g. ones append) *)
(* TODO I feel like we want to run some sort of simp before our tactics *)
(* TODO Check for consistent naming *)
(* TODO Make our rules consistent: first side-conditions, then r = ..., s = .. *)
(* TODO Have LLM detect proof-style inconsistencies/duplication *)
(* TODO I feel like SEP_F_TAC should be more powerful so I can instantiate
     frames in whatever, and then use impl_tac more to dispatch side conditions *)

(* TODO Fix the variable naming scheme in theorems *)

(* TODO Look into how to set up a printer for stack _::...*)

(* TODO
   Refactor tactics; should be stepable (i.e. modular and composed of things),
   and have good error messages. *)

(* TODO Should we give hint when we have something of shape
     x ∈ (dec_clock s).memaddrs as a side condition? *)

(* TODO Can we prove ⇔ for our step-theorems to make it clearer which ones
     are "safe" (i.e. cannot result in a stuck proof) *)

(* TODO Write a custom Pancake frontend:
   - annotations
   - labels
   - should generate both AST and theorem statements
 *)

(* TODO Maybe this should live in list syntax? *)
fun list_mk_cons tms tm = List.foldr listSyntax.mk_cons tm tms

(* TODO move *)
Theorem mw_fix_snoc_zero:
  mw_fix (SNOC 0w xs) = mw_fix xs
Proof
  simp [Once mw_fix_def]
QED

(** Specification *************************************************************)

(* Implements mwi_and for two negative numbers in a single pass,
   following the structure of the Pancake program with its two loops. *)
Definition mwi_and_neg_neg_loop0_def:
  (mwi_and_neg_neg_loop0 c d e (x₁::xs) (y₁::ys) =
   let
     (x₂, c₁) = single_sub x₁ 0w c;
     (y₂, d₁) = single_sub y₁ 0w d;
     z₁ = x₂ || y₂;
     (z₂, e₁) = single_add z₁ 0w e;
     (c', d', e', rs, ys') = mwi_and_neg_neg_loop0 c₁ d₁ e₁ xs ys;
   in
     (c', d', e', z₂::rs, ys')) ∧
  mwi_and_neg_neg_loop0 c d e _ ys = (c, d, e, [], ys)
End

Definition mwi_and_neg_neg_loop1_def:
  (mwi_and_neg_neg_loop1 d e (y₁::ys) =
   let
     (y₂, d₁) = single_sub y₁ 0w d;
     (z, e₁) = single_add y₂ 0w e;
     (e', rs) = mwi_and_neg_neg_loop1 d₁ e₁ ys;
   in
     (e', z::rs)) ∧
  mwi_and_neg_neg_loop1 d e _ = (e, [])
End

Definition mwi_and_neg_neg_def:
  (mwi_and_neg_neg c d e xs ys =
   let
     (c₁, d₁, e₁, rs₁, ys')  = mwi_and_neg_neg_loop0 c d e xs ys;
     (e₂, rs) = mwi_and_neg_neg_loop1 d₁ e₁ ys';
   in
     if e₂ then rs₁ ++ rs ++ [1w] else rs₁ ++ rs ++ [0w])
End

(* Implements mwi_and for xs positive, ys negative and LENGTH xs ≤ LENGTH ys *)
Definition mwi_and_pos_neg_def:
  (mwi_and_pos_neg c (x::xs) (y₁::ys) =
   let
     (y₂,c₁) = single_sub y₁ 0w c;
     z = x && ¬y₂;
   in
     z::mwi_and_pos_neg c₁ xs ys) ∧
  (mwi_and_pos_neg _ _ _ = [])
End

(* Implements mwi_and for xs negative, ys positive and LENGTH xs ≤ LENGTH ys *)
Definition mwi_and_neg_pos_loop_def:
  (mwi_and_neg_pos_loop c (x₁::xs) (y::ys) =
   let
     (x₂,c₁) = single_sub x₁ 0w c;
     x₃ = ¬x₂;
     z = x₃ && y;
     (rs, ys') = mwi_and_neg_pos_loop c₁ xs ys
   in
     (z::rs, ys')) ∧
  (mwi_and_neg_pos_loop _ xs ys = ([], ys))
End

Definition mwi_and_neg_pos_def:
  mwi_and_neg_pos c xs ys =
    (let (rs,ys') = mwi_and_neg_pos_loop c xs ys in rs ++ ys')
End

(* Implements mwi_and for two negative numbers, passing the shorter one first. *)
Definition mwi_and_neg_neg_flip_def:
  mwi_and_neg_neg_flip xs ys =
    if LENGTH xs ≤ LENGTH ys
    then mwi_and_neg_neg F F T xs ys
    else mwi_and_neg_neg F F T ys xs
End

(* Implements mwi_and for cases where xs is negative and ys is positive. *)
Definition mwi_and_mixed_def:
  mwi_and_mixed xs ys =
    if LENGTH xs ≤ LENGTH ys
    then mwi_and_neg_pos F xs ys
    else mwi_and_pos_neg F ys xs
End

(* Implements mwi_and with a single pass. Also removes the recursion present in
   mwi_and by inlining. *)
Definition mwi_and_fused_def:
  mwi_and_fused (s, xs) (t, ys) =
  if ¬(s ∨ t) then
    (F, mw_fix (mw_and_flip xs ys))
  else if s ∧ ~t then
    (F, mw_fix (mwi_and_mixed xs ys))
  else if ~s ∧ t then
    (F, mw_fix (mwi_and_mixed ys xs))
  else
    (T, mw_fix (mwi_and_neg_neg_flip xs ys))
End

(** equivalence of specs to mwi_and *******************************************)

Theorem mwi_and_neg_neg_loop1_eq:
  ∀d e ys.
    mwi_and_neg_neg_loop1 d e ys =
    let
      (ys₁, d') = mw_sub ys [] d;
      (zs, e') = mw_add ys₁ (MAP (K 0w) ys₁) e
    in
      (e', zs)
Proof
  recInduct mwi_and_neg_neg_loop1_ind >> rw []
  >> gvs [mwi_and_neg_neg_loop1_def, mw_sub_def, mw_add_def]
  >> rpt (pairarg_tac >> gvs [mw_add_def])
QED

Theorem mwi_and_neg_neg_loop0_eq:
  ∀c d e xs ys.
    (let
       (c₁, d₁, e₁, rs₁, ys') = mwi_and_neg_neg_loop0 c d e xs ys;
       (e₂, rs₂) = mwi_and_neg_neg_loop1 d₁ e₁ ys'
     in
       (rs₁ ++ rs₂, e₂))
    =
    let
      xs₂ = (let (xs₁,c') = mw_sub xs [] c in MAP $¬ xs₁);
      ys₂ = (let (ys₁,d') = mw_sub ys [] d in MAP $¬ ys₁);
      zs = mw_and_keep xs₂ ys₂
    in
      mw_add (MAP $¬ zs) (MAP (K 0w) zs) e
Proof
  recInduct mwi_and_neg_neg_loop0_ind >> rw []
  >> gvs [mwi_and_neg_neg_loop0_def, mwi_and_neg_neg_loop1_eq,
          mw_sub_def, mw_add_def, mw_and_keep_def, mw_and_keep_nil_left,
          MAP_word1_comp_word1_comp]
  >> rpt (pairarg_tac >> gvs [mw_add_def, mw_and_keep_def,
                              mw_and_keep_nil_left, MAP_word1_comp_word1_comp,
                              MAP_MAP_o, combinTheory.K_o_THM])
QED

Theorem mwi_and_neg_neg_eq:
  ∀c d e xs ys.
    mwi_and_neg_neg c d e xs ys =
    let
      xs₂ = (let (xs₁,c') = mw_sub xs [] c in MAP $¬ xs₁);
      ys₂ = (let (ys₁,d') = mw_sub ys [] d in MAP $¬ ys₁);
      zs = mw_and_keep xs₂ ys₂;
      (zs₁, e') = mw_add (MAP $¬ zs) (MAP (K 0w) zs) e
    in
      if e' then zs₁ ++ [1w] else zs₁ ++ [0w]
Proof
  rpt gen_tac
  >> qspecl_then [‘c’, ‘d’, ‘e’, ‘xs’, ‘ys’] mp_tac mwi_and_neg_neg_loop0_eq
  >> simp [mwi_and_neg_neg_def]
  >> rpt (pairarg_tac >> gvs [])
QED

Theorem mwi_and_neg_neg_thm:
  mw_fix
    (if LENGTH xs ≤ LENGTH ys
     then mwi_and_neg_neg F F T xs ys
     else mwi_and_neg_neg F F T ys xs)
  =
  mw_fix
    (mw_int_of_bits (mw_and_keep_flip (mw_bits_of_int xs) (mw_bits_of_int ys)))
Proof
  simp [mw_and_keep_flip_def, LENGTH_mw_bits_of_int, COND_RAND]
  >> IF_CASES_TAC
  >> simp [mwi_and_neg_neg_eq, mw_int_of_bits_def, mw_bits_of_int_def]
  >> rpt (pairarg_tac >> gvs [])
  >> IF_CASES_TAC >> simp []
  >> simp [GSYM SNOC_APPEND, mw_fix_snoc_zero]
QED

Theorem mwi_and_pos_neg_eq:
  ∀c xs ys.
    mwi_and_pos_neg c xs ys =
    mw_and xs (let (ys',c') = mw_sub ys [] c in MAP $¬ ys')
Proof
  recInduct mwi_and_pos_neg_ind >> rw []
  >> gvs [mwi_and_pos_neg_def, mw_sub_def, mw_and_nil_left,
          mw_and_def]
  >> rpt (pairarg_tac >> gvs [])
  >> gvs [mw_and_def]
QED

Theorem mwi_and_pos_neg_thm:
  mwi_and_pos_neg F xs ys = mw_and xs (mw_bits_of_int ys)
Proof
  simp [mw_bits_of_int_def, mwi_and_pos_neg_eq]
QED

Theorem mwi_and_neg_pos_eq:
  ∀c xs ys rs ys'.
    mwi_and_neg_pos_loop c xs ys = (rs, ys') ⇒
    mw_and_keep (let (xs',c') = mw_sub xs [] c in MAP $¬ xs') ys = rs ++ ys'
Proof
  recInduct mwi_and_neg_pos_loop_ind >> rw []
  >> gvs [mwi_and_neg_pos_loop_def, mw_sub_def, mw_and_keep_nil_left,
          mw_and_keep_def]
  >> rpt (pairarg_tac >> gvs [])
  >> Cases_on ‘c’
  >> gvs [single_sub_def, single_add_def, mw_and_keep_def]
QED

Theorem mwi_and_neg_pos_thm:
  mwi_and_neg_pos F xs ys = mw_and_keep (mw_bits_of_int xs) ys
Proof
  simp [mwi_and_neg_pos_def]
  >> rpt (pairarg_tac >> gvs [])
  >> drule_all_then assume_tac mwi_and_neg_pos_eq
  >> fs [mw_bits_of_int_def]
QED

Theorem mwi_and_fused_thm:
  mwi_and_fused x y = mwi_and x y
Proof
  PairCases_on ‘x’ >> PairCases_on ‘y’
  >> simp [Ntimes mwi_and_def 2]
  >> simp [mwi_and_fused_def, mwi_and_mixed_def, mwi_and_neg_neg_flip_def]
  >> IF_CASES_TAC >- simp []
  >> IF_CASES_TAC >- simp [mwi_and_neg_pos_thm, mwi_and_pos_neg_thm]
  >> IF_CASES_TAC >- simp [mwi_and_neg_pos_thm, mwi_and_pos_neg_thm]
  >> simp []
  >> simp [mwi_and_neg_neg_thm]
QED

(** set_sep and word helpers **************************************************)

Theorem i2w_one:
  i2w 1 = 1w
Proof
  simp [i2w_def]
QED

(* TODO We have a lot of these conversion lemmas; could we avoid some of them
     if we stick to some form? *)

Theorem b2w_11:
  b2w x = b2w y ⇔ x = y
Proof
  simp [b2w_ite] >> every_case_tac >> simp []
QED

Theorem b2n_ite:
  (if b then 0 else 1) = b2n ¬b
Proof
  IF_CASES_TAC >> simp [b2n_def]
QED

(* TODO This seems worse than b2w_ite *)
Theorem b2w_b2n:
  (if b2w b = 0w then 0n else 1) = b2n b
Proof
  Cases_on ‘b’ >> simp [b2w_def, b2n_def]
QED

Theorem w2n_b2w:
  w2n (b2w b) = b2n b
Proof
  Cases_on ‘b’ >> simp [b2w_def, b2n_def]
QED

Theorem n2w_b2n:
  n2w (b2n x) = b2w x
Proof
  Cases_on ‘x’ >> simp [b2n_def, b2w_def]
QED

Theorem WORD_NEG1_MUL_NOT:
  -1w * x  = ¬(x + -1w)
Proof
  simp [WORD_NOT, WORD_LEFT_ADD_DISTRIB]
QED

Theorem single_sub_0w_co[local]:
  single_sub (x: α word) 0w ci = (r, co)
  ⇒
  r = (x + -1w + b2w ci) ∧
  co = (dimword (:α) ≤ w2n x + w2n (-1w :α word) + b2n ci)
Proof
  strip_tac >> gvs [single_sub_def, single_add_def]
QED

Theorem single_add_0w_co[local]:
  single_add (x: α word) 0w ci = (r, co)
  ⇒
  r = (x + b2w ci) ∧
  co = (dimword (:α) ≤ w2n x + b2n ci)
Proof
  strip_tac >> gvs [single_add_def]
QED

(* TODO move *)
(*
Theorem el_addr_add:
  n2w n * bytes_in_word + el_addr a i = el_addr a (i + n)
Proof
  simp [el_addr_def, GSYM word_add_n2w, WORD_LEFT_ADD_DISTRIB]
QED
*)

Theorem el_addr_0:
  el_addr z 0 = z
Proof
  simp [el_addr_def]
QED

Theorem el_addr_SUC:
  el_addr a (SUC i) = el_addr (a + bytes_in_word) i
Proof
  simp [el_addr_def, ADD1, GSYM word_add_n2w, WORD_LEFT_ADD_DISTRIB]
QED

Theorem el_addr_el_addr:
  el_addr (el_addr a i) j = el_addr a (i + j)
Proof
  simp [el_addr_def, GSYM word_add_n2w, WORD_LEFT_ADD_DISTRIB]
QED

(* Allows us to treat reading at a specific location as reading the first
   element as that location. *)
Theorem el_addr_intro:
  el_addr a i = el_addr (el_addr a i) 0
Proof
  simp [el_addr_el_addr]
QED

(* TODO move *)
Theorem el_addr_sub:
  n ≤ i ⇒ -n2w n * bytes_in_word + el_addr a i = el_addr a (i - n)
Proof
  simp [el_addr_def, n2w_sub, WORD_LEFT_ADD_DISTRIB]
QED

(* TODO Move? *)
Theorem LENGTH_mw_and:
  ∀xs ys. LENGTH (mw_and xs ys) = MIN (LENGTH xs) (LENGTH ys)
Proof
  recInduct mw_and_ind >> rw [mw_and_def, MIN_DEF]
QED

(** Pancake semantics rewrites ************************************************)

(** misc **********************************************************************)

Theorem FLOOKUP_res_var_neq[local]:
  n' ≠ n ⇒ FLOOKUP (res_var s (n, opt)) n' = FLOOKUP s n'
Proof
  Cases_on ‘opt’ >> rw [res_var_def, FLOOKUP_SIMP, DOMSUB_FLOOKUP_NEQ]
QED

Theorem FLOOKUP_res_var:
  FLOOKUP (res_var s (n, NONE))   n = NONE ∧
  FLOOKUP (res_var s (n, SOME v)) n = SOME v
Proof
  simp [res_var_def, FLOOKUP_SIMP]
QED

(*
Theorem FLOOKUP_set_var_neq[local]:
  n' ≠ n ⇒ FLOOKUP (set_var n value s).locals n' = FLOOKUP s.locals n'
Proof
  simp [set_var_def, FLOOKUP_SIMP]
QED
*)

Theorem FLOOKUP_set_var:
  FLOOKUP (set_var n value s).locals n = SOME value
Proof
  simp [set_var_def, FLOOKUP_SIMP]
QED

Theorem shape_of_Val:
  shape_of (Val x) = One
Proof
  simp [shape_of_def]
QED

Theorem shape_of_RStruct_One_One:
  shape_of (RStruct [Val x; Val y]) = Comb [One; One]
Proof
  simp [shape_of_def]
QED

(* TODO maybe we should put this into the simp set that is automatically applied? *)
Theorem set_var_record:
  (set_var v value s).clock = s.clock ∧
  (set_var v value s).memaddrs = s.memaddrs ∧
  (set_var v value s).memory = s.memory ∧
  (set_var v value s).globals = s.globals ∧
  (set_var v value s).code = s.code ∧
  (set_var v value s).eshapes = s.eshapes ∧
  (set_var v value s).sh_memaddrs = s.sh_memaddrs ∧
  (set_var v value s).be = s.be ∧
  (set_var v value s).ffi = s.ffi ∧
  (set_var v value s).base_addr = s.base_addr ∧
  (set_var v value s).top_addr = s.top_addr ∧
  (set_var v value s).structs = s.structs
Proof
  simp [set_var_def]
QED


(* TODO maybe we should put this into the simp set that is automatically applied? *)
Theorem dec_clock_record:
  (dec_clock s).locals = s.locals ∧
  (dec_clock s).memaddrs = s.memaddrs ∧
  (dec_clock s).memory = s.memory ∧
  (dec_clock s).globals = s.globals ∧
  (dec_clock s).code = s.code ∧
  (dec_clock s).eshapes = s.eshapes ∧
  (dec_clock s).sh_memaddrs = s.sh_memaddrs ∧
  (dec_clock s).be = s.be ∧
  (dec_clock s).ffi = s.ffi ∧
  (dec_clock s).base_addr = s.base_addr ∧
  (dec_clock s).top_addr = s.top_addr ∧
  (dec_clock s).structs = s.structs
Proof
  simp [dec_clock_def]
QED

(** eval **********************************************************************)

Theorem eval_Const:
  eval s (Const i) = SOME (Val (i2w i))
Proof
  simp [eval_def]
QED

Theorem eval_RStruct_One_One:
  r = RStruct [xv; yv] ∧
  eval s x = SOME xv ∧
  eval s y = SOME yv
  ⇒
  eval s (RStruct [x; y]) = SOME r
Proof
  simp [eval_def]
QED

Theorem eval_Var_Local:
  eval s (Var Local n) = FLOOKUP s.locals n
Proof
  simp [eval_def]
QED

Theorem eval_RField_Var_Local:
  FLOOKUP s.locals n = SOME (RStruct vs) ∧
  LLOOKUP vs i = SOME r
  ⇒
  eval s (RField i (Var Local n)) = SOME r
Proof
  simp [eval_def, LLOOKUP_THM]
QED

Theorem eval_BytesInWord:
  eval s BytesInWord = SOME (Val bytes_in_word)
Proof
  simp [eval_def]
QED

Theorem eval_Op_And_SOME:
  r = Val (v₁ && v₂) ∧
  eval s x₁ = SOME (Val v₁) ∧
  eval s x₂ = SOME (Val v₂)
  ⇒
  eval s (Op And [x₁; x₂]) = SOME r
Proof
  simp [eval_def, word_op_def]
QED

Theorem eval_Op_Or_SOME:
  r = Val (v₁ || v₂) ∧
  eval s x₁ = SOME (Val v₁) ∧
  eval s x₂ = SOME (Val v₂)
  ⇒
  eval s (Op Or [x₁; x₂]) = SOME r
Proof
  simp [eval_def, word_op_def]
QED

Theorem eval_Op_Sub_SOME:
  r = Val (v₁ - v₂) ∧
  eval s x₁ = SOME (Val v₁) ∧
  eval s x₂ = SOME (Val v₂)
  ⇒
  eval s (Op Sub [x₁; x₂]) = SOME r
Proof
  simp [eval_def, word_op_def]
QED

Theorem eval_Op_Add_SOME:
  r = Val (v₁ + v₂) ∧
  eval s x₁ = SOME (Val v₁) ∧
  eval s x₂ = SOME (Val v₂)
  ⇒
  eval s (Op Add [x₁; x₂]) = SOME r
Proof
  simp [eval_def, word_op_def]
QED

Theorem eval_Op_BitwiseNot_SOME:
  r = (Val ¬v₁) ∧
  eval s x₁ = SOME (Val (v₁: α word))
  ⇒
  eval s (Op Xor [x₁; Const (-1)]) = SOME r
Proof
  simp [eval_def, word_op_def, i2w_minus_1]
QED

Theorem eval_Panop_Mul_SOME:
  eval s x₁ = SOME (Val v₁) ∧
  eval s x₂ = SOME (Val v₂) ∧
  r = Val (v₁ * v₂)
  ⇒
  eval s (Panop Mul [x₁; x₂]) = SOME r
Proof
  simp [eval_def, pan_op_def]
QED

Theorem eval_Cmp_NotEqual_SOME:
  eval s e₁ = SOME (Val v₁) ∧
  eval s e₂ = SOME (Val v₂)
  ⇒
  eval s (Cmp NotEqual e₁ e₂) = SOME (Val (if v₁ ≠ v₂ then 1w else 0w))
Proof
  simp [eval_def, asmTheory.word_cmp_def]
QED

Theorem eval_Cmp_NotLower_SOME:
  eval s e₁ = SOME (Val v₁) ∧
  eval s e₂ = SOME (Val v₂) ∧
  (w = if v₂ ≤₊ v₁ then 1w else 0w)
  ⇒
  eval s (Cmp NotLower e₁ e₂) = SOME (Val w)
Proof
  simp [eval_def, asmTheory.word_cmp_def, WORD_NOT_LOWER]
QED

Theorem eval_Load_One_Local_SOME:
  FLOOKUP s.locals n = SOME (Val v) ∧
  s.memory v = SOME w ∧
  r = Val w ∧
  v ∈ s.memaddrs
  ⇒
  eval s (Load One (Var Local n)) = SOME r
Proof
  simp [eval_def, mem_load_def, is_wf_shape_def]
QED

(* TODO For our evaluate and eval lemmas, would it make more sense to first
   do the side-conditions, and then at the end have the .. = ..? *)

(** evaluate ******************************************************************)

Theorem evaluate_Annot:
  evaluate (Annot s₁ s₂, s) = (NONE, s)
Proof
  simp [evaluate_def]
QED

Theorem evaluate_Seq_Annot_Left:
  evaluate (Seq (Annot s₁ s₂) c, s) = evaluate (c, s)
Proof
  simp [evaluate_def]
QED

Theorem evaluate_Seq_Annot_Right:
  evaluate (Seq c (Annot s₁ s₂), s) = evaluate (c, s)
Proof
  simp [evaluate_def]
  >> rpt (pairarg_tac >> gvs [])
  >> IF_CASES_TAC >> simp []
QED


Theorem evaluate_Seq_assoc:
  evaluate (Seq (Seq s₁ s₂) (Seq s₃ s₄), s) =
  evaluate (Seq s₁ (Seq s₂ (Seq s₃ s₄)), s)
Proof
  simp [evaluate_def]
  >> rpt (pairarg_tac >> gvs [])
  >> rpt (IF_CASES_TAC >> gvs [])
QED

Theorem evaluate_While_False_NONE:
  eval s e = SOME (Val w) ∧
  w = (0w :α word) ∧
  res = NONE ∧
  s' = s
  ⇒
  evaluate (While e c,s) = (NONE, s')
Proof
  rw [] >> simp [Once evaluate_def]
QED

Theorem evaluate_While_True:
  eval s e = SOME (Val w) ∧
  w ≠ (0w :α word) ∧
  s.clock ≠ 0 ∧
  evaluate (c, dec_clock s) = (res, s₁) ∧
  (case res of
   | SOME Continue => evaluate (While e c, s₁) = (res₁, s₂)
   | NONE => evaluate (While e c, s₁) = (res₁, s₂)
   | SOME Break => (NONE, s₁) = (res₁, s₂)
   | _ => (res, s₁) = (res₁, s₂))
  ⇒
  evaluate (While e c,s) = (res₁, s₂)
Proof
  rw [] >> simp [Once evaluate_def]
  >> CASE_TAC >> gvs []
  >> CASE_TAC >> gvs []
QED

(*
Theorem evaluate_While_True_NONE:
  eval s e = SOME (Val w) ∧
  w ≠ (0w :α word) ∧
  s.clock ≠ 0 ∧
  evaluate (c, dec_clock s) = (res, s₁) ∧
  (case res of
   | SOME Continue => evaluate (While e c, s₁) = (NONE, s₂)
   | NONE => evaluate (While e c, s₁) = (NONE, s₂)
   | SOME Break => s₁ = s₂
   | _ => F) ∧
  evaluate (While e c, s₁) = (NONE, s₂)
  ⇒
  evaluate (While e c,s) = (NONE, s₂)
Proof
  rw [] >> simp [Once evaluate_def]
  >> CASE_TAC >> gvs []
  >> CASE_TAC >> gvs []
QED

Theorem evaluate_While_NONE:
  0 < s.clock ∧
  eval s e = SOME (Val (i2w i: α word)) ∧
  (if i2w i = (0w: α word) then s = s₂
   else
     evaluate (Seq Tick c, s) = (res, s₁) ∧
     (case res of
      | SOME Continue => evaluate (While e c, s₁) = (NONE, s₂)
      | NONE => evaluate (While e c, s₁) = (NONE, s₂)
      | SOME Break => s₁ = s₂
      | _ => F)) ⇒
  evaluate (While e c,s) = (NONE, s₂)
Proof
  simp [Once evaluate_def]
  >> simp [Once evaluate_def]
  >> IF_CASES_TAC
  >> strip_tac >> gvs []
  >> simp [Once evaluate_def]
  >> qabbrev_tac ‘hidden = While e c’
  >> CASE_TAC >> gvs []
  >> CASE_TAC >> gvs []
QED

Theorem evaluate_While_NONE:
  eval s e = SOME (Val (i2w i)) ∧
  evaluate (If (Const i) (Seq Tick (Seq c (While e c))) Skip, s) = (NONE, s')
  ⇒
  evaluate (While e c,s) = (NONE, s')
Proof
  once_rewrite_tac [evaluate_def]
  >> qabbrev_tac ‘hidden = While e c’
  >> simp []
  >> reverse IF_CASES_TAC >> gvs []
  >- simp [evaluate_def]
  >> simp [evaluate_def]
  >> rpt (pairarg_tac >> gvs [])
  >> Cases_on ‘s.clock = 0’ >> gvs []
  >> IF_CASES_TAC >> gvs []
QED
*)

Theorem evaluate_If:
  eval s e = SOME (Val w) ∧
  w = i2w i ∧
  evaluate (If (Const i) c1 c2,s) = (res, s')
  ⇒
  evaluate (If e c1 c2,s) = (res, s')
Proof
  once_rewrite_tac [evaluate_def] >> simp [eval_Const]
QED

Theorem evaluate_Dec_no_error:
  eval s e = SOME value ∧
  shape = shape_of value ∧
  evaluate (prog,s with locals := s.locals |+ (v,value)) = (res,s₁) ∧
  (s₂ = s₁ with locals := res_var s₁.locals (v, FLOOKUP s.locals v))
  ⇒
  evaluate (Dec v shape e prog, s) = (res, s₂)
Proof
  rw [] >> simp [Once evaluate_def]
QED

Theorem evaluate_Seq:
  evaluate (c₁, s) = (res, s₁) ∧
  (if res = NONE
   then evaluate (c₂, s₁) = (res₁, s₂)
   else (res₁, s₂) = (res, s₁))
  ⇒
  evaluate (Seq c₁ c₂, s) = (res₁, s₂)
Proof
  rw [] >> simp [evaluate_def]
QED

Theorem evaluate_Store_Local_NONE:
  res = NONE ∧
  s' = s with memory := s.memory⦇addr ↦ SOME v⦈ ∧
  FLOOKUP s.locals dst = SOME (Val addr) ∧
  addr ∈ s.memaddrs ∧
  eval s e = SOME (Val v)
  ⇒
  evaluate (Store (Var Local dst) e, s) = (res, s')
Proof
  simp [evaluate_def, flatten_def, mem_stores_def, mem_store_def,
        eval_Var_Local]
QED

Theorem evaluate_Assign_Local:
  res = NONE ∧
  s' = s with locals := s.locals⟨dst ↦ value⟩ ∧
  eval s src = SOME value ∧
  FLOOKUP s.locals dst = SOME old_value ∧
  shape_of value = shape_of old_value
  ⇒
  evaluate ((Assign Local dst src), s) = (res, s')
Proof
  simp [evaluate_def, is_valid_value_def, set_var_def]
QED

Theorem evaluate_Primitive_AddCarry:
  res = NONE ∧
  s' =
    s with locals :=
      s.locals⟨
       dst ↦
       (RStruct
          [Val (n2w add_res : α word);
           Val (if dimword (:α) ≤ add_res then 1w else 0w)])⟩ ∧
  eval s l = SOME (Val lv) ∧
  eval s r = SOME (Val rv) ∧
  eval s ci = SOME (Val civ) ∧
  FLOOKUP s.locals dst = SOME old_value ∧
  shape_of old_value = Comb [One; One] ∧
  add_res = w2n lv + w2n rv + (if civ = 0w then 0 else 1)
  ⇒
  evaluate (Primitive dst AddCarry [l; r; ci], s) = (res, s')
Proof
  simp [evaluate_def, pan_primop_def, isVal_def, theVal_def,
        is_valid_value_def, word_add_carry_def, set_var_def,
        shape_of_RStruct_One_One]
QED

Theorem evaluate_Tick_NONE:
  res = NONE ∧
  s' = dec_clock s ∧  (* NOTE we are using this form for easier matching of the rules *)
  s.clock ≠ 0
  ⇒
  evaluate (Tick, s) = (res, s')
Proof
  simp [evaluate_def]
QED

Theorem evaluate_Break:
  res = SOME Break ∧ s' = s
  ⇒
  evaluate (Break, s) = (res, s')
Proof
  simp [evaluate_def]
QED

Theorem evaluate_Return_no_error:
  eval s e = SOME value ∧
  size_of_sh_with_ctxt s.structs (shape_of value) ≤ 32 ∧
  res = SOME (Return value) ∧
  s' = empty_locals s
  ⇒
  evaluate (Return e, s) = (res, s')
Proof
  simp [evaluate_def]
QED

(* TODO Generalize to arbitrary number of arguments *)
Theorem evaluate_DecCall_NONE_2:
  eval s arg₀ = SOME argv₀ ∧
  eval s arg₁ = SOME argv₁ ∧
  lookup_code s.code fname [argv₀; argv₁] =
    SOME (prog, newlocals, return_sh) ∧
  s.clock ≠ 0 ∧
  evaluate (prog, (dec_clock s) with locals:= newlocals) = (res₁, s₁) ∧
  (case res₁ of
   | SOME (Return retv) =>
       if shape_of retv = shape ∧ shape_of retv = return_sh then
         evaluate (prog1, set_var rt retv (s₁ with locals := s.locals)) = (res₂, s₂) ∧
         res = res₂ ∧
         s' = s₂ with locals := res_var s₂.locals (rt, FLOOKUP s.locals rt)
       else res = SOME Error ∧ s' = s₁
   | SOME (Exception _ _) =>
       res = res₁ ∧ s' = empty_locals s₁
   | NONE => res = SOME Error ∧ s' = s₁
   | SOME Break => res = SOME Error ∧ s' = s₁
   | SOME Continue => res = SOME Error ∧ s' = s₁
   | _ => res = res₁ ∧ s' = empty_locals s₁)
  ⇒
  evaluate (DecCall rt shape fname [arg₀; arg₁] prog1, s) = (res, s')
Proof
  rw [evaluate_def]
  >> CASE_TAC >> gvs []
  >> CASE_TAC >> gvs []
  >> IF_CASES_TAC >> gvs []
  >> rpt (pairarg_tac >> gvs [])
QED

(* TODO Generalize to arbitrary number of arguments *)
Theorem evaluate_DecCall_NONE_4:
  eval s arg₀ = SOME argv₀ ∧
  eval s arg₁ = SOME argv₁ ∧
  eval s arg₂ = SOME argv₂ ∧
  eval s arg₃ = SOME argv₃ ∧
  lookup_code s.code fname [argv₀; argv₁; argv₂; argv₃] =
    SOME (prog, newlocals, return_sh) ∧
  s.clock ≠ 0 ∧
  evaluate (prog, (dec_clock s) with locals:= newlocals) = (res₁, s₁) ∧
  (case res₁ of
   | SOME (Return retv) =>
       if shape_of retv = shape ∧ shape_of retv = return_sh then
         evaluate (prog1, set_var rt retv (s₁ with locals := s.locals)) = (res₂, s₂) ∧
         res = res₂ ∧
         s' = s₂ with locals := res_var s₂.locals (rt, FLOOKUP s.locals rt)
       else res = SOME Error ∧ s' = s₁
   | SOME (Exception _ _) =>
       res = res₁ ∧ s' = empty_locals s₁
   | NONE => res = SOME Error ∧ s' = s₁
   | SOME Break => res = SOME Error ∧ s' = s₁
   | SOME Continue => res = SOME Error ∧ s' = s₁
   | _ => res = res₁ ∧ s' = empty_locals s₁)
  ⇒
  evaluate (DecCall rt shape fname [arg₀; arg₁; arg₂; arg₃] prog1, s) = (res, s')
Proof
  rw [evaluate_def]
  >> CASE_TAC >> gvs []
  >> CASE_TAC >> gvs []
  >> IF_CASES_TAC >> gvs []
  >> rpt (pairarg_tac >> gvs [])
QED

(* TODO Generalize to arbitrary number of arguments *)
Theorem evaluate_DecCall_NONE_5:
  eval s arg₀ = SOME argv₀ ∧
  eval s arg₁ = SOME argv₁ ∧
  eval s arg₂ = SOME argv₂ ∧
  eval s arg₃ = SOME argv₃ ∧
  eval s arg₄ = SOME argv₄ ∧
  lookup_code s.code fname [argv₀; argv₁; argv₂; argv₃; argv₄] =
    SOME (prog, newlocals, return_sh) ∧
  s.clock ≠ 0 ∧
  evaluate (prog, (dec_clock s) with locals:= newlocals) = (res₁, s₁) ∧
  (case res₁ of
   | SOME (Return retv) =>
       if shape_of retv = shape ∧ shape_of retv = return_sh then
         evaluate (prog1, set_var rt retv (s₁ with locals := s.locals)) = (res₂, s₂) ∧
         res = res₂ ∧
         s' = s₂ with locals := res_var s₂.locals (rt, FLOOKUP s.locals rt)
       else res = SOME Error ∧ s' = s₁
   | SOME (Exception _ _) =>
       res = res₁ ∧ s' = empty_locals s₁
   | NONE => res = SOME Error ∧ s' = s₁
   | SOME Break => res = SOME Error ∧ s' = s₁
   | SOME Continue => res = SOME Error ∧ s' = s₁
   | _ => res = res₁ ∧ s' = empty_locals s₁)
  ⇒
  evaluate (DecCall rt shape fname [arg₀; arg₁; arg₂; arg₃; arg₄] prog1, s) = (res, s')
Proof
  rw [evaluate_def]
  >> CASE_TAC >> gvs []
  >> CASE_TAC >> gvs []
  >> IF_CASES_TAC >> gvs []
  >> rpt (pairarg_tac >> gvs [])
QED

(* TODO Generalize to arbitrary number of arguments *)
(* TODO Generalize to deal with exception handler (SOME) *)
Theorem evaluate_StandAloneCall_NONE_4:
  eval s arg₀ = SOME argv₀ ∧
  eval s arg₁ = SOME argv₁ ∧
  eval s arg₂ = SOME argv₂ ∧
  eval s arg₃ = SOME argv₃ ∧
  lookup_code s.code fname [argv₀; argv₁; argv₂; argv₃] =
    SOME (prog, newlocals, return_sh) ∧
  s.clock ≠ 0 ∧
  evaluate (prog, (dec_clock s) with locals:= newlocals) = (res₁, s₁) ∧
  (case res₁ of
   | SOME (Return retv) =>
       if shape_of retv ≠ return_sh
       then res = SOME Error ∧ s' = s₁
       else res = NONE ∧ s' = (s₁ with locals := s.locals)
   | SOME (Exception _ _) =>
       res = res₁ ∧ s' = empty_locals s₁
   | NONE => res = SOME Error ∧ s' = s₁
   | SOME Break => res = SOME Error ∧ s' = s₁
   | SOME Continue => res = SOME Error ∧ s' = s₁
   | _ => res = res₁ ∧ s' = empty_locals s₁)
  ⇒
  evaluate (StandAloneCall NONE fname [arg₀; arg₁; arg₂; arg₃], s) = (res, s')
Proof
  rw [evaluate_def]
  >> CASE_TAC >> gvs []
  >> CASE_TAC >> gvs []
  >> IF_CASES_TAC >> gvs []
QED

Theorem evaluate_StandAloneCall_NONE_5:
  eval s arg₀ = SOME argv₀ ∧
  eval s arg₁ = SOME argv₁ ∧
  eval s arg₂ = SOME argv₂ ∧
  eval s arg₃ = SOME argv₃ ∧
  eval s arg₄ = SOME argv₄ ∧
  lookup_code s.code fname [argv₀; argv₁; argv₂; argv₃; argv₄] =
    SOME (prog, newlocals, return_sh) ∧
  s.clock ≠ 0 ∧
  evaluate (prog, (dec_clock s) with locals:= newlocals) = (res₁, s₁) ∧
  (case res₁ of
   | SOME (Return retv) =>
       if shape_of retv ≠ return_sh
       then res = SOME Error ∧ s' = s₁
       else res = NONE ∧ s' = (s₁ with locals := s.locals)
   | SOME (Exception _ _) =>
       res = res₁ ∧ s' = empty_locals s₁
   | NONE => res = SOME Error ∧ s' = s₁
   | SOME Break => res = SOME Error ∧ s' = s₁
   | SOME Continue => res = SOME Error ∧ s' = s₁
   | _ => res = res₁ ∧ s' = empty_locals s₁)
  ⇒
  evaluate (StandAloneCall NONE fname [arg₀; arg₁; arg₂; arg₃; arg₄], s) =
    (res, s')
Proof
  rw [evaluate_def]
  >> CASE_TAC >> gvs []
  >> CASE_TAC >> gvs []
  >> IF_CASES_TAC >> gvs []
QED

Theorem evaluate_StandAloneCall_NONE_6:
  eval s arg₀ = SOME argv₀ ∧
  eval s arg₁ = SOME argv₁ ∧
  eval s arg₂ = SOME argv₂ ∧
  eval s arg₃ = SOME argv₃ ∧
  eval s arg₄ = SOME argv₄ ∧
  eval s arg₅ = SOME argv₅ ∧
  lookup_code s.code fname [argv₀; argv₁; argv₂; argv₃; argv₄; argv₅] =
    SOME (prog, newlocals, return_sh) ∧
  s.clock ≠ 0 ∧
  evaluate (prog, (dec_clock s) with locals:= newlocals) = (res₁, s₁) ∧
  (case res₁ of
   | SOME (Return retv) =>
       if shape_of retv ≠ return_sh
       then res = SOME Error ∧ s' = s₁
       else res = NONE ∧ s' = (s₁ with locals := s.locals)
   | SOME (Exception _ _) =>
       res = res₁ ∧ s' = empty_locals s₁
   | NONE => res = SOME Error ∧ s' = s₁
   | SOME Break => res = SOME Error ∧ s' = s₁
   | SOME Continue => res = SOME Error ∧ s' = s₁
   | _ => res = res₁ ∧ s' = empty_locals s₁)
  ⇒
  evaluate (StandAloneCall NONE fname [arg₀; arg₁; arg₂; arg₃; arg₄; arg₅], s) =
    (res, s')
Proof
  rw [evaluate_def]
  >> CASE_TAC >> gvs []
  >> CASE_TAC >> gvs []
  >> IF_CASES_TAC >> gvs []
QED

Theorem evaluate_StandAloneCall_NONE_8:
  eval s arg₀ = SOME argv₀ ∧
  eval s arg₁ = SOME argv₁ ∧
  eval s arg₂ = SOME argv₂ ∧
  eval s arg₃ = SOME argv₃ ∧
  eval s arg₄ = SOME argv₄ ∧
  eval s arg₅ = SOME argv₅ ∧
  eval s arg₆ = SOME argv₆ ∧
  eval s arg₇ = SOME argv₇ ∧
  lookup_code s.code fname [argv₀; argv₁; argv₂; argv₃; argv₄; argv₅; argv₆; argv₇] =
    SOME (prog, newlocals, return_sh) ∧
  s.clock ≠ 0 ∧
  evaluate (prog, (dec_clock s) with locals:= newlocals) = (res₁, s₁) ∧
  (case res₁ of
   | SOME (Return retv) =>
       if shape_of retv ≠ return_sh
       then res = SOME Error ∧ s' = s₁
       else res = NONE ∧ s' = (s₁ with locals := s.locals)
   | SOME (Exception _ _) =>
       res = res₁ ∧ s' = empty_locals s₁
   | NONE => res = SOME Error ∧ s' = s₁
   | SOME Break => res = SOME Error ∧ s' = s₁
   | SOME Continue => res = SOME Error ∧ s' = s₁
   | _ => res = res₁ ∧ s' = empty_locals s₁)
  ⇒
  evaluate (StandAloneCall NONE fname
              [arg₀; arg₁; arg₂; arg₃; arg₄; arg₅; arg₆; arg₇], s) = (res, s')
Proof
  rw [evaluate_def]
  >> CASE_TAC >> gvs []
  >> CASE_TAC >> gvs []
  >> IF_CASES_TAC >> gvs []
QED

(* TODO Generalize to deal with exception handler (SOME) *)
(* TODO Generalize to arbitrary number of arguments *)
Theorem evaluate_AssignCall_NONE_2:
  eval s arg₀ = SOME argv₀ ∧
  eval s arg₁ = SOME argv₁ ∧
  lookup_code s.code fname [argv₀; argv₁] =
    SOME (prog, newlocals, return_sh) ∧
  s.clock ≠ 0 ∧
  evaluate (prog, (dec_clock s) with locals:= newlocals) = (res₁, s₁) ∧
  (case res₁ of
   | SOME (Return retv) =>
       if shape_of retv = return_sh ∧ is_valid_value s rk rt retv
       then res = NONE ∧ s' = set_kvar rk rt retv (s₁ with locals := s.locals)
       else res = SOME Error ∧ s' = s₁
   | SOME (Exception _ _) =>
       res = res₁ ∧ s' = empty_locals s₁
   | NONE => res = SOME Error ∧ s' = s₁
   | SOME Break => res = SOME Error ∧ s' = s₁
   | SOME Continue => res = SOME Error ∧ s' = s₁
   | _ => res = res₁ ∧ s' = empty_locals s₁)
  ⇒
  evaluate (AssignCall (rk,rt) NONE fname [arg₀; arg₁], s) = (res, s')
Proof
  rw [evaluate_def]
  >> CASE_TAC >> gvs []
  >> CASE_TAC >> gvs []
  >> IF_CASES_TAC >> gvs []
  >> IF_CASES_TAC >> gvs []
QED

Theorem evaluate_AssignCall_NONE_5:
  eval s arg₀ = SOME argv₀ ∧
  eval s arg₁ = SOME argv₁ ∧
  eval s arg₂ = SOME argv₂ ∧
  eval s arg₃ = SOME argv₃ ∧
  eval s arg₄ = SOME argv₄ ∧
  lookup_code s.code fname [argv₀; argv₁; argv₂; argv₃; argv₄] =
    SOME (prog, newlocals, return_sh) ∧
  s.clock ≠ 0 ∧
  evaluate (prog, (dec_clock s) with locals:= newlocals) = (res₁, s₁) ∧
  (case res₁ of
   | SOME (Return retv) =>
       if shape_of retv = return_sh ∧ is_valid_value s rk rt retv
       then res = NONE ∧ s' = set_kvar rk rt retv (s₁ with locals := s.locals)
       else res = SOME Error ∧ s' = s₁
   | SOME (Exception _ _) =>
       res = res₁ ∧ s' = empty_locals s₁
   | NONE => res = SOME Error ∧ s' = s₁
   | SOME Break => res = SOME Error ∧ s' = s₁
   | SOME Continue => res = SOME Error ∧ s' = s₁
   | _ => res = res₁ ∧ s' = empty_locals s₁)
  ⇒
  evaluate (AssignCall (rk,rt) NONE fname [arg₀; arg₁; arg₂; arg₃; arg₄], s) = (res, s')
Proof
  rw [evaluate_def]
  >> CASE_TAC >> gvs []
  >> CASE_TAC >> gvs []
  >> IF_CASES_TAC >> gvs []
  >> IF_CASES_TAC >> gvs []
QED

(* TODO Generalize to arbitrary number of arguments *)
Theorem evaluate_TailCall_NONE_3:
  eval s arg₀ = SOME argv₀ ∧
  eval s arg₁ = SOME argv₁ ∧
  eval s arg₂ = SOME argv₂ ∧
  lookup_code s.code fname [argv₀; argv₁; argv₂] =
    SOME (prog, newlocals, return_sh) ∧
  s.clock ≠ 0 ∧
  evaluate (prog, (dec_clock s) with locals:= newlocals) = (res₁, s₁) ∧
  (case res₁ of
   | SOME (Return retv) =>
       if shape_of retv ≠ return_sh
       then res = SOME Error ∧ s' = s₁
       else res = res₁ ∧ s' = empty_locals s₁
   | SOME (Exception _ _) =>
       res = res₁ ∧ s' = empty_locals s₁
   | NONE => res = SOME Error ∧ s' = s₁
   | SOME Break => res = SOME Error ∧ s' = s₁
   | SOME Continue => res = SOME Error ∧ s' = s₁
   | _ => res = res₁ ∧ s' = empty_locals s₁)
  ⇒
  evaluate (TailCall fname [arg₀; arg₁; arg₂], s) = (res, s')
Proof
  rw [evaluate_def]
  >> CASE_TAC >> gvs []
  >> CASE_TAC >> gvs []
  >> IF_CASES_TAC >> gvs []
QED

Theorem evaluate_TailCall_NONE_5:
  eval s arg₀ = SOME argv₀ ∧
  eval s arg₁ = SOME argv₁ ∧
  eval s arg₂ = SOME argv₂ ∧
  eval s arg₃ = SOME argv₃ ∧
  eval s arg₄ = SOME argv₄ ∧
  lookup_code s.code fname [argv₀; argv₁; argv₂; argv₃; argv₄] =
    SOME (prog, newlocals, return_sh) ∧
  s.clock ≠ 0 ∧
  evaluate (prog, (dec_clock s) with locals:= newlocals) = (res₁, s₁) ∧
  (case res₁ of
   | SOME (Return retv) =>
       if shape_of retv ≠ return_sh
       then res = SOME Error ∧ s' = s₁
       else res = res₁ ∧ s' = empty_locals s₁
   | SOME (Exception _ _) =>
       res = res₁ ∧ s' = empty_locals s₁
   | NONE => res = SOME Error ∧ s' = s₁
   | SOME Break => res = SOME Error ∧ s' = s₁
   | SOME Continue => res = SOME Error ∧ s' = s₁
   | _ => res = res₁ ∧ s' = empty_locals s₁)
  ⇒
  evaluate (TailCall fname [arg₀; arg₁; arg₂; arg₃; arg₄], s) = (res, s')
Proof
  rw [evaluate_def]
  >> CASE_TAC >> gvs []
  >> CASE_TAC >> gvs []
  >> IF_CASES_TAC >> gvs []
QED

(** lookup_code ***************************************************************)

Theorem lookup_code_SOME:
  FLOOKUP code fname = SOME (vshapes, prog, rshape) ∧
  ALL_DISTINCT (MAP FST vshapes) ∧
  LIST_REL (\vshape arg. SND vshape = shape_of arg) vshapes args ∧
  res = SOME (prog, FEMPTY |++ ZIP (MAP FST vshapes,args), rshape)
  ⇒
  lookup_code code fname args = res
Proof
  simp [lookup_code_def]
QED


(** Pancake implementation ****************************************************)

(* Pancake woes
  - Pancake parser is not very fast
  - Error messages are not very good
  - What if I don't want to return anything?
  - nested else-if?
*)

(* Following copied from panConcreteExamples*)

local
  val f =
    List.mapPartial
       (fn s => case remove_whitespace s of "" => NONE | x => SOME x) o
    String.tokens (fn c => c = #"\n")
in
  fun quote_to_strings q =
    f (Portable.quote_to_string (fn _ => raise General.Bind) q)
end

fun parse_pancake q =
  let
    val code = quote_to_strings q |> String.concatWith "\n" |> fromMLstring
  in
    EVAL “parse_topdecs_to_ast ^code” |> concl |> rand |> rand
  end

(* TODO rewrite this slop properly *)
fun get_function name prog =
  let
    val target = ``strlit ^(stringSyntax.fromMLstring name)``
    fun field_of fld r =
      Option.map snd
        (List.find (fn (f, _) => f = fld) (snd (TypeBase.dest_record r)))
    fun is_named d =
      (case strip_comb d of
         (c, [r]) =>
           fst (dest_const c) = "Function" andalso
           (case field_of "name" r of
              SOME v => aconv v target
            | NONE => false)
       | _ => false)
      handle HOL_ERR _ => false
  in
    case List.find is_named (fst (listSyntax.dest_list prog)) of
      SOME d => d
    | NONE => raise mk_HOL_ERR "get_function" "get_function"
                      ("no function named " ^ name)
  end;

(* TODO rewrite this slop properly *)
fun get_field fld name prog =
  let
    val (_, args) = strip_comb (get_function name prog)
    val r = case args of
              [r] => r
            | _ => raise mk_HOL_ERR "get_field" "get_field" "unexpected shape"
  in
    case List.find (fn (f, _) => f = fld) (snd (TypeBase.dest_record r)) of
      SOME (_, v) => v
    | NONE => raise mk_HOL_ERR "get_field" "get_field" ("no field " ^ fld)
  end;

fun state_alpha ty =
  case dest_thy_type ty of
    {Thy = "panSem", Tyop = "state", Args = [a, _]} => a
  | _ => raise mk_HOL_ERR "bignum_and" "state_alpha" "not a panSem$state type";

Quote pan_playground = parse_pancake:
End

(* TODO Instead of returning something, return "nothing" *)
(* TODO go through Pancake code and see whether it could be improved with
   additions to Pancake *)
Quote and_prog = parse_pancake:
fun 1 copy_words(1 to, 1 from, 1 num) {
  while num {
    var 1 tmp = lds 1 from;
    st to, tmp;
    to   = to + @biw;
    from = from + @biw;
    num  = num - 1;
  }
  return 0;
}

(* Assumes xs points one past the end *)
fun 1 mw_fix_pan(1 xs_len, 1 xs) {
  while xs_len {
    xs = xs - @biw;
    var 1 t1 = lds 1 xs;
    if t1 {
      break;
    } else {
      xs_len = xs_len - 1;
    }
  }
  return xs_len;
}

fun 1 mw_and_pan(1 xs_len, 1 xs, 1 ys, 1 zs) {
  while xs_len {
    var 1 x = lds 1 xs;
    var 1 y = lds 1 ys;
    st zs, x & y;
    xs = xs + @biw;
    ys = ys + @biw;
    zs = zs + @biw;
    xs_len = xs_len - 1;
  }
  return 0;
}

fun 1 mwi_and_pos_neg_pan(1 c, 1 xs_len, 1 xs, 1 ys, 1 zs) {
  while xs_len {
    var 1 x = lds 1 xs;
    var 1 y = lds 1 ys;
    var {1,1} y1c1 = __add_with_carry__(y, -1, c);
    var 1 y2 = y1c1.0 ^ -1;
    st zs, x & y2;
    c = y1c1.1;
    xs = xs + @biw;
    ys = ys + @biw;
    zs = zs + @biw;
    xs_len = xs_len - 1;
  }
  return 0;
}

fun 1 mwi_and_neg_pos_pan(1 c, 1 xs_len, 1 xs, 1 ys_len, 1 ys, 1 zs) {
  while xs_len {
    var 1 x = lds 1 xs;
    var 1 y = lds 1 ys;
    var {1,1} x1c1 = __add_with_carry__(x, -1, c);
    var 1 x2 = x1c1.0 ^ -1;
    st zs, x2 & y;
    c = x1c1.1;
    xs = xs + @biw;
    ys = ys + @biw;
    zs = zs + @biw;
    xs_len = xs_len - 1;
    ys_len = ys_len - 1;
  }
  return copy_words(zs, ys, ys_len);
}

fun 1 mwi_and_neg_neg_pan(1 c, 1 d, 1 e, 1 xs_len, 1 xs, 1 ys_len, 1 ys, 1 zs) {
  while xs_len {
    var 1 x = lds 1 xs;
    var 1 y = lds 1 ys;
    var {1,1} x1c1 = __add_with_carry__(x, -1, c);
    var {1,1} y1d1 = __add_with_carry__(y, -1, d);
    var {1,1} z1e1 = __add_with_carry__(x1c1.0 | y1d1.0, 0, e);
    st zs, z1e1.0;
    c = x1c1.1;
    d = y1d1.1;
    e = z1e1.1;
    xs = xs + @biw;
    ys = ys + @biw;
    zs = zs + @biw;
    xs_len = xs_len - 1;
    ys_len = ys_len - 1;
  }
  while ys_len {
    var 1 y = lds 1 ys;
    var {1,1} y1d1 = __add_with_carry__(y, -1, d);
    var {1,1} z1e1 = __add_with_carry__(y1d1.0, 0, e);
    st zs, z1e1.0;
    d = y1d1.1;
    e = z1e1.1;
    ys = ys + @biw;
    zs = zs + @biw;
    ys_len = ys_len - 1;
  }
  st zs, e;
  return 0;
}

fun 1 mwi_and_neg_neg_fix_pan(1 xs_len, 1 xs, 1 ys_len, 1 ys, 1 zs) {
  mwi_and_neg_neg_pan(0, 0, 1, xs_len, xs, ys_len, ys, zs);
  var 1 zs_len = ys_len + 1;
  zs_len = mw_fix_pan(zs_len, zs + zs_len * @biw);
  return zs_len;
}

fun 1 mwi_and_neg_pos_fix_pan(1 xs_len, 1 xs, 1 ys_len, 1 ys, 1 zs) {
  mwi_and_neg_pos_pan(0, xs_len, xs, ys_len, ys, zs);
  var 1 zs_len = mw_fix_pan(ys_len, zs + ys_len * @biw);
  return zs_len;
}

fun 1 mwi_and_pos_neg_fix_pan(1 xs_len, 1 xs, 1 ys, 1 zs) {
  mwi_and_pos_neg_pan(0, xs_len, xs, ys, zs);
  var 1 zs_len = mw_fix_pan(xs_len, zs + xs_len * @biw);
  return zs_len;
}

fun 1 mw_and_fix_pan(1 xs_len, 1 xs, 1 ys, 1 zs) {
  mw_and_pan(xs_len, xs, ys, zs);
  var 1 zs_len = mw_fix_pan(xs_len, zs + xs_len * @biw);
  return zs_len;
}

fun {1,1} mwi_and_neg_neg_flip_fix_pan(1 xs_len, 1 xs, 1 ys_len, 1 ys, 1 zs) {
  if xs_len <=+ ys_len {
    var 1 zs_len = mwi_and_neg_neg_fix_pan(xs_len, xs, ys_len, ys, zs);
    return <1, zs_len>;
  } else {
    var 1 zs_len = mwi_and_neg_neg_fix_pan(ys_len, ys, xs_len, xs, zs);
    return <1, zs_len>;
  }
}

fun {1,1} mwi_and_mixed_fix_pan(1 xs_len, 1 xs, 1 ys_len, 1 ys, 1 zs) {
  if xs_len <=+ ys_len {
    var 1 zs_len = mwi_and_neg_pos_fix_pan(xs_len, xs, ys_len, ys, zs);
    return <0, zs_len>;
  } else {
    var 1 zs_len = mwi_and_pos_neg_fix_pan(ys_len, ys, xs, zs);
    return <0, zs_len>;
  }
}

fun {1,1} mw_and_flip_fix_pan(1 xs_len, 1 xs, 1 ys_len, 1 ys, 1 zs) {
  if xs_len <=+ ys_len {
    var 1 zs_len = mw_and_fix_pan(xs_len, xs, ys, zs);
    return <0, zs_len>;
  } else {
    var 1 zs_len = mw_and_fix_pan(ys_len, ys, xs, zs);
    return <0, zs_len>;
  }
}

fun {1,1} mwi_and_fused_pan(1 sx, 1 xs_len, 1 xs, 1 sy, 1 ys_len, 1 ys, 1 zs) {
  if sx {
    if sy {
      return mwi_and_neg_neg_flip_fix_pan(xs_len, xs, ys_len, ys, zs);
    } else {
      return mwi_and_mixed_fix_pan(xs_len, xs, ys_len, ys, zs);
    }
  } else {
    if sy {
      return mwi_and_mixed_fix_pan(ys_len, ys, xs_len, xs, zs);
    } else {
      return mw_and_flip_fix_pan(xs_len, xs, ys_len, ys, zs);
    }
  }
}
End

(* TODO Run the Pancake static analyzer here *)

fun get_params name = get_field "params" name and_prog
fun get_body name   = get_field "body" name and_prog
fun get_return name = get_field "return" name and_prog

fun get_code (name: string) (body: term) =
  list_mk_pair [
      get_params name,
      body,
      get_return name
    ]

fun fold_back snippets body =
  body |> REWRITE_CONV (map GSYM snippets) |> concl |> rhs

fun get_loops name =
  rev $ find_terms (can $ match_term “panLang$While _ _”) $ get_body name

val copy_words_body                  = get_body "copy_words"
val mw_fix_pan_body                  = get_body "mw_fix_pan"
val mw_and_pan_body                  = get_body "mw_and_pan"
val mwi_and_pos_neg_pan_body     = get_body "mwi_and_pos_neg_pan"
val mwi_and_neg_neg_pan_body         = get_body "mwi_and_neg_neg_pan"
val mwi_and_neg_pos_pan_body      = get_body "mwi_and_neg_pos_pan"
val mwi_and_neg_neg_fix_pan_body     = get_body "mwi_and_neg_neg_fix_pan"
val mwi_and_neg_pos_fix_pan_body  = get_body "mwi_and_neg_pos_fix_pan"
val mwi_and_pos_neg_fix_pan_body = get_body "mwi_and_pos_neg_fix_pan"
val mw_and_fix_pan_body              = get_body "mw_and_fix_pan"
val mwi_and_neg_neg_flip_fix_pan_body =
  get_body "mwi_and_neg_neg_flip_fix_pan"
val mwi_and_mixed_fix_pan_body     = get_body "mwi_and_mixed_fix_pan"
val mw_and_flip_fix_pan_body         = get_body "mw_and_flip_fix_pan"
val mwi_and_fused_pan_body           = get_body "mwi_and_fused_pan"

(** copy_words ****************************************************************)

Definition copy_words_loop_def:
  copy_words_loop = ^(List.nth (get_loops "copy_words", 0))
End

Definition copy_words_body_def:
  copy_words_body = ^(fold_back [copy_words_loop_def] copy_words_body)
End

val copy_words_code = get_code "copy_words" “copy_words_body”

(** mw_fix_pan ****************************************************************)

Definition mw_fix_pan_loop_def:
  mw_fix_pan_loop = ^(List.nth (get_loops "mw_fix_pan", 0))
End

Definition mw_fix_pan_body_def:
  mw_fix_pan_body = ^(fold_back [mw_fix_pan_loop_def] mw_fix_pan_body)
End

val mw_fix_pan_code = get_code "mw_fix_pan" “mw_fix_pan_body”

(** mw_and_pan ****************************************************************)

Definition mw_and_pan_loop_def:
  mw_and_pan_loop = ^(List.nth (get_loops "mw_and_pan", 0))
End

Definition mw_and_pan_body_def:
  mw_and_pan_body = ^(fold_back [mw_and_pan_loop_def] mw_and_pan_body)
End

val mw_and_pan_code = get_code "mw_and_pan" “mw_and_pan_body”

(** mwi_and_pos_neg_pan *******************************************************)

Definition mwi_and_pos_neg_pan_loop_def:
  mwi_and_pos_neg_pan_loop =
    ^(List.nth (get_loops "mwi_and_pos_neg_pan", 0))
End

Definition mwi_and_pos_neg_pan_body_def:
  mwi_and_pos_neg_pan_body =
    ^(fold_back [mwi_and_pos_neg_pan_loop_def] mwi_and_pos_neg_pan_body)
End

val mwi_and_pos_neg_pan_code =
  get_code "mwi_and_pos_neg_pan" “mwi_and_pos_neg_pan_body”

(** mwi_and_neg_neg_pan *******************************************************)

Definition mwi_and_neg_neg_pan_loop0_def:
  mwi_and_neg_neg_pan_loop0 =
    ^(List.nth (get_loops "mwi_and_neg_neg_pan", 0))
End

Definition mwi_and_neg_neg_pan_loop1_def:
  mwi_and_neg_neg_pan_loop1 =
    ^(List.nth (get_loops "mwi_and_neg_neg_pan", 1))
End

Definition mwi_and_neg_neg_pan_body_def:
  mwi_and_neg_neg_pan_body =
    ^(fold_back [mwi_and_neg_neg_pan_loop0_def, mwi_and_neg_neg_pan_loop1_def]
        mwi_and_neg_neg_pan_body)
End

val mwi_and_neg_neg_pan_code =
  get_code "mwi_and_neg_neg_pan" “mwi_and_neg_neg_pan_body”

(** mwi_and_neg_pos_pan *******************************************************)

Definition mwi_and_neg_pos_pan_loop_def:
  mwi_and_neg_pos_pan_loop =
    ^(List.nth (get_loops "mwi_and_neg_pos_pan", 0))
End

Definition mwi_and_neg_pos_pan_body_def:
  mwi_and_neg_pos_pan_body =
    ^(fold_back [mwi_and_neg_pos_pan_loop_def]
        mwi_and_neg_pos_pan_body)
End

val mwi_and_neg_pos_pan_code =
  get_code "mwi_and_neg_pos_pan" “mwi_and_neg_pos_pan_body”

(** mwi_and_neg_neg_fix_pan ***************************************************)

Definition mwi_and_neg_neg_fix_pan_body_def:
  mwi_and_neg_neg_fix_pan_body = ^(mwi_and_neg_neg_fix_pan_body)
End

val mwi_and_neg_neg_fix_pan_code =
  get_code "mwi_and_neg_neg_fix_pan" “mwi_and_neg_neg_fix_pan_body”

(** mwi_and_neg_pos_fix_pan ***************************************************)

Definition mwi_and_neg_pos_fix_pan_body_def:
  mwi_and_neg_pos_fix_pan_body = ^(mwi_and_neg_pos_fix_pan_body)
End

val mwi_and_neg_pos_fix_pan_code =
  get_code "mwi_and_neg_pos_fix_pan" “mwi_and_neg_pos_fix_pan_body”

(** mwi_and_pos_neg_fix_pan ***************************************************)

Definition mwi_and_pos_neg_fix_pan_body_def:
  mwi_and_pos_neg_fix_pan_body = ^(mwi_and_pos_neg_fix_pan_body)
End

val mwi_and_pos_neg_fix_pan_code =
  get_code "mwi_and_pos_neg_fix_pan" “mwi_and_pos_neg_fix_pan_body”

(** mw_and_fix_pan ************************************************************)

Definition mw_and_fix_pan_body_def:
  mw_and_fix_pan_body = ^(mw_and_fix_pan_body)
End

val mw_and_fix_pan_code = get_code "mw_and_fix_pan" “mw_and_fix_pan_body”

(** mwi_and_neg_neg_flip_fix_pan **********************************************)

Definition mwi_and_neg_neg_flip_fix_pan_body_def:
  mwi_and_neg_neg_flip_fix_pan_body = ^(mwi_and_neg_neg_flip_fix_pan_body)
End

val mwi_and_neg_neg_flip_fix_pan_code =
  get_code "mwi_and_neg_neg_flip_fix_pan" “mwi_and_neg_neg_flip_fix_pan_body”

(** mwi_and_mixed_fix_pan *****************************************************)

Definition mwi_and_mixed_fix_pan_body_def:
  mwi_and_mixed_fix_pan_body = ^(mwi_and_mixed_fix_pan_body)
End

val mwi_and_mixed_fix_pan_code =
  get_code "mwi_and_mixed_fix_pan" “mwi_and_mixed_fix_pan_body”

(** mw_and_flip_fix_pan *******************************************************)

Definition mw_and_flip_fix_pan_body_def:
  mw_and_flip_fix_pan_body = ^(mw_and_flip_fix_pan_body)
End

val mw_and_flip_fix_pan_code =
  get_code "mw_and_flip_fix_pan" “mw_and_flip_fix_pan_body”

(** mwi_fused_pan *************************************************************)

Definition mwi_and_fused_pan_body_def:
  mwi_and_fused_pan_body = ^(mwi_and_fused_pan_body)
End

(** Correctness ***************************************************************)

(* stack_empty_eq, stack_sing_eq and stack_cons_eq are used in automation to
   unfold stack. *)
Theorem stack_empty_eq:
  stack [] ⇔ T
Proof
  simp [stack_def]
QED

Theorem stack_sing_eq:
  stack [x] ⇔ x
Proof
  simp [stack_def]
QED

Theorem stack_cons_eq:
  stack (x::xs) ⇔ x ∧ stack xs
Proof
  simp [stack_def]
QED

Theorem stack_T:
  stack (T::xs) = stack xs
Proof
  simp [stack_def]
QED

Theorem stack_pull:
  x ∧ stack xs
  ⇒
  stack (x::xs)
Proof
  simp [stack_def]
QED

Theorem stack_evaluate:
  stack [evaluate (stmt, s) = (res, s')] ⇔ evaluate (stmt, s) = (res, s')
Proof
  simp [stack_def]
QED

Theorem add_rest[local]:
  (stack P ⇒ stack Q) ⇒ stack (P ++ rest) ⇒ stack (Q ++ rest)
Proof
  simp [stack_def]
QED

Theorem stack_mono[local]:
  (P ⇒ Q) ⇒ stack [P] ⇒ stack [Q]
Proof
  simp [stack_def]
QED

Theorem stack_conj[local]:
  stack ((P ∧ Q)::rest) = stack (P::Q::rest)
Proof
  simp [stack_def, CONJ_ASSOC]
QED

val ERR = mk_HOL_ERR "bignum_and";
val WRAP_EXN = wrap_exn "bignum_and";

fun stackify_imp_th th = let
  val RRULE = REWRITE_RULE
  val ADD_STACK = MATCH_MP stack_mono
  (* TODO look at this again; we might be able to do it more efficently? *)
  fun FLATTEN_STACK th = th |> RRULE [CONJ_ASSOC] |> RRULE [stack_conj];
  fun ADD_REST th = th |> MATCH_MP add_rest |> RRULE [APPEND]
in
  th |> ADD_STACK |> FLATTEN_STACK |> ADD_REST
    handle e => raise WRAP_EXN "stackify_imp_th" e
end

(* TODO Add comments *)
(* TODO make LLM look over it *)

(* TODO Add more hints/make it easy to step through *)

(* todo add tactic to turn head into subgoal *)

(* Adds the assumptions asl to thl. Useful for rewriters/simplifiers that make
   use of the assumptions. *)
fun add_asms asl thl = map ASSUME asl @ thl

(*
val it = stackify_imp_th evaluate_Dec_no_error
*)

val (stack_tm, mk_stack, dest_stack, is_stack) = syntax_fns1 "stackTest" "stack"
fun is_stack_cons tm = is_stack tm andalso listSyntax.is_cons (dest_stack tm)
val (eval_tm, mk_eval, dest_eval, is_eval) = syntax_fns2 "panSem" "eval"
val (evaluate_tm, mk_evaluate, dest_evaluate, is_evaluate) = syntax_fns1 "panSem" "evaluate"
val (While_tm, mk_While, dest_While, is_While) = syntax_fns2 "panLang" "While"
val (If_tm, mk_If, dest_If, is_If) = syntax_fns3 "panLang" "If"
val (Const_tm, mk_Const, dest_Const, is_Const) = syntax_fns1 "panLang" "Const"

(* Returns i2w tm ≠ 0w, given that tm is of type word. *)
fun mk_i2w_neq_0w ty tm = let
  val w = integer_wordSyntax.mk_i2w (tm, ty)
    handle e => raise WRAP_EXN "mk_i2w_neq_0w" e
  val zero = wordsSyntax.mk_n2w (numSyntax.zero_tm, ty)
in mk_neg (mk_eq (w, zero)) end

(* Returns whether tm is of form evaluate (While ..., ...). *)
fun is_evaluate_While tm =
  if not $ is_evaluate tm then false
  else is_While $ fst $ dest_pair $ dest_evaluate tm

(* Returns whether tm is of form evaluate (If ..., ...). *)
fun is_evaluate_If tm =
  if not $ is_evaluate tm then false
  else is_If $ fst $ dest_pair $ dest_evaluate tm

(* Returns w if tm is of the form (If (Const w) ... , ...)*)
fun dest_evaluate_If_Const tm =
  let val (cond, _, _,) = dest_If $ fst $ dest_pair $ dest_evaluate tm in
    dest_Const cond end

(* Returns whether tm is of form evaluate (If (Const ...) ... , ...). *)
val is_evaluate_If_Const = can $ dest_evaluate_If_Const

(* Applies a conversion to the first instance of stack in the top-level
   conjuncts (modulo leading quantifiers) *)
fun STACK_CONV c =
  let
    fun search tm =
      if is_stack tm then c tm
      else if is_conj tm then
        let val (l, _) = dest_conj tm in
          if is_stack l then LAND_CONV c tm
          else RAND_CONV search tm
        end
      else raise ERR "STACK_CONV" "no stack conjunct found"
  in
    STRIP_QUANT_CONV search
  end

(* Applies a conversion to the head of the first instance of stack
   in the top-level conjuncts (modulo leading quantifiers) *)
fun STACK_HEAD_CONV conv =
  let
    fun head_conv tm =
      if is_stack_cons tm then RAND_CONV (LAND_CONV conv) tm
      else raise ERR "STACK_HEAD_CONV" "stack is empty"
  in
    STACK_CONV head_conv
  end

(* Theorems of the form {evaluate,eval} ... = ...  *)
val (step_eq_thl: thm list) =
  [eval_Var_Local, evaluate_Seq_Annot_Left, eval_Const, eval_BytesInWord]
val _ =
  if not (all (is_eq o concl) step_eq_thl) then
    raise ERR "assertion failure" "non-equality found in step_eq_thl"

(* Theorems of the form
   stack (...) ⇒ stack ({evaluate,eval,lookup_code} ...) *)
val (step_imp_thl: thm list) =
  [evaluate_Dec_no_error, eval_Load_One_Local_SOME, eval_RStruct_One_One,
   evaluate_Primitive_AddCarry, evaluate_Seq, eval_Op_BitwiseNot_SOME,
   eval_Panop_Mul_SOME,
   eval_Cmp_NotLower_SOME,
   eval_RField_Var_Local, evaluate_Store_Local_NONE,
   eval_Op_And_SOME, eval_Op_Or_SOME,
   evaluate_Assign_Local, eval_Op_Add_SOME, eval_Op_Sub_SOME,
   evaluate_Tick_NONE, evaluate_Break, evaluate_Return_no_error,
   evaluate_StandAloneCall_NONE_4, evaluate_StandAloneCall_NONE_5,
   evaluate_StandAloneCall_NONE_6, evaluate_StandAloneCall_NONE_8,
   evaluate_TailCall_NONE_3, evaluate_TailCall_NONE_5,
   evaluate_AssignCall_NONE_2,
   evaluate_AssignCall_NONE_5,
   evaluate_DecCall_NONE_2, evaluate_DecCall_NONE_4, evaluate_DecCall_NONE_5,
   lookup_code_SOME]
  |> map stackify_imp_th

(* Given ⊢ A = B, returns A. *)
fun eq_thm_lhs thm = thm |> concl |> dest_eq |> fst

(* Given ⊢ A ⇒ B, returns B. *)
fun imp_thm_rhs thm = thm |> concl |> dest_imp |> snd

(* Rewrites with the theorems in step_eq_thl at the stack head, failing if
   the goal remains unchanged. *)
val step_eq_tac : tactic =
  CHANGED_TAC (CONV_TAC (STACK_HEAD_CONV (REWRITE_CONV step_eq_thl)))
    handle e => raise WRAP_EXN "step_eq_tac" e

(* Returns the first stack term in a list of terms. *)
fun first_stack tms =
  Lib.first is_stack tms
  handle e => raise WRAP_EXN "first_stack: could not find stack term" e

(* Given a stack term, returns the appropriate irule instantiation using an
   appropriate theorem from thl. *)
fun stack_imp_tac thl (stack: term) = let
  val candidates =
    filter (fn thm => can (match_term (imp_thm_rhs thm)) stack) thl
  val count = length candidates
  val winner =
    if count = 1 then hd candidates
    else if count = 0 then
      raise ERR "stack_imp_tac" "no matching stack theorem found."
    else raise ERR "stack_imp_tac" "found multiple candidate stack theorems."
in irule_at (Pos first_stack) winner end

val step_imp_tac = stack_imp_tac step_imp_thl

(* TODO Some automation that tries to make this choice for us. *)
(* TODO Better error in case someone forgot to set up stack. *)
(* Unfolds evaluate (While ...) = ... at the head. *)
val enter_loop =
  irule_at (Pos first_stack) (stackify_imp_th evaluate_While_True)
val skip_loop =
  irule_at (Pos first_stack) (stackify_imp_th evaluate_While_False_NONE)

(* Reduces evaluate (If ...) = ... at the head to
   evaluate (If (Const ...) ...) = ... . This tactic should not be used on
   If with a Const condition, as it will not lead to progress in the proof. *)
val step_If = irule_at (Pos first_stack) (stackify_imp_th evaluate_If)

(* Finds the "redex" of the stack (lhs of wants at the top of the stack) . *)
fun find_redex tm = let
  val stack = find_term is_stack tm
    handle HOL_ERR _ => raise ERR "find_redex" "could not find stack"
  val (head, _) = listSyntax.dest_cons (rand stack)
    handle HOL_ERR _ => raise ERR "find_redex" "stack is empty"
in
  lhs head handle HOL_ERR _ => raise ERR "find_redex" "not an equality"
end

(* For use in step_If_Const *)
Theorem evaluate_If_Const_T:
  (i2w i ≠ (0w :α word) ⇔ T)
  ⇒
  evaluate (c1, s: (α, γ) state) = (res, s')
  ⇒
  evaluate (If (Const i) c1 c2,s) = (res, s')
Proof
  simp [evaluate_def, eval_Const]
QED

(* For use in step_If_Const *)
Theorem evaluate_If_Const_F:
  (i2w i ≠ (0w :α word) ⇔ F)
  ⇒
  evaluate (c2, s: (α, γ) state) = (res, s')
  ⇒
  evaluate (If (Const i) c1 c2,s) = (res, s')
Proof
  simp [evaluate_def, eval_Const]
QED

(* Given a head of the form  evaluate (If (Const w) ...) = ..., tries to
   reduce w ≠ 0w to T or F and choose the branch accordingly. *)
val step_If_Const : tactic = fn (g as (asl, w)) => fn ctxt => let
  val redex = find_redex w
  val word_ty = state_alpha $ el 2 $ snd $ dest_type $ type_of redex
  val cond = mk_i2w_neq_0w word_ty (dest_evaluate_If_Const redex)
    handle e => raise WRAP_EXN "step_If_Const" e
  val thl = [i2w_pos, n2w_11, LESS_MOD, ZERO_MOD, ZERO_LT_dimword, ONE_LT_dimword,
             b2n_def]
  val reduced_th = QCONV (SIMP_CONV arith_ss (add_asms asl thl)) cond
  val reduced = rhs $ concl $ reduced_th
in
  if aconv reduced boolSyntax.T then
    irule_at (Pos first_stack)
      (stackify_imp_th $ MATCH_MP evaluate_If_Const_T reduced_th) g ctxt
  else if aconv reduced boolSyntax.F then
    irule_at (Pos first_stack)
      (stackify_imp_th $ MATCH_MP evaluate_If_Const_F reduced_th) g ctxt
  else raise ERR "step_If_Const" $
    concat [
      "failed to reduce condition ", term_to_string cond, " to a boolean.\n",
      "Hint: no assumption determines this; add one and try again.\n",
      "debug: reduced_th: ", thm_to_string reduced_th
      ]
end

(* Reduces a goal that contains
  stack (({evaluate,eval,lookup_code} ... = ...)::...). *)
val step_core : tactic = fn (g as (asl, w)) => fn ctxt => let
  val stack = find_term is_stack w
    handle HOL_ERR _ => raise ERR "step_core" "could not find stack"
  val (head, _) = listSyntax.dest_cons (rand stack)
    handle HOL_ERR _ => raise ERR "step_core" "stack is empty"
  val _ =
    if not (is_eq head) then
      raise ERR "step_core" "stack head is not an equality"
  val redex = lhs head
  val matches_eq =
    exists (fn thm => can (match_term (eq_thm_lhs thm)) redex) step_eq_thl
in
  (if is_evaluate_While redex then
     raise ERR "step_core" "Use enter_loop or skip_loop."
   else if is_evaluate_If_Const redex then step_If_Const
   else if is_evaluate_If redex then step_If
   else if matches_eq then
     step_eq_tac handle e => raise WRAP_EXN "step_core" e
   else
     step_imp_tac stack handle e => raise WRAP_EXN "step_core" e) g ctxt
end

(* Rewrites stack (T::rest) to stack (rest). *)
val head_pop_T_conv = STACK_CONV (REWR_CONV stack_T)
val head_pop_T = CHANGED_TAC (CONV_TAC head_pop_T_conv)

(* Unfolds the stack into a conjunction.
   Examples:
   > STACK_UNFOLD_CONV “stack [A ∧ B ∧ C; D; (E ∧ G) ∧ H]”
   val it = ⊢ ... ⇔ (A ∧ B ∧ C) ∧ D ∧ (E ∧ G) ∧ H: thm
   > STACK_UNFOLD_CONV “stack ((A ∧ B ∧ C)::xs)”
   val it = ⊢ ... ⇔ (A ∧ B ∧ C) ∧ stack xs: thm
 *)
val STACK_UNFOLD_CONV: conv = let
  val unfold_empty = REWR_CONV stack_empty_eq
  val unfold_sing  = REWR_CONV stack_sing_eq
  val unfold_cons  = REWR_CONV stack_cons_eq
  fun unfold tm =
    (unfold_sing ORELSEC
     (unfold_cons THENC (TRY_CONV (RAND_CONV unfold)))) tm
in
  fn tm => (unfold_empty ORELSEC unfold) tm
    handle HOL_ERR _ => raise ERR "STACK_UNFOLD_CONV" "cannot unfold this shape"
end

(* Flattens a conjunction in the head of the stack into the stack.
   Example:
   > FLATTEN_HEAD_CONV “stack [A ∧ B ∧ C; D; E ∧ G]”
   val it = ... ⇔ stack [A; B; C; D; E ∧ G]: thm
   > FLATTEN_HEAD_CONV “stack ((A ∧ B)::xs)”
   val it = ... ⇔ stack (A::B::xs): thm
 *)
fun FLATTEN_HEAD_CONV stack = let
  fun err msg = raise ERR "FLATTEN_HEAD_CONV" msg
  fun wrap e = raise WRAP_EXN "FLATTEN_HEAD_CONV" e
  val stack_xs = dest_stack stack
    handle HOL_ERR _ => err "not a stack"
  val (head, tail) = listSyntax.dest_cons stack_xs
    handle HOL_ERR _ => err "not cons"
  val new_stack = mk_stack $ list_mk_cons (strip_conj head) tail
in
  NORM_EQ (STACK_UNFOLD_CONV THENC Canon.CONJ_CANON_CONV) stack new_stack
    handle e => wrap e
end
val flatten_head = CONV_TAC (STACK_CONV FLATTEN_HEAD_CONV)

(* Rewrites the head of the stack using the assumptions and the passed
   theorem list. *)
(*
fun head_asm_rewrite thl : tactic = fn (g as (asl, w)) =>
    CONV_TAC (STACK_HEAD_CONV (ASM_REWRITE_CONV asl thl)) g
*)

(* Simplifies the head of the stack using the assumptions, the simpset and
   the passed theorem list. *)
fun head_asm_simp ss thl : tactic = fn (g as (asl, w)) => fn ctxt =>
  CONV_TAC (STACK_HEAD_CONV (SIMP_CONV ss (add_asms asl thl))) g ctxt


(* These feel yucky... *)

Theorem b2w_i2w_eq:
  &b2n b = i ⇒ b2w b = i2w i
Proof
  Cases_on ‘b’ >> rw [i2w_def, b2w_def]
QED

Theorem n2w_i2w_eq:
  &n = i ⇒ n2w n = i2w i
Proof
  rw [] >> simp [i2w_pos]
QED

(* Theorems of the form stack (...) ⇒ stack (...) for reducing side conditions. *)
val (side_imp_thl: thm list) = [n2w_i2w_eq, b2w_i2w_eq] |> map stackify_imp_th

val side_imp_tac : tactic = let
  val side_imp_tac_core = stack_imp_tac side_imp_thl
in
  fn (g as (asl, w)) => fn ctxt => let
    val stack = find_term is_stack w
      handle HOL_ERR _ => raise ERR "side_imp_tac" "could not find stack"
    in
    (side_imp_tac_core stack handle e => raise WRAP_EXN "side_imp_tac" e) g ctxt
  end
end

(* "cleaned up" tactic *)

(* Given a term of the form ∃x₁ ... xₙ. t₁ ∧ ... ∧ tₙ, returns
   ([x₁, ..., xₙ], [t₁, ..., tₙ]). *)
fun dest_exists_conj tm =
  let val (evars, rest) = strip_exists tm
  in (evars, strip_conj rest) end

(* Given a list of terms, finds the stack and returns its head. *)
fun get_stack_head tms = let
  val stack = Lib.first is_stack tms
    handle HOL_ERR _ => raise ERR "get_stack_head" "could not find stack"
  val (head, _) = listSyntax.dest_cons (rand stack)
    handle HOL_ERR _ => raise ERR "get_stack_head" "stack is empty"
in head end

(* Returns the first variable from evars that can be unwound using tm.
   This function mirrors check_var from Unwind.sml. *)
fun find_unwind_var (evars: term list) (tm: term) =
  if is_eq tm then let
    val (arg1, arg2) = dest_eq tm in
      if op_mem aconv arg1 (free_vars arg2) orelse
         op_mem aconv arg2 (free_vars arg1)
      then raise ERR "find_unwind_var" "duplicate values"
      else
        (Lib.first (fn e => aconv arg1 e orelse aconv arg2 e) evars
           handle HOL_ERR _ => raise ERR "find_unwind_var" "no value")
    end
  else if is_neg tm andalso List.exists (aconv (dest_neg tm)) evars then
    Lib.first (aconv (dest_neg tm)) evars
  else
    (Lib.first (aconv tm) evars
       handle HOL_ERR _ => raise ERR "find_unwind_var" "no value")

(* Applies UNWIND_EXISTS_CONV to the first (top-level) existential quantifier
   that is equal to tm. *)
fun UNWIND_EXISTS_VAR_CONV v tm =
  if is_exists tm then let
    val (bv, _) = dest_exists tm in
      if aconv bv v then Unwind.UNWIND_EXISTS_CONV tm
      else QUANT_CONV (UNWIND_EXISTS_VAR_CONV v) tm
    end
  else ALL_CONV tm

(* Eliminates existentials that are restricted to a point at the head of the
   stack. *)
val head_unwind : tactic = fn (g as (_, w)) => fn ctxt =>
  let
    val (evars, conjs) = dest_exists_conj w
    val head = get_stack_head conjs
      handle e => raise WRAP_EXN "head_unwind" e
    val target = find_unwind_var evars head
      handle e => raise WRAP_EXN "head_unwind" e
  in
    (irule_at (Pos first_stack) stack_pull
     >> CONV_TAC (UNWIND_EXISTS_VAR_CONV target)) g ctxt
  end

(* Variant of simp that only applies to the stack head for the use in user
   proof-scripts. Makes sure to reduce stack (T::...) and apply unwind for
   existentials. *)
val hsimp : thm list -> tactic = let
  val hsimp_core = head_asm_simp (boss_ss())
in
  fn thl => fn g => fn ctxt =>
    (hsimp_core thl
     >> flatten_head
     >> TRY (head_pop_T ORELSE head_unwind)) g ctxt
end

(* Simplifier used to automatically discharge side-conditions.
   Since it does not fail, it is useful for debugging side. *)
val side_simp =
  head_asm_simp arith_ss [
    v_11, mlstringTheory.mlstring_11, list_11, NOT_CONS_NIL, CHR_11,
    shape_of_Val, shape_of_RStruct_One_One,
    dec_clock_record, panSemTheory.state_accfupds,
    FLOOKUP_UPDATE, (* FLOOKUP_set_var_neq, FLOOKUP_set_var, *) LLOOKUP_def,
    (* ALL_DISTINCT
         (MAP FST [(«xs_len»,One); («xs»,One); («ys»,One); («zs»,One)]) *)
    MAP, ALL_DISTINCT, MEM,
    (* LIST_REL (λvshape arg. SND vshape = shape_of arg)
               [(«xs_len»,One); («xs»,One); («ys»,One); («zs»,One)]
               [Val (n2w (LENGTH xs)); Val x; Val y; Val z] *)
    LIST_REL_def,
    (* TODO Could try adding some of these to get rid of hsimp for something like
         n2w (SUC (LENGTH ys)) *)
    (* n2w_11, LESS_MOD, ZERO_MOD, ZERO_LT_dimword, SUC_NOT_ZERO, NOT_CLAUSES   *)
    word_ls_n2w,

    FLOOKUP_set_var
  ]

(* Attempts to prove side-conditions produced by step. Fails if a
   side-condition cannot be discharged. *)
val side : tactic = fn g => fn ctxt =>
  (side_simp
   >> flatten_head
   >> TRY side_imp_tac
   >> (head_pop_T ORELSE head_unwind)) g ctxt
    handle HOL_ERR _ => raise ERR "side" "failed to discharge side-condition"

(* Tries to apply step or side. *)
val step_or_side : tactic = fn (g as (_, w)) => fn ctxt =>
  ((step_core ORELSE side) g ctxt)
    handle HOL_ERR _ =>
      raise ERR "step_or_side"
        "Failed to take a step or to discharge a side condition; try step or side."
(*
val step_or_side : tactic = fn (g as (_, w)) => fn ctxt => let
  val is_step =
    case total find_redex w of
      NONE => false
    | SOME redex => is_evaluate redex orelse is_eval redex
in
  (if is_step then step else side) g ctxt
    handle e => raise WRAP_EXN "step_or_side_core" e
end
*)

(* Apply tactic one or more times. *)
fun rpt1 tac : tactic = tac >> rpt tac

(* Takes as many steps as possible, except unfold while-loops. *)
val walk : tactic = fn (g as (asl, w)) => fn ctxt =>
  (rpt1 (step_or_side)) g ctxt handle e => raise WRAP_EXN "walk" e

(*
val g as (asl, w) = top_goal ();
*)

val _ = max_print_depth := 14

(** mw_fix_pan ****************************************************************)

Theorem mw_fix_pan_loop_thm:
  ∀(xs: α word list) (s: (α, 'ffi) state) x frame.
    LENGTH xs ≤ s.clock ∧  (* LENGTH xs - LENGTH rs would probably be enough *)
    FLOOKUP s.locals «xs_len» = SOME (Val (n2w (LENGTH xs))) ∧
    FLOOKUP s.locals «xs»    = SOME (Val (el_addr x (LENGTH xs))) ∧
    (ones x (MAP SOME xs) * frame) (fun2set (s.memory, s.memaddrs)) ∧
    byte_dimindex (:α) ∧ 8 < dimindex (:α)
    ⇒
    ∃m l clk.
      evaluate (mw_fix_pan_loop,s) = (NONE,
        s with <| memory := m;
                  locals := l;
                  clock := clk |>) ∧
      FLOOKUP l «xs_len» = SOME (Val (n2w (LENGTH (mw_fix xs)))) ∧
      (ones x (MAP SOME xs) * frame) (fun2set (m, s.memaddrs))
Proof
  simp []
  >> Induct using SNOC_INDUCT
  >> rw [mw_fix_pan_loop_def]
  >- (
    simp [Once evaluate_def, state_component_equality, eval_Var_Local]
    >> once_rewrite_tac [mw_fix_def] >> simp []
  )
  >> rename1 ‘ones base’
  >> ones_is_bounded ‘base’ >> fs []
  >> once_rewrite_tac [GSYM stack_evaluate]
  >> enter_loop
  >> walk
  >> hsimp []
  >> walk
  >> gvs [Req0 el_addr_sub]
  >> rename1 ‘el_addr base _’
  >> read_ones_at_auto ‘base’ ‘LENGTH xs’
  >> have ‘(MAP SOME (SNOC x xs))❲LENGTH xs❳ = SOME x’
  >- simp [EL_MAP, EL_LENGTH_SNOC]
  >> walk
  >> Cases_on ‘x’ >> gvs []
  >> walk
  >> Cases_on ‘n’
  >- (
    (* TODO the following two todos came because I changed head_pop_T to us
       REWR_CONV instead of REWRITE_CONV - I guess the implicit rewrites
       are not applied as often as they used to *)
    rpt (walk >> hsimp [])
    >> once_rewrite_tac [GSYM mw_fix_pan_loop_def]
    >> qmatch_goalsub_abbrev_tac ‘evaluate (_, s')’
    >> gvs [MAP_SNOC, ones_SNOC]
    >> last_x_assum $ qspecl_then [‘s'’, ‘base’] mp_tac
    (* TODO a gadget that takes a theorem and the goal, and tries to
       instantiate the frame? *)
    >> simp [Abbr ‘s'’, dec_clock_def, FLOOKUP_SIMP, i2w_one, n2w_SUC,
             FLOOKUP_res_var_neq]
    >> strip_tac
    >> SEP_F_TAC
    >> strip_tac
    >> fs [stack_def, state_component_equality, mw_fix_snoc_zero,
           AC STAR_ASSOC STAR_COMM]
  )
  >> walk >> hsimp []
  >> simp [stack_def, dec_clock_def, state_component_equality]
  >> qmatch_goalsub_abbrev_tac ‘mw_fix xs'’
  >> have ‘LENGTH (mw_fix xs') = SUC (LENGTH xs)’
  >- simp [Abbr ‘xs'’, Once mw_fix_def]
  >> simp [FLOOKUP_res_var_neq, FLOOKUP_SIMP]
QED

Theorem mw_fix_pan_body_thm:
  ∀(xs: α word list) (s: (α, 'ffi) state) x frame.
    LENGTH xs ≤ s.clock ∧  (* LENGTH xs - LENGTH rs would probably be enough *)
    FLOOKUP s.locals «xs_len» = SOME (Val (n2w (LENGTH xs))) ∧
    FLOOKUP s.locals «xs»    =
      SOME (Val (el_addr x (LENGTH xs))) ∧
    (ones x (MAP SOME xs) * frame) (fun2set (s.memory, s.memaddrs)) ∧
    byte_dimindex (:α) ∧ 8 < dimindex (:α)
    ⇒
    ∃m l clk rest.
      evaluate (mw_fix_pan_body,s) = (
        SOME (Return (Val (n2w (LENGTH (mw_fix xs))))),
        s with <| memory := m;
                  locals := FEMPTY;
                  clock := clk |>) ∧
      xs = mw_fix xs ++ rest ∧
      (ones x (MAP SOME (mw_fix xs)) *
       ones (el_addr x (LENGTH (mw_fix xs))) (MAP SOME rest) *
       frame) (fun2set (m, s.memaddrs))
Proof
  rpt strip_tac
  >> simp [Once $ GSYM stack_evaluate]
  >> drule_all mw_fix_pan_loop_thm >> strip_tac
  >> simp [mw_fix_pan_body_def]
  >> rpt (walk >> hsimp []) (* TODO fix *)
  >> simp [shape_of_Val, size_of_sh_with_ctxt_def, stack_def,
           empty_locals_def, state_component_equality]
  >> qspecl_then [‘xs’] assume_tac mw_fix_thm
  >> qmatch_asmsub_abbrev_tac ‘_ ++ rest = _’
  >> first_assum $ irule_at Any o GSYM
  >> have ‘MAP SOME xs = MAP SOME (mw_fix xs) ++ MAP SOME rest’
  >- asm_rewrite_tac [GSYM MAP_APPEND]
  >> gvs [ones_append]
QED

(** mw_and_pan ****************************************************************)

Theorem mw_and_pan_loop_thm[local]:
  ∀(xs: α word list) ys rs (s: (α, 'ffi) state) x y z frame.
    LENGTH xs ≤ LENGTH ys ∧
    LENGTH rs = LENGTH xs ∧ LENGTH xs ≤ s.clock ∧
    FLOOKUP s.locals «xs_len» = SOME (Val (n2w (LENGTH xs))) ∧
    FLOOKUP s.locals «xs» = SOME (Val x) ∧
    FLOOKUP s.locals «ys» = SOME (Val y) ∧
    FLOOKUP s.locals «zs» = SOME (Val z) ∧
    (ones x (MAP SOME xs) *
     ones y (MAP SOME ys) *
     ones z rs *
     frame) (fun2set (s.memory, s.memaddrs)) ∧
    byte_dimindex (:α) ∧ 8 < dimindex (:α)
    ⇒
    ∃m l.
      evaluate (mw_and_pan_loop,s) = (NONE,
        s with <| memory := m;
                  locals := l;
                  clock := s.clock - LENGTH xs |>) ∧
      (ones x (MAP SOME xs) *
       ones y (MAP SOME ys) *
       ones z (MAP SOME (mw_and xs ys)) *
       frame) (fun2set (m, s.memaddrs))
Proof
  simp [] >> Induct >> rw [mw_and_pan_loop_def]
  >- (simp [Once evaluate_def, state_component_equality, mw_and_def, eval_Var_Local])
  >> ones_is_bounded ‘x’ >> fs []
  (* TODO make this into a tactic and use it everythwere *)
  >> once_rewrite_tac [GSYM stack_evaluate]
  >> enter_loop
  >> walk
  >> hsimp []
  >> walk
  (* TODO Maybe we should have another tactic that reads the first element? *)
  >> fs [ones_def, dec_clock_record] >> SEP_R_TAC
  >> walk
  (* TODO SEP_R_TAC without the Cases seems to just do nothing?
       Maybe it should fail instead, and give a hint?  *)
  >> Cases_on ‘ys’ >> fs [ones_def, dec_clock_record]
  >> SEP_R_TAC >> walk
  >> Cases_on ‘rs’ >> fs [ones_def, dec_clock_record]
  >> SEP_R_TAC
  (* TODO Again a if NONE = NONE/case NONE of NONE => pattern *)
  >> rpt (walk >> hsimp [])
  (* TODO simp [stack_evaluate] could be a tactic. *)
  >> simp [stack_evaluate, Req0 $ GSYM mw_and_pan_loop_def]
  (* Apply induction hypothesis *)
  >> last_x_assum drule >> disch_then drule
  >> qmatch_goalsub_abbrev_tac ‘evaluate (_, s')’
  >> disch_then $ qspec_then ‘s'’ mp_tac
  >> simp [Abbr ‘s'’]
  (* TODO If I remember correctly, the qabbrev_tac is required here because
       SEP_W_TAC don't handle records gracefully? *)
  >> qabbrev_tac ‘memory = s.memory’ >> SEP_W_TAC >> simp [Abbr ‘memory’]
  >> simp [FLOOKUP_SIMP, i2w_one, n2w_SUC, dec_clock_def, FLOOKUP_res_var_neq]
  >> strip_tac >> SEP_F_TAC
  >> disch_then $ qx_choosel_then [‘m’, ‘l’] assume_tac
  >> qexistsl [‘m’, ‘l’]
  >> fs [state_component_equality, mw_and_def, AC STAR_ASSOC STAR_COMM, ones_def]
QED

Theorem mw_and_pan_thm:
  ∀(xs: α word list) ys rs (s: (α, 'ffi) state) x y z frame.
    LENGTH xs ≤ LENGTH ys ∧
    LENGTH rs = LENGTH xs ∧ LENGTH xs ≤ s.clock ∧
    FLOOKUP s.locals «xs_len» = SOME (Val (n2w (LENGTH xs))) ∧
    FLOOKUP s.locals «xs» = SOME (Val x) ∧
    FLOOKUP s.locals «ys» = SOME (Val y) ∧
    FLOOKUP s.locals «zs» = SOME (Val z) ∧
    (ones x (MAP SOME xs) *
     ones y (MAP SOME ys) *
     ones z rs *
     frame) (fun2set (s.memory, s.memaddrs)) ∧
    byte_dimindex (:α) ∧ 8 < dimindex (:α)
    ⇒
    ∃m.
      evaluate (mw_and_pan_body,s) =
        (SOME (Return (Val (i2w 0))),
         s with <| memory := m;
                   locals := FEMPTY;
                   clock := s.clock - LENGTH xs |>) ∧
      (ones x (MAP SOME xs) *
       ones y (MAP SOME ys) *
       ones z (MAP SOME (mw_and xs ys)) *
       frame) (fun2set (m, s.memaddrs))
Proof
  rw [mw_and_pan_body_def]
  >> once_rewrite_tac [GSYM stack_evaluate]
  >> walk
  (* TODO Automate this instantation; surely smart people have already
       thought about problems like this *)
  >> qspecl_then [‘xs’, ‘ys’, ‘rs’, ‘s’, ‘x’, ‘y’, ‘z’, ‘frame’]
       mp_tac mw_and_pan_loop_thm
  >> impl_tac >- simp []
  >> strip_tac
  >> hsimp []
  (* TODO again, the walk/hsimp/walk/... pattern *)
  >> rpt (walk >> hsimp [])
  (* TODO Maybe we should have something that computes this? *)
  >> hsimp [size_of_sh_with_ctxt_def, i2w_0, shape_of_Val]
  >> simp [stack_def, state_component_equality, empty_locals_def]
QED

Theorem mw_and_fix_pan_body_thm[local]:
  ∀(xs: α word list) ys rs (s: (α, 'ffi) state) x y z frame.
    LENGTH xs ≤ LENGTH ys ∧
    LENGTH rs = LENGTH xs ∧
    2 * LENGTH rs + 2 ≤ s.clock ∧
    FLOOKUP s.code «mw_and_pan» = SOME ^mw_and_pan_code ∧
    FLOOKUP s.code «mw_fix_pan» = SOME ^mw_fix_pan_code ∧
    FLOOKUP s.locals «xs_len» = SOME (Val (n2w (LENGTH xs))) ∧
    FLOOKUP s.locals «xs» = SOME (Val x) ∧
    FLOOKUP s.locals «ys» = SOME (Val y) ∧
    FLOOKUP s.locals «zs» = SOME (Val z) ∧
    (ones x (MAP SOME xs) *
     ones y (MAP SOME ys) *
     ones z rs *
     frame) (fun2set (s.memory, s.memaddrs)) ∧
    byte_dimindex (:α) ∧ 8 < dimindex (:α)
    ⇒
    ∃m l clk rs'.
      evaluate (mw_and_fix_pan_body,s) = (
        SOME (Return (Val (n2w (LENGTH (mw_fix (mw_and xs ys)))))),
        s with <| memory := m;
                  locals := l;
                  clock := clk |>) ∧
      LENGTH rs' = LENGTH rs - LENGTH (mw_fix (mw_and xs ys)) ∧
      (ones x (MAP SOME xs) *
       ones y (MAP SOME ys) *
       ones z (MAP SOME (mw_fix (mw_and xs ys))) *
       ones (el_addr z (LENGTH (mw_fix (mw_and xs ys)))) rs' *
       frame) (fun2set (m, s.memaddrs))
Proof
  rw [mw_and_fix_pan_body_def]
  >> once_rewrite_tac [GSYM stack_evaluate]
  >> walk
  (* TODO would be nice if the instantiation could be done automatically *)
  >> qmatch_goalsub_abbrev_tac ‘evaluate (_, s')’
  >> qspecl_then [‘xs’, ‘ys’, ‘rs’, ‘s'’, ‘x’, ‘y’, ‘z’, ‘frame’] mp_tac
       mw_and_pan_thm
  >> simp [Abbr ‘s'’, FUPDATE_LIST_THM, FLOOKUP_SIMP, dec_clock_def]
  >> strip_tac
  (* TODO again, the walk/hsimp/walk/... pattern *)
  >> rpt (walk >> hsimp [])
  >> qmatch_goalsub_abbrev_tac ‘evaluate (_, s')’
  >> qspecl_then [‘mw_and xs ys’, ‘s'’, ‘z’] mp_tac mw_fix_pan_body_thm
  >> simp [Abbr ‘s'’, dec_clock_def, FUPDATE_LIST_THM, FLOOKUP_SIMP, i2w_one,
           LENGTH_mw_and, MIN_ALT]
  >> gvs [GSYM el_addr_def]
  >> strip_tac >> SEP_F_TAC
  >> strip_tac >> simp []
  >> rpt (walk >> hsimp [])  (* TODO fix *)
  >> hsimp [size_of_sh_with_ctxt_def, shape_of_Val]
  >> rpt (walk >> hsimp [])  (* TODO fix *)
  >> simp [stack_def, state_component_equality, empty_locals_def, set_var_record]
  (* TODO use next tactic in the rest of the proof where applicable *)
  >> qpat_assum ‘mw_and _ _ = _ ++ _’ (assume_tac o Q.AP_TERM ‘LENGTH’)
  >> qexists ‘MAP SOME rest’
  >> gvs [AC STAR_ASSOC STAR_COMM, LENGTH_mw_and, MIN_ALT]
QED

(** mw_and_flip_fix_pan *******************************************************)

Theorem mw_and_flip_fix_pan_body_thm[local]:
  ∀(xs: α word list) ys rs (s: (α, 'ffi) state) x y z frame.
    LENGTH rs = MIN (LENGTH xs) (LENGTH ys) ∧
    2 * LENGTH rs + 3 ≤ s.clock ∧
    FLOOKUP s.code «mw_and_pan» = SOME ^mw_and_pan_code ∧
    FLOOKUP s.code «mw_fix_pan» = SOME ^mw_fix_pan_code ∧
    FLOOKUP s.code «mw_and_fix_pan» = SOME ^mw_and_fix_pan_code ∧
    FLOOKUP s.locals «xs_len» = SOME (Val (n2w (LENGTH xs))) ∧
    FLOOKUP s.locals «xs» = SOME (Val x) ∧
    FLOOKUP s.locals «ys_len» = SOME (Val (n2w (LENGTH ys))) ∧
    FLOOKUP s.locals «ys» = SOME (Val y) ∧
    FLOOKUP s.locals «zs» = SOME (Val z) ∧
    (ones x (MAP SOME xs) *
     ones y (MAP SOME ys) *
     ones z rs *
     frame) (fun2set (s.memory, s.memaddrs)) ∧
    byte_dimindex (:α) ∧ 8 < dimindex (:α)
    ⇒
    ∃m l clk rs'.
      evaluate (mw_and_flip_fix_pan_body,s) = (
        SOME (Return (RStruct
          [Val 0w; Val (n2w (LENGTH (mw_fix (mw_and_flip xs ys))))])),
        s with <| memory := m;
                  locals := l;
                  clock := clk |>) ∧
      LENGTH rs' = LENGTH rs - LENGTH (mw_fix (mw_and_flip xs ys)) ∧
      (ones x (MAP SOME xs) *
       ones y (MAP SOME ys) *
       ones z (MAP SOME (mw_fix (mw_and_flip xs ys))) *
       ones (el_addr z (LENGTH (mw_fix (mw_and_flip xs ys)))) rs' *
       frame) (fun2set (m, s.memaddrs))
Proof
  rpt strip_tac
  >> ones_is_bounded ‘x’
  >> ones_is_bounded ‘y’
  >> fs []
  >> once_rewrite_tac [GSYM stack_evaluate]
  >> simp [mw_and_flip_fix_pan_body_def]
  >> walk
  >> IF_CASES_TAC
  >> walk
  >> qmatch_goalsub_abbrev_tac ‘evaluate (_, s')’
  >- (
    qspecl_then [‘xs’, ‘ys’, ‘rs’, ‘s'’, ‘x’, ‘y’, ‘z’, ‘frame’] mp_tac
      mw_and_fix_pan_body_thm
    >> fs [Abbr ‘s'’, MIN_ALT, dec_clock_def]
    >> simp [FUPDATE_LIST_THM, FLOOKUP_SIMP]
    >> strip_tac >> simp []
    >> rpt (walk >> hsimp []) (* TODO fix *)
    >> hsimp [set_var_record, shape_of_RStruct_One_One, size_of_sh_with_ctxt_def]
    >> walk
    >> hsimp [i2w_0]
    >> hsimp [mw_and_flip_def]
    >> simp [empty_locals_def, set_var_def, state_component_equality, stack_def,
             mw_and_flip_def]
    >> qpat_assum ‘LENGTH _ = _ - _’ $ irule_at Any
    >> fs []
  )
  >> qspecl_then [‘ys’, ‘xs’, ‘rs’, ‘s'’, ‘y’, ‘x’, ‘z’, ‘frame’] mp_tac
       mw_and_fix_pan_body_thm
  >> fs [Abbr ‘s'’, MIN_ALT, dec_clock_def]
  >> simp [FUPDATE_LIST_THM, FLOOKUP_SIMP]
  >> impl_tac >- fs [AC STAR_ASSOC STAR_COMM]
  >> strip_tac >> simp []
  >> rpt (walk >> hsimp []) (* TODO fix *)
  >> hsimp [set_var_record, shape_of_RStruct_One_One, size_of_sh_with_ctxt_def]
  >> walk
  >> hsimp [i2w_0]
  >> hsimp [mw_and_flip_def]
  >> simp [empty_locals_def, set_var_def, state_component_equality, stack_def,
           mw_and_flip_def]
  >> qpat_assum ‘LENGTH _ = _ - _’ $ irule_at Any
  >> fs [AC STAR_ASSOC STAR_COMM]
QED

(** mwi_and_pos_neg_pan *******************************************************)

Theorem mwi_and_pos_neg_pan_loop_thm:
  ∀(xs: α word list) ys rs (s: (α, 'ffi) state) c x y z frame.
    LENGTH xs ≤ LENGTH ys ∧ LENGTH rs = LENGTH xs ∧ LENGTH xs ≤ s.clock ∧
    FLOOKUP s.locals «xs_len» = SOME (Val (n2w (LENGTH xs))) ∧
    FLOOKUP s.locals «c» = SOME (Val (b2w c)) ∧
    FLOOKUP s.locals «xs» = SOME (Val x) ∧
    FLOOKUP s.locals «ys» = SOME (Val y) ∧
    FLOOKUP s.locals «zs» = SOME (Val z) ∧
    (ones x (MAP SOME xs) *
     ones y (MAP SOME ys) *
     ones z rs *
     frame) (fun2set (s.memory, s.memaddrs)) ∧
    byte_dimindex (:α) ∧ 8 < dimindex (:α)
    ⇒
    ∃m l.
      evaluate (mwi_and_pos_neg_pan_loop,s) = (NONE,
        s with <| memory := m;
                  locals := l;
                  clock := s.clock - LENGTH xs |>) ∧
      (ones x (MAP SOME xs) *
       ones y (MAP SOME ys) *
       ones z (MAP SOME (mwi_and_pos_neg c xs ys)) *
       frame) (fun2set (m, s.memaddrs))
Proof
  simp [] >> Induct >> rw [mwi_and_pos_neg_pan_loop_def]
  >- (
    simp [Once evaluate_def, state_component_equality, i2w_def, eval_Var_Local]
    >> Cases_on ‘ys’ >> fs [mwi_and_pos_neg_def]
  )
  >> rename1 ‘ones x (SOME h::MAP SOME _)’
  >> ones_is_bounded ‘x’ >> fs []
  >> once_rewrite_tac [GSYM stack_evaluate]
  >> enter_loop >> walk
  >> hsimp []
  >> walk
  >> Cases_on ‘ys’ >> fs [ones_def, dec_clock_record] >> SEP_R_TAC
  >> walk
  >> simp [dec_clock_record]
  >> SEP_R_TAC
  (* TODO again, the walk/hsimp/walk/... pattern *)
  >> rpt (walk >> hsimp [dec_clock_record]) (* TODO fix *)
  >> Cases_on ‘rs’ >> gvs []
  >> fs [ones_def, dec_clock_record] >> SEP_R_TAC >> hsimp []
  (* TODO again, the walk/hsimp/walk/... pattern *)
  >> rpt (walk >> hsimp []) (* TODO fix *)
  >> simp [stack_evaluate]
  >> simp [Req0 $ GSYM mwi_and_pos_neg_pan_loop_def]
  >> rename1 ‘evaluate (mwi_and_pos_neg_pan_loop, _)’
  >> last_x_assum drule
  >> disch_then drule
  >> qmatch_goalsub_abbrev_tac ‘evaluate (_, s')’
  >> disch_then $ qspec_then ‘s'’ mp_tac
  >> simp [Abbr ‘s'’]
  >> qabbrev_tac ‘memory = s.memory’
  >> SEP_W_TAC
  >> simp [Abbr ‘memory’]
  >> fs [GSYM b2w_ite, dec_clock_def, FLOOKUP_SIMP, i2w_one, n2w_SUC, FLOOKUP_res_var_neq]
  >> qmatch_goalsub_abbrev_tac ‘b2w (dimword (:α) ≤ r)’
  >> disch_then $ qspec_then ‘dimword (:α) ≤ r’ mp_tac
  >> simp []
  >> strip_tac >> SEP_F_TAC
  >> disch_then $ qx_choosel_then [‘m’, ‘l’] assume_tac
  >> qexistsl [‘m’, ‘l’]
  >> simp [mwi_and_pos_neg_def]
  >> rpt (pairarg_tac >> gvs [])
  >> rename1 ‘single_sub _ 0w _ = (y₂, c₁)’
  >> have ‘(-1w * (n2w r + 1w) = ¬y₂) ∧ (dimword (:α) ≤ r ⇔ c₁)’
  >- (
    drule_then assume_tac single_sub_0w_co
    >> simp [Abbr ‘r’, i2w_minus_1, w2n_minus1, b2w_b2n, GSYM word_add_n2w,
             GSYM b2w_def, WORD_NEG1_MUL_NOT]
  )
  >> fs [ones_def, AC STAR_ASSOC STAR_COMM, n2w_SUC, state_component_equality]
QED

Theorem mwi_and_pos_neg_pan_body_thm:
  ∀(xs: α word list) ys rs (s: (α, 'ffi) state) c x y z frame.
    LENGTH xs ≤ LENGTH ys ∧ LENGTH rs = LENGTH xs ∧ LENGTH xs ≤ s.clock ∧
    FLOOKUP s.locals «xs_len» = SOME (Val (n2w (LENGTH xs))) ∧
    FLOOKUP s.locals «c» = SOME (Val (b2w c)) ∧
    FLOOKUP s.locals «xs» = SOME (Val x) ∧
    FLOOKUP s.locals «ys» = SOME (Val y) ∧
    FLOOKUP s.locals «zs» = SOME (Val z) ∧
    (ones x (MAP SOME xs) *
     ones y (MAP SOME ys) *
     ones z rs *
     frame) (fun2set (s.memory, s.memaddrs)) ∧
    byte_dimindex (:α) ∧ 8 < dimindex (:α)
    ⇒
    ∃m l.
      evaluate (mwi_and_pos_neg_pan_body,s) = (
        SOME (Return (Val (i2w 0))),
        s with <| memory := m;
                  locals := FEMPTY;
                  clock := s.clock - LENGTH xs |>) ∧
      (ones x (MAP SOME xs) *
       ones y (MAP SOME ys) *
       ones z (MAP SOME (mwi_and_pos_neg c xs ys)) *
       frame) (fun2set (m, s.memaddrs))
Proof
  rw [mwi_and_pos_neg_pan_body_def]
  >> once_rewrite_tac [GSYM stack_evaluate]
  >> walk
  >> qspecl_then [‘xs’, ‘ys’, ‘rs’, ‘s’, ‘c’, ‘x’, ‘y’, ‘z’, ‘frame’]
                 mp_tac mwi_and_pos_neg_pan_loop_thm
  >> simp [] >> strip_tac >> simp []
  >> rpt (walk >> hsimp []) (* TODO fix *)
  >> simp [shape_of_Val, size_of_sh_with_ctxt_def, stack_def,
           state_component_equality, empty_locals_def]
QED

(** mwi_and_neg_neg_pan *******************************************************)

Theorem mwi_and_neg_neg_pan_loop0_thm[local]:
  ∀(xs: α word list) ys rs (s: (α, 'ffi) state) c d e x y z c' d' e' rs' ys' frame.
    mwi_and_neg_neg_loop0 c d e xs ys = (c', d', e', rs', ys') ∧
    LENGTH rs = LENGTH xs ∧ LENGTH xs ≤ LENGTH ys ∧
    LENGTH xs ≤ s.clock ∧
    FLOOKUP s.locals «c» = SOME (Val (b2w c)) ∧
    FLOOKUP s.locals «d» = SOME (Val (b2w d)) ∧
    FLOOKUP s.locals «e» = SOME (Val (b2w e)) ∧
    FLOOKUP s.locals «xs_len» = SOME (Val (n2w (LENGTH xs))) ∧
    FLOOKUP s.locals «xs» = SOME (Val x) ∧
    FLOOKUP s.locals «ys_len» = SOME (Val (n2w (LENGTH ys))) ∧
    FLOOKUP s.locals «ys» = SOME (Val y) ∧
    FLOOKUP s.locals «zs» = SOME (Val z) ∧
    (ones x (MAP SOME xs) *
     ones y (MAP SOME ys) *
     ones z rs *
     frame) (fun2set (s.memory, s.memaddrs)) ∧
    byte_dimindex (:α) ∧ 8 < dimindex (:α)
    ⇒
    ∃m l.
      evaluate (mwi_and_neg_neg_pan_loop0,s) = (NONE,
                                                s with <| memory := m;
                                                          locals := l;
                                                          clock := s.clock - LENGTH xs |>) ∧
      FLOOKUP l «c» = SOME (Val (b2w c')) ∧
      FLOOKUP l «d» = SOME (Val (b2w d')) ∧
      FLOOKUP l «e» = SOME (Val (b2w e')) ∧
      FLOOKUP l «ys_len» = SOME (Val (n2w (LENGTH ys'))) ∧
      FLOOKUP l «ys» = SOME (Val (el_addr y (LENGTH xs))) ∧
      FLOOKUP l «zs» = SOME (Val (el_addr z (LENGTH xs))) ∧
      (ones x (MAP SOME xs) *
       ones y (MAP SOME ys) *
       ones z (MAP SOME rs') *
       frame) (fun2set (m, s.memaddrs))
Proof
  Induct
  >> rw [mwi_and_neg_neg_pan_loop0_def]
  >- gvs [Once evaluate_def, eval_Var_Local, state_component_equality,
          mwi_and_neg_neg_loop0_def, el_addr_0]
  >> once_rewrite_tac [GSYM stack_evaluate]
  >> ones_is_bounded ‘x’ >> fs []
  >> enter_loop
  >> walk >> hsimp []
  >> walk
  >> simp [dec_clock_record]
  >> fs [ones_def]
  >> SEP_R_TAC
  >> walk
  >> simp [dec_clock_record]
  >> Cases_on ‘ys’ >> fs [ones_def]
  >> SEP_R_TAC
  >> rpt (walk >> hsimp []) (* TODO fix *)
  >> hsimp [dec_clock_record]
  >> Cases_on ‘rs’ >> fs [ones_def]
  >> SEP_R_TAC
  >> rpt (walk >> hsimp []) (* TODO fix *)
  >> simp [GSYM mwi_and_neg_neg_pan_loop0_def]
  >> gvs [mwi_and_neg_neg_loop0_def]
  >> rpt (pairarg_tac >> gvs [])
  >> last_x_assum drule
  >> disch_then drule
  >> qmatch_goalsub_abbrev_tac ‘evaluate (_, s')’
  >> disch_then $ qspec_then ‘s'’ mp_tac
  >> simp [Abbr ‘s'’, FLOOKUP_res_var_neq, FLOOKUP_SIMP]
  >> simp [dec_clock_def, i2w_minus_1, GSYM b2w_ite, b2w_11, WORD_NEG1_MUL_NOT,
           n2w_SUC, i2w_one]
  >> simp [i2w_0, GSYM word_add_n2w, b2w_b2n, n2w_b2n, i2w_minus_1]
  >> qmatch_goalsub_abbrev_tac ‘s.memory⦇z ↦ SOME zv⦈’
  >> qabbrev_tac ‘memory = s.memory’
  >> SEP_W_TAC
  >> simp [Abbr ‘memory’]
  >> strip_tac
  >> SEP_F_TAC
  >> rename1 ‘single_add (x₂ ‖ y₂) 0w e = (z₂,e₁)’
  >> rename1 ‘single_sub h' 0w d = (y₂,d₁)’
  >> qpat_x_assum ‘single_sub _ _ _ = _’ mp_tac
  >> rename1 ‘single_sub h 0w c = (x₂,c₁)’
  >> strip_tac
  >> qmatch_goalsub_abbrev_tac ‘(c₁' ⇔ c₁)’
  >> qmatch_goalsub_abbrev_tac ‘(d₁' ⇔ d₁)’
  >> qmatch_goalsub_abbrev_tac ‘(e₁' ⇔ e₁)’
  >> have ‘z₂ = zv ∧ c₁' = c₁ ∧ d₁' = d₁ ∧ e₁' = e₁’
  >- (
  imp_res_tac single_add_0w_co
  >> imp_res_tac single_sub_0w_co
  >> unabbrev_all_tac >> fs []
  )
  >> strip_tac
  >> gvs [stack_def, state_component_equality, AC STAR_ASSOC STAR_COMM,
          ones_def, el_addr_SUC]
QED

Theorem mwi_and_neg_neg_pan_loop1_thm[local]:
  ∀(ys: α word list) rs (s: (α, 'ffi) state) d e y z e' rs' frame.
    LENGTH rs = LENGTH ys ∧ LENGTH ys ≤ s.clock ∧
    mwi_and_neg_neg_loop1 d e ys = (e', rs') ∧
    FLOOKUP s.locals «d» = SOME (Val (b2w d)) ∧
    FLOOKUP s.locals «e» = SOME (Val (b2w e)) ∧
    FLOOKUP s.locals «ys_len» = SOME (Val (n2w (LENGTH ys))) ∧
    FLOOKUP s.locals «ys» = SOME (Val y) ∧
    FLOOKUP s.locals «zs» = SOME (Val z) ∧
    (ones y (MAP SOME ys) *
     ones z rs *
     frame) (fun2set (s.memory, s.memaddrs)) ∧
    byte_dimindex (:α) ∧ 8 < dimindex (:α)
    ⇒
    ∃m l.
      evaluate (mwi_and_neg_neg_pan_loop1,s) = (NONE,
        s with <| memory := m;
                  locals := l;
                  clock := s.clock - LENGTH ys |>) ∧
      FLOOKUP l «e» = SOME (Val (b2w e')) ∧
      FLOOKUP l «zs» = SOME (Val (el_addr z (LENGTH ys))) ∧
      (ones y (MAP SOME ys) *
       ones z (MAP SOME rs') *
       frame) (fun2set (m, s.memaddrs))
Proof
  Induct
  >> rw [mwi_and_neg_neg_pan_loop1_def]
  >- fs [Once evaluate_def, eval_Var_Local, state_component_equality,
         mwi_and_neg_neg_loop1_def, el_addr_0]
  >> once_rewrite_tac [GSYM stack_evaluate]
  >> ones_is_bounded ‘y’ >> fs []
  >> enter_loop
  >> walk >> hsimp []
  >> walk
  >> simp [dec_clock_record]
  >> fs [ones_def]
  >> SEP_R_TAC
  >> rpt (walk >> hsimp []) (* TODO fix *)
  >> simp [dec_clock_record]
  >> Cases_on ‘rs’ >> fs [ones_def]
  >> SEP_R_TAC
  >> rpt (walk >> hsimp []) (* TODO fix *)
  >> simp [GSYM mwi_and_neg_neg_pan_loop1_def]
  >> gvs [mwi_and_neg_neg_loop1_def]
  >> rpt (pairarg_tac >> gvs [])
  >> last_x_assum drule
  >> qmatch_goalsub_abbrev_tac ‘evaluate (_, s')’
  >> disch_then $ qspec_then ‘s'’ mp_tac
  >> simp [Abbr ‘s'’, FLOOKUP_res_var_neq, FLOOKUP_SIMP]
  >> simp [dec_clock_def, i2w_minus_1, GSYM b2w_ite, b2w_11, WORD_NEG1_MUL_NOT,
           n2w_SUC, i2w_one]
  >> qmatch_goalsub_abbrev_tac ‘s.memory⦇z ↦ SOME zv⦈’
  >> qabbrev_tac ‘memory = s.memory’
  >> SEP_W_TAC
  >> simp [Abbr ‘memory’]
  >> qmatch_goalsub_abbrev_tac ‘mwi_and_neg_neg_loop1 d₁' e₁' _’
  >> rename1 ‘single_sub h 0w d = (y₂,d₁)’
  >> rename1 ‘single_add y₂ 0w e = (z',e₁)’
  >> have ‘z' = zv ∧ d₁' = d₁ ∧ e₁' = e₁’
  >- (
    imp_res_tac single_add_0w_co
    >> imp_res_tac single_sub_0w_co
    >> unabbrev_all_tac
    >> gvs [i2w_0, b2w_b2n, GSYM word_add_n2w, n2w_b2n, n2w_mod]
    >> have ‘h + b2w d + -1w = n2w (b2n d + (w2n h + w2n (-1w :α word)))’
    >- simp [GSYM word_add_n2w, n2w_b2n]
    >> simp []
  )
  >> gvs []
  >> strip_tac
  >> SEP_F_TAC
  >> strip_tac
  >> fs [stack_def, state_component_equality, AC STAR_ASSOC STAR_COMM,
         ones_def, el_addr_SUC]
QED

Theorem mwi_and_neg_neg_loop0_imp[local]:
  ∀c d e xs ys c' d' e' rs ys'.
    mwi_and_neg_neg_loop0 c d e xs ys = (c',d',e',rs,ys') ∧
    LENGTH xs ≤ LENGTH ys ⇒
    ys' = DROP (LENGTH xs) ys ∧ LENGTH rs = LENGTH xs
Proof  (* a bit slow *)
  recInduct mwi_and_neg_neg_loop0_ind
  >> rpt strip_tac
  >> gvs [mwi_and_neg_neg_loop0_def]
  >> rpt (pairarg_tac >> gvs [])
QED

Theorem mwi_and_neg_neg_loop1_imp[local]:
  ∀d e ys e' rs.
    mwi_and_neg_neg_loop1 d e ys = (e',rs) ⇒ LENGTH rs = LENGTH ys
Proof
  recInduct mwi_and_neg_neg_loop1_ind
  >> rw [mwi_and_neg_neg_loop1_def]
  >> rpt (pairarg_tac >> gvs [])
QED

Theorem LENGTH_mwi_and_neg_neg[local]:
  ∀xs ys c d e.
    LENGTH xs ≤ LENGTH ys ⇒ LENGTH (mwi_and_neg_neg c d e xs ys) = LENGTH ys + 1
Proof
  rw [mwi_and_neg_neg_def]
  >> rpt (pairarg_tac >> gvs [])
  >> drule_all_then assume_tac mwi_and_neg_neg_loop0_imp
  >> drule_all_then assume_tac mwi_and_neg_neg_loop1_imp
  >> IF_CASES_TAC >> gvs []
QED

Theorem mwi_and_neg_neg_pan_body_thm[local]:
  ∀(xs: α word list) ys rs (s: (α, 'ffi) state) c d e x y z frame.
    LENGTH rs = LENGTH ys + 1 ∧
    LENGTH xs ≤ LENGTH ys ∧
    LENGTH ys ≤ s.clock ∧
    FLOOKUP s.locals «c» = SOME (Val (b2w c)) ∧
    FLOOKUP s.locals «d» = SOME (Val (b2w d)) ∧
    FLOOKUP s.locals «e» = SOME (Val (b2w e)) ∧
    FLOOKUP s.locals «xs_len» = SOME (Val (n2w (LENGTH xs))) ∧
    FLOOKUP s.locals «xs» = SOME (Val x) ∧
    FLOOKUP s.locals «ys_len» = SOME (Val (n2w (LENGTH ys))) ∧
    FLOOKUP s.locals «ys» = SOME (Val y) ∧
    FLOOKUP s.locals «zs» = SOME (Val z) ∧
    (ones x (MAP SOME xs) *
     ones y (MAP SOME ys) *
     ones z rs *
     frame) (fun2set (s.memory, s.memaddrs)) ∧
    byte_dimindex (:α) ∧ 8 < dimindex (:α)
    ⇒
    ∃m.
      evaluate (mwi_and_neg_neg_pan_body,s) = (
        SOME (Return (Val (i2w 0))),
        s with <| memory := m;
                  locals := FEMPTY;
                  clock := s.clock - LENGTH ys |>) ∧
      (ones x (MAP SOME xs) *
       ones y (MAP SOME ys) *
       ones z (MAP SOME (mwi_and_neg_neg c d e xs ys)) *
       frame) (fun2set (m, s.memaddrs))
Proof
  rw [mwi_and_neg_neg_pan_body_def, mwi_and_neg_neg_def]
  >> rpt (pairarg_tac >> gvs [])
  >> rename1 ‘mwi_and_neg_neg_loop0 c d e xs ys = (c₁,d₁,e₁,rs₁,ys')’
  >> rename1 ‘mwi_and_neg_neg_loop1 d₁ e₁ ys' = (e₂,rs')’
  >> have ‘∃zs₁ zs₂ zv.
       rs = zs₁ ++ zs₂ ++ [zv] ∧
       LENGTH zs₁ = LENGTH xs ∧ LENGTH zs₂ = LENGTH ys'’
  >- (
    drule_all_then assume_tac mwi_and_neg_neg_loop0_imp
    >> qexistsl [‘TAKE (LENGTH xs) (FRONT rs)’, ‘DROP (LENGTH xs) (FRONT rs)’,
                 ‘LAST rs’]
    >> Cases_on ‘rs = []’ >- gvs []
    >> gvs [LENGTH_FRONT, APPEND_FRONT_LAST]
  )
  >> gvs [ones_append]
  >> once_rewrite_tac [GSYM stack_evaluate]
  >> walk
  >> qspecl_then [‘xs’, ‘ys’, ‘zs₁’, ‘s’, ‘c’, ‘d’, ‘e’, ‘x’, ‘y’, ‘z’]
       mp_tac mwi_and_neg_neg_pan_loop0_thm
  >> simp [ones_append, LENGTH_TAKE]
  >> strip_tac >> SEP_F_TAC
  (* TODO Something like SEP_X_F_TAC *)
  >> qpat_x_assum ‘_ (fun2set _)’ kall_tac
  >> strip_tac
  >> hsimp []
  >> rpt (walk >> hsimp []) (* TODO fix *)
  >> qmatch_goalsub_abbrev_tac ‘evaluate (_, s')’
  >> qspecl_then
       [‘ys'’, ‘zs₂’,
        ‘s'’, ‘d₁’, ‘e₁’, ‘el_addr y (LENGTH xs)’, ‘el_addr z (LENGTH xs)’]
       mp_tac mwi_and_neg_neg_pan_loop1_thm
  >> drule mwi_and_neg_neg_loop0_imp
  >> impl_tac >- simp []
  >> strip_tac >> gvs []
  >> drule_all_then assume_tac mwi_and_neg_neg_loop1_imp
  >> simp [Abbr ‘s'’]
  (* TODO Is it worth it to write a tactic that automatically finds the
     current value of the list? *)
  >> qspecl_then [‘LENGTH xs’, ‘y’, ‘MAP SOME ys’] assume_tac ones_TAKE_DROP
  >> gvs [MAP_DROP]
  >> strip_tac >> SEP_F_TAC
  (* TODO Something like SEP_X_F_TAC *)
  >> qpat_x_assum ‘_ (fun2set _)’ kall_tac
  >> strip_tac
  >> hsimp []
  >> rpt (walk >> hsimp []) (* TODO fix *)
  >> gvs [el_addr_el_addr, ones_def]
  >> SEP_R_TAC
  >> walk
  >> simp [stack_def, shape_of_Val, size_of_sh_with_ctxt_def,
           state_component_equality, empty_locals_def]
  (* TODO Something like SEP_X_W_TAC *)
  >> SEP_W_TAC
  >> Cases_on ‘e₂’
  >> gvs [AC STAR_ASSOC STAR_COMM, i2w_one, i2w_0, ones_append, ones_def,
          b2w_ite]
QED

(** copy_words ****************************************************************)

Theorem copy_words_loop_thm[local]:
  ∀rs xs (s: (α, 'ffi) state) z x frame.
    LENGTH rs ≤ LENGTH xs ∧ LENGTH xs ≤ s.clock ∧
    FLOOKUP s.locals «to» = SOME (Val z) ∧
    FLOOKUP s.locals «from» = SOME (Val x) ∧
    FLOOKUP s.locals «num» = SOME (Val (n2w (LENGTH rs))) ∧
    (ones z rs * ones x (MAP SOME xs) * frame)
      (fun2set (s.memory, s.memaddrs)) ∧
    byte_dimindex (:α) ∧ 8 < dimindex (:α)
    ⇒
    ∃m l.
      evaluate (copy_words_loop,s) = (NONE,
         s with <| memory := m;
                   locals := l;
                   clock := s.clock - (LENGTH rs) |>) ∧
      (ones z (TAKE (LENGTH rs) (MAP SOME xs)) * ones x (MAP SOME xs) * frame)
        (fun2set (m, s.memaddrs))
Proof
  Induct >> rw [copy_words_loop_def]
  >- (simp [Once evaluate_def, eval_Var_Local, state_component_equality])
  >> once_rewrite_tac [GSYM stack_evaluate]
  >> enter_loop
  >> walk
  >> ones_is_bounded ‘z’ >> fs []
  >> hsimp []
  >> walk
  (* TODO instead of dec_clock_def, can we add something specific to a simp
     that runs while walking *)
  >> simp [dec_clock_def]
  >> Cases_on ‘xs’ >> fs [ones_def]
  >> SEP_R_TAC >> simp []
  >> walk
  >> simp [dec_clock_def]
  >> SEP_R_TAC >> simp []
  >> rpt (walk >> hsimp []) (* TODO fix *)
  >> simp [GSYM copy_words_loop_def]
  >> first_x_assum drule
  >> qmatch_goalsub_abbrev_tac ‘evaluate (_, s')’
  >> disch_then $ qspec_then ‘s'’ mp_tac
  >> simp [Abbr ‘s'’, dec_clock_def, FLOOKUP_res_var_neq, FLOOKUP_SIMP, n2w_SUC]
  >> simp [WORD_NEG1_MUL_NOT, i2w_one]
  >> qabbrev_tac ‘memory = s.memory’
  >> SEP_W_TAC
  >> simp [Abbr ‘memory’]
  >> strip_tac >> SEP_F_TAC
  >> strip_tac
  >> simp [state_component_equality, stack_def]
  >> fs [AC STAR_ASSOC STAR_COMM]
QED

Theorem copy_words_body_thm[local]:
  ∀xs rs (s: (α, 'ffi) state) z x frame.
    LENGTH rs ≤ LENGTH xs ∧ LENGTH xs ≤ s.clock ∧
    FLOOKUP s.locals «to» = SOME (Val z) ∧
    FLOOKUP s.locals «from» = SOME (Val x) ∧
    FLOOKUP s.locals «num» = SOME (Val (n2w (LENGTH rs))) ∧
    (ones z rs * ones x (MAP SOME xs) * frame)
      (fun2set (s.memory, s.memaddrs)) ∧
    byte_dimindex (:α) ∧ 8 < dimindex (:α)
    ⇒
    ∃m l.
      evaluate (copy_words_body,s) = (
        SOME (Return (Val (i2w 0))),
         s with <| memory := m;
                   locals := FEMPTY;
                   clock := s.clock - LENGTH rs |>) ∧
      (ones z (TAKE (LENGTH rs) (MAP SOME xs)) * ones x (MAP SOME xs) * frame)
        (fun2set (m, s.memaddrs))
Proof
  rw [copy_words_body_def]
  >> once_rewrite_tac [GSYM stack_evaluate]
  >> walk
  >> drule copy_words_loop_thm
  >> disch_then drule
  >> simp []
  >> strip_tac >> SEP_F_TAC >> simp []
  >> strip_tac >> simp []
  >> rpt (walk >> hsimp []) (* TODO fix *)
  >> simp [i2w_0, shape_of_Val, size_of_sh_with_ctxt_def, stack_def,
           state_component_equality, empty_locals_def]
QED

(** mwi_and_neg_pos_pan *******************************************************)

Theorem mwi_and_neg_pos_loop_imp[local]:
  ∀c xs ys zs ys'.
    mwi_and_neg_pos_loop c xs ys = (zs, ys') ∧ LENGTH xs ≤ LENGTH ys  ⇒
    LENGTH zs = LENGTH xs ∧ ys' = DROP (LENGTH xs) ys
Proof
  recInduct mwi_and_neg_pos_loop_ind
  >> rw [mwi_and_neg_pos_loop_def]
  >> rpt (pairarg_tac >> gvs [mwi_and_neg_pos_loop_def])
QED

Theorem mwi_and_neg_pos_pan_loop_thm[local]:
  ∀(xs: α word list) ys rs (s: (α, 'ffi) state) c x y z zs ys' frame.
    LENGTH xs ≤ LENGTH ys ∧
    LENGTH rs = LENGTH xs ∧ LENGTH xs ≤ s.clock ∧
    mwi_and_neg_pos_loop c xs ys = (zs, ys') ∧
    FLOOKUP s.locals «c» = SOME (Val (b2w c)) ∧
    FLOOKUP s.locals «xs_len» = SOME (Val (n2w (LENGTH xs))) ∧
    FLOOKUP s.locals «xs» = SOME (Val x) ∧
    FLOOKUP s.locals «ys_len» = SOME (Val (n2w (LENGTH ys))) ∧
    FLOOKUP s.locals «ys» = SOME (Val y) ∧
    FLOOKUP s.locals «zs» = SOME (Val z) ∧
    (ones x (MAP SOME xs) *
     ones y (MAP SOME ys) *
     ones z rs *
     frame) (fun2set (s.memory, s.memaddrs)) ∧
    byte_dimindex (:α) ∧ 8 < dimindex (:α)
    ⇒
    ∃m l.
      evaluate (mwi_and_neg_pos_pan_loop,s) = (NONE,
         s with <| memory := m;
                   locals := l;
                   clock := s.clock - LENGTH xs |>) ∧
      FLOOKUP l «ys_len» = SOME (Val (n2w (LENGTH ys'))) ∧
      FLOOKUP l «ys» = SOME (Val (el_addr y (LENGTH xs))) ∧
      FLOOKUP l «zs» = SOME (Val (el_addr z (LENGTH xs))) ∧
      (ones x (MAP SOME xs) *
       ones y (MAP SOME ys) *
       ones z (MAP SOME zs) *
       frame) (fun2set (m, s.memaddrs))
Proof
  Induct >> rw [mwi_and_neg_pos_loop_def]
  >- (simp [mwi_and_neg_pos_pan_loop_def, Once evaluate_def, eval_Var_Local,
            state_component_equality, el_addr_0])
  >> once_rewrite_tac [GSYM stack_evaluate]
  >> hsimp [mwi_and_neg_pos_pan_loop_def]
  >> ones_is_bounded ‘x’ >> fs []
  >> enter_loop
  >> walk
  >> hsimp []
  >> walk
  >> simp [dec_clock_record]
  >> fs [ones_def] >> SEP_R_TAC
  >> walk
  >> simp [dec_clock_record]
  >> Cases_on ‘ys’ >> fs [ones_def] >> SEP_R_TAC
  >> rpt (walk >> hsimp []) (* TODO fix *)
  >> simp [dec_clock_record]
  >> Cases_on ‘rs’ >> fs [ones_def] >> SEP_R_TAC
  >> rpt (walk >> hsimp []) (* TODO fix *)
  >> once_rewrite_tac [GSYM mwi_and_neg_pos_pan_loop_def]
  >> qmatch_goalsub_abbrev_tac ‘evaluate (_, s')’
  >> fs [mwi_and_neg_pos_loop_def]
  >> rpt (pairarg_tac >> gvs [])
  >> rename1 ‘single_sub h 0w c = (x₂,c₁)’
  >> last_x_assum drule
  >> disch_then drule
  >> disch_then $ qspecl_then [‘s'’, ‘c₁’] mp_tac
  >> simp [Abbr ‘s'’, FLOOKUP_res_var_neq, FLOOKUP_SIMP]
  >> simp [dec_clock_def, i2w_minus_1, GSYM b2w_ite, b2w_11, n2w_SUC, i2w_one]
  >> qmatch_goalsub_abbrev_tac ‘(c₁' ⇔ c₁)’
  >> qmatch_goalsub_abbrev_tac ‘s.memory⦇z ↦ SOME zv⦈’
  >> qmatch_goalsub_abbrev_tac ‘ones _ (SOME zv'::_)’
  >> qabbrev_tac ‘memory = s.memory’
  >> SEP_W_TAC
  >> simp [Abbr ‘memory’]
  >> have ‘(c₁' ⇔ c₁) ∧ (zv' = zv)’
  >- (
    imp_res_tac single_sub_0w_co
    >> unabbrev_all_tac
    >> gvs [b2w_b2n, GSYM word_add_n2w, n2w_b2n, WORD_NEG1_MUL_NOT]
  )
  >> simp []
  >> strip_tac >> SEP_F_TAC >> strip_tac
  >> drule_all_then assume_tac mwi_and_neg_pos_loop_imp
  >> simp [stack_def, state_component_equality, ones_def, ADD1, GSYM el_addr_SUC]
  >> fs [AC STAR_ASSOC STAR_COMM]
QED

Theorem mwi_and_neg_pos_pan_body_thm[local]:
  ∀(xs: α word list) ys rs (s: (α, 'ffi) state) c x y z frame.
    LENGTH xs ≤ LENGTH ys ∧
    LENGTH rs = LENGTH ys ∧ LENGTH rs + 1 ≤ s.clock ∧
    FLOOKUP s.code «copy_words» = SOME ^copy_words_code ∧
    FLOOKUP s.locals «c» = SOME (Val (b2w c)) ∧
    FLOOKUP s.locals «xs_len» = SOME (Val (n2w (LENGTH xs))) ∧
    FLOOKUP s.locals «xs» = SOME (Val x) ∧
    FLOOKUP s.locals «ys_len» = SOME (Val (n2w (LENGTH ys))) ∧
    FLOOKUP s.locals «ys» = SOME (Val y) ∧
    FLOOKUP s.locals «zs» = SOME (Val z) ∧
    (ones x (MAP SOME xs) *
     ones y (MAP SOME ys) *
     ones z rs *
     frame) (fun2set (s.memory, s.memaddrs)) ∧
    byte_dimindex (:α) ∧ 8 < dimindex (:α)
    ⇒
    ∃m l clk.
      evaluate (mwi_and_neg_pos_pan_body,s) = (
         SOME (Return (Val (i2w 0))),
         s with <| memory := m;
                   locals := l;
                   clock := s.clock − (LENGTH ys + 1) |>) ∧
      (ones x (MAP SOME xs) *
       ones y (MAP SOME ys) *
       ones z (MAP SOME (mwi_and_neg_pos c xs ys)) *
       frame) (fun2set (m, s.memaddrs))
Proof
  rw [mwi_and_neg_pos_pan_body_def, mwi_and_neg_pos_def]
  >> rpt (pairarg_tac >> gvs [])
  >> have ‘∃zs₁ zs₂.
       rs = zs₁ ++ zs₂ ∧ LENGTH zs₁ = LENGTH xs ∧
       LENGTH zs₂ = LENGTH ys - LENGTH xs’
  >- (irule_at Any $ GSYM TAKE_DROP >> qexists ‘LENGTH xs’ >> simp [])
  >> gvs [ones_append]
  >> once_rewrite_tac [GSYM stack_evaluate]
  >> walk
  >> qspecl_then [‘LENGTH xs’, ‘y’, ‘MAP SOME ys’] assume_tac ones_TAKE_DROP
  >> gvs [MAP_DROP]
  >> qspecl_then [‘xs’, ‘ys’, ‘zs₁’, ‘s’ ,‘c’, ‘x’, ‘y’, ‘z’]
       mp_tac mwi_and_neg_pos_pan_loop_thm
  >> simp []
  >> strip_tac >> SEP_F_TAC
  >> strip_tac >> simp []
  >> rpt (walk >> hsimp []) (* TODO fix *)
  >> hsimp []
  >> qmatch_goalsub_abbrev_tac ‘evaluate (_, s')’
  >> fs [GSYM MAP_DROP]
  >> qspecl_then
     [‘DROP (LENGTH xs) ys’, ‘zs₂’, ‘s'’, ‘el_addr z (LENGTH xs)’,
      ‘el_addr y (LENGTH xs)’]
     mp_tac copy_words_body_thm
  >> simp [Abbr ‘s'’, dec_clock_def, FLOOKUP_SIMP, FUPDATE_LIST_THM]
  >> drule_all_then assume_tac mwi_and_neg_pos_loop_imp >> simp []
  >> strip_tac >> SEP_F_TAC >> strip_tac >> simp []
  >> walk
  >> gvs [stack_def, shape_of_Val, state_component_equality,
          empty_locals_def, AC STAR_ASSOC STAR_COMM, TAKE_LENGTH_ID_rwt]
QED

(** mwi_and_neg_pos_fix_pan ***************************************************)

Theorem LENGTH_mwi_and_neg_pos_loop[local]:
  ∀c xs ys rs ys'.
    mwi_and_neg_pos_loop c xs ys = (rs, ys') ⇒
    LENGTH rs + LENGTH ys' = LENGTH ys
Proof
  recInduct mwi_and_neg_pos_loop_ind
  >> rw [mwi_and_neg_pos_loop_def]
  >> rpt (pairarg_tac >> gvs [])
QED

Theorem LENGTH_mwi_and_neg_pos[local]:
  ∀c xs ys. LENGTH (mwi_and_neg_pos c xs ys) = LENGTH ys
Proof
  rw [mwi_and_neg_pos_def]
  >> rpt (pairarg_tac >> gvs [])
  >> drule LENGTH_mwi_and_neg_pos_loop >> simp []
QED

Theorem mwi_and_neg_pos_fix_pan_body_thm[local]:
  ∀(xs: α word list) ys rs (s: (α, 'ffi) state) x y z frame.
    LENGTH xs ≤ LENGTH ys ∧
    LENGTH rs = LENGTH ys ∧
    2 * LENGTH rs + 3 ≤ s.clock ∧
    FLOOKUP s.code «copy_words» = SOME ^copy_words_code ∧
    FLOOKUP s.code «mwi_and_neg_pos_pan» = SOME ^mwi_and_neg_pos_pan_code ∧
    FLOOKUP s.code «mw_fix_pan» = SOME ^mw_fix_pan_code ∧
    FLOOKUP s.locals «xs_len» = SOME (Val (n2w (LENGTH xs))) ∧
    FLOOKUP s.locals «xs» = SOME (Val x) ∧
    FLOOKUP s.locals «ys_len» = SOME (Val (n2w (LENGTH ys))) ∧
    FLOOKUP s.locals «ys» = SOME (Val y) ∧
    FLOOKUP s.locals «zs» = SOME (Val z) ∧
    (ones x (MAP SOME xs) *
     ones y (MAP SOME ys) *
     ones z rs *
     frame) (fun2set (s.memory, s.memaddrs)) ∧
    byte_dimindex (:α) ∧ 8 < dimindex (:α)
    ⇒
    ∃m l clk rs'.
      evaluate (mwi_and_neg_pos_fix_pan_body,s) = (
        SOME (Return (Val
          (n2w (LENGTH (mw_fix (mwi_and_neg_pos F xs ys)))))),
        s with <| memory := m;
                  locals := l;
                  clock := clk |>) ∧
      LENGTH rs' = LENGTH rs - LENGTH (mw_fix (mwi_and_neg_pos F xs ys)) ∧
      (ones x (MAP SOME xs) *
       ones y (MAP SOME ys) *
       ones z (MAP SOME (mw_fix (mwi_and_neg_pos F xs ys))) *
       ones (el_addr z (LENGTH (mw_fix (mwi_and_neg_pos F xs ys)))) rs' *
       frame) (fun2set (m, s.memaddrs))
Proof
  rw [mwi_and_neg_pos_fix_pan_body_def]
  >> once_rewrite_tac [GSYM stack_evaluate]
  >> walk
  >> hsimp [FUPDATE_LIST_THM]
  >> qmatch_goalsub_abbrev_tac ‘evaluate (_, s')’
  >> qspecl_then [‘xs’, ‘ys’, ‘rs’, ‘s'’, ‘F’, ‘x’, ‘y’, ‘z’, ‘frame’] mp_tac
       mwi_and_neg_pos_pan_body_thm
  >> simp [Abbr ‘s'’, FLOOKUP_SIMP, dec_clock_def, i2w_0, b2w_ite]
  >> strip_tac >> simp []
  >> rpt (walk >> simp []) (* TODO Fix *)
  >> qmatch_goalsub_abbrev_tac ‘evaluate (_, s')’
  >> qspecl_then [‘mwi_and_neg_pos F xs ys’, ‘s'’, ‘z’] mp_tac
       mw_fix_pan_body_thm
  >> simp [Abbr ‘s'’, dec_clock_def, LENGTH_mwi_and_neg_pos, FUPDATE_LIST_THM,
           FLOOKUP_SIMP, GSYM el_addr_def]
  >> strip_tac >> SEP_F_TAC
  >> strip_tac >> simp []
  >> rpt (walk >> simp []) (* TODO fix *)
  >> hsimp [shape_of_Val]
  (* TODO make shape_of_val part of our tactics simplification steps? *)
  >> walk
  >> hsimp [set_var_record, shape_of_Val, size_of_sh_with_ctxt_def]
  >> simp [stack_def, empty_locals_def, set_var_def]
  >> simp [state_component_equality]
  >> qexists ‘MAP SOME rest’
  >> conj_tac
  >- (
    qpat_assum ‘_ = _ ++ _’ (assume_tac o Q.AP_TERM ‘LENGTH’)
    >> fs [LENGTH_mwi_and_neg_pos]
  )
  >> fs [AC STAR_ASSOC STAR_COMM]
QED

(** mwi_and_pos_neg_fix_pan ***************************************************)

Theorem LENGTH_mwi_and_pos_neg:
  ∀c xs ys.
    LENGTH xs ≤ LENGTH ys ⇒
    LENGTH (mwi_and_pos_neg c xs ys) = LENGTH xs
Proof
  recInduct mwi_and_pos_neg_ind
  >> rw [mwi_and_pos_neg_def]
  >> rpt (pairarg_tac >> gvs [])
QED

(* xs is positive, ys is negative *)
Theorem mwi_and_pos_neg_fix_pan_body_thm[local]:
  ∀(xs: α word list) ys rs (s: (α, 'ffi) state) x y z frame.
    LENGTH xs ≤ LENGTH ys ∧
    LENGTH rs = LENGTH xs ∧
    2 * LENGTH rs + 2 ≤ s.clock ∧
    FLOOKUP s.code «mwi_and_pos_neg_pan» = SOME ^mwi_and_pos_neg_pan_code ∧
    FLOOKUP s.code «mw_fix_pan» = SOME ^mw_fix_pan_code ∧
    FLOOKUP s.locals «xs_len» = SOME (Val (n2w (LENGTH xs))) ∧
    FLOOKUP s.locals «xs» = SOME (Val x) ∧
    FLOOKUP s.locals «ys» = SOME (Val y) ∧
    FLOOKUP s.locals «zs» = SOME (Val z) ∧
    (ones x (MAP SOME xs) *
     ones y (MAP SOME ys) *
     ones z rs *
     frame) (fun2set (s.memory, s.memaddrs)) ∧
    byte_dimindex (:α) ∧ 8 < dimindex (:α)
    ⇒
    ∃m l clk rs'.
      evaluate (mwi_and_pos_neg_fix_pan_body,s) = (
        SOME (Return (Val
          (n2w (LENGTH (mw_fix (mwi_and_pos_neg F xs ys)))))),
        s with <| memory := m;
                  locals := l;
                  clock := clk |>) ∧
      LENGTH rs' = LENGTH rs - LENGTH (mw_fix (mwi_and_pos_neg F xs ys)) ∧
      (ones x (MAP SOME xs) *
       ones y (MAP SOME ys) *
       ones z (MAP SOME (mw_fix (mwi_and_pos_neg F xs ys))) *
       ones (el_addr z (LENGTH (mw_fix (mwi_and_pos_neg F xs ys)))) rs' *
       frame) (fun2set (m, s.memaddrs))
Proof
  rw [mwi_and_pos_neg_fix_pan_body_def]
  >> once_rewrite_tac [GSYM stack_evaluate]
  >> walk
  >> hsimp [FUPDATE_LIST_THM]
  >> qmatch_goalsub_abbrev_tac ‘evaluate (_, s')’
  >> qspecl_then [‘xs’, ‘ys’, ‘rs’, ‘s'’, ‘F’, ‘x’, ‘y’, ‘z’, ‘frame’] mp_tac
       mwi_and_pos_neg_pan_body_thm
  >> simp [Abbr ‘s'’, FLOOKUP_SIMP, dec_clock_def, i2w_0, b2w_ite]
  >> strip_tac >> simp []
  >> rpt (walk >> simp []) (* TODO Fix *)
  >> qmatch_goalsub_abbrev_tac ‘evaluate (_, s')’
  >> qspecl_then [‘mwi_and_pos_neg F xs ys’, ‘s'’, ‘z’] mp_tac
       mw_fix_pan_body_thm
  >> simp [Abbr ‘s'’, dec_clock_def, Req0 LENGTH_mwi_and_pos_neg,
           FUPDATE_LIST_THM, FLOOKUP_SIMP, GSYM el_addr_def]
  >> strip_tac >> SEP_F_TAC
  >> strip_tac >> simp []
  >> rpt (walk >> simp []) (* TODO fix *)
  >> hsimp [shape_of_Val]
  (* TODO make shape_of_val part of our tactics simplification steps? *)
  >> walk
  >> hsimp [set_var_record, shape_of_Val, size_of_sh_with_ctxt_def]
  >> simp [stack_def, empty_locals_def, set_var_def]
  >> simp [state_component_equality]
  >> qexists ‘MAP SOME rest’
  >> conj_tac
  >- (
    qpat_assum ‘_ = _ ++ _’ (assume_tac o Q.AP_TERM ‘LENGTH’)
    >> gvs [Req0 LENGTH_mwi_and_pos_neg]
  )
  >> fs [AC STAR_ASSOC STAR_COMM]
QED

(** mwi_and_mixed_fix_pan *****************************************************)

(* xs is negative, ys is positive *)
Theorem mwi_and_mixed_fix_pan_body_thm[local]:
  ∀(xs: α word list) ys rs (s: (α, 'ffi) state) x y z frame.
    LENGTH rs = LENGTH ys ∧
    2 * LENGTH rs + 4 ≤ s.clock ∧
    FLOOKUP s.code «mw_fix_pan» = SOME ^mw_fix_pan_code ∧
    FLOOKUP s.code «copy_words» = SOME ^copy_words_code ∧
    FLOOKUP s.code «mwi_and_neg_pos_pan» = SOME ^mwi_and_neg_pos_pan_code ∧
    FLOOKUP s.code «mwi_and_neg_pos_fix_pan» =
      SOME ^mwi_and_neg_pos_fix_pan_code ∧
    FLOOKUP s.code «mwi_and_pos_neg_pan» = SOME ^mwi_and_pos_neg_pan_code ∧
    FLOOKUP s.code «mwi_and_pos_neg_fix_pan» =
      SOME ^mwi_and_pos_neg_fix_pan_code ∧
    FLOOKUP s.locals «xs_len» = SOME (Val (n2w (LENGTH xs))) ∧
    FLOOKUP s.locals «xs» = SOME (Val x) ∧
    FLOOKUP s.locals «ys_len» = SOME (Val (n2w (LENGTH ys))) ∧
    FLOOKUP s.locals «ys» = SOME (Val y) ∧
    FLOOKUP s.locals «zs» = SOME (Val z) ∧
    (ones x (MAP SOME xs) *
     ones y (MAP SOME ys) *
     ones z rs *
     frame) (fun2set (s.memory, s.memaddrs)) ∧
    byte_dimindex (:α) ∧ 8 < dimindex (:α)
    ⇒
    ∃m l clk rs'.
      evaluate (mwi_and_mixed_fix_pan_body,s) = (
        SOME (Return (RStruct
          [Val 0w; Val (n2w (LENGTH (mw_fix (mwi_and_mixed xs ys))))])),
        s with <| memory := m;
                  locals := l;
                  clock := clk |>) ∧
      LENGTH rs' = LENGTH rs - LENGTH (mw_fix (mwi_and_mixed xs ys)) ∧
      (ones x (MAP SOME xs) *
       ones y (MAP SOME ys) *
       ones z (MAP SOME (mw_fix (mwi_and_mixed xs ys))) *
       ones (el_addr z (LENGTH (mw_fix (mwi_and_mixed xs ys)))) rs' *
       frame) (fun2set (m, s.memaddrs))
Proof
  rw [mwi_and_mixed_fix_pan_body_def]
  >> ones_is_bounded ‘x’
  >> ones_is_bounded ‘y’
  >> fs []
  >> once_rewrite_tac [GSYM stack_evaluate]  (* TODO make tactic *)
  >> walk
  >> IF_CASES_TAC
  >> walk
  >> qmatch_goalsub_abbrev_tac ‘evaluate (_, s')’
  >- (
    qspecl_then [‘xs’, ‘ys’, ‘rs’, ‘s'’, ‘x’, ‘y’, ‘z’, ‘frame’] mp_tac
      mwi_and_neg_pos_fix_pan_body_thm
    >> simp [Abbr ‘s'’, dec_clock_def]
    >> impl_tac
    >- simp [FUPDATE_LIST_THM, FLOOKUP_SIMP]
    >> strip_tac >> simp []
    >> rpt (walk >> hsimp []) (* TODO fix *)
    >> hsimp [shape_of_RStruct_One_One, set_var_def, size_of_sh_with_ctxt_def]
    >> rpt (walk >> hsimp []) (* TODO fix *)
    >> hsimp [i2w_0]
    >> simp [empty_locals_def, state_component_equality, set_var_record,
             dec_clock_record, stack_def, mwi_and_mixed_def]
    >> qpat_assum ‘LENGTH _ = _ - _’ $ irule_at Any
    >> fs [AC STAR_ASSOC STAR_COMM]
  )
  >> qspecl_then [‘ys’, ‘xs’, ‘rs’, ‘s'’, ‘y’, ‘x’, ‘z’] mp_tac
       mwi_and_pos_neg_fix_pan_body_thm
  >> simp [Abbr ‘s'’, dec_clock_def, FUPDATE_LIST_THM, FLOOKUP_SIMP]
  >> strip_tac >> SEP_F_TAC
  >> strip_tac >> simp []
  >> rpt (walk >> hsimp []) (* TODO fix *)
  >> hsimp [shape_of_RStruct_One_One, set_var_def, size_of_sh_with_ctxt_def]
  >> rpt (walk >> hsimp []) (* TODO fix *)
  >> hsimp [i2w_0]
  >> simp [empty_locals_def, state_component_equality, set_var_record,
           dec_clock_record, stack_def, mwi_and_mixed_def]
  >> qpat_assum ‘LENGTH _ = _ - _’ $ irule_at Any
  >> fs [AC STAR_ASSOC STAR_COMM]
QED

(** mwi_and_neg_neg_fix_pan ***************************************************)

Theorem mwi_and_neg_neg_fix_pan_body_thm[local]:
  ∀(xs: α word list) ys rs (s: (α, 'ffi) state) x y z frame.
    LENGTH xs ≤ LENGTH ys ∧
    LENGTH rs = LENGTH ys + 1 ∧
    2 * LENGTH rs + 2 ≤ s.clock ∧
    FLOOKUP s.code «mwi_and_neg_neg_pan» = SOME ^mwi_and_neg_neg_pan_code ∧
    FLOOKUP s.code «mw_fix_pan» = SOME ^mw_fix_pan_code ∧
    FLOOKUP s.locals «xs_len» = SOME (Val (n2w (LENGTH xs))) ∧
    FLOOKUP s.locals «xs» = SOME (Val x) ∧
    FLOOKUP s.locals «ys_len» = SOME (Val (n2w (LENGTH ys))) ∧
    FLOOKUP s.locals «ys» = SOME (Val y) ∧
    FLOOKUP s.locals «zs» = SOME (Val z) ∧
    (ones x (MAP SOME xs) *
     ones y (MAP SOME ys) *
     ones z rs *
     frame) (fun2set (s.memory, s.memaddrs)) ∧
    byte_dimindex (:α) ∧ 8 < dimindex (:α)
    ⇒
    ∃m l clk rs'.
      evaluate (mwi_and_neg_neg_fix_pan_body,s) = (
        SOME (Return (Val
          (n2w (LENGTH (mw_fix (mwi_and_neg_neg F F T xs ys)))))),
        s with <| memory := m;
                  locals := l;
                  clock := clk |>) ∧
      LENGTH rs' = LENGTH rs - LENGTH (mw_fix (mwi_and_neg_neg F F T xs ys)) ∧
      (ones x (MAP SOME xs) *
       ones y (MAP SOME ys) *
       ones z (MAP SOME (mw_fix (mwi_and_neg_neg F F T xs ys))) *
       ones (el_addr z (LENGTH (mw_fix (mwi_and_neg_neg F F T xs ys)))) rs' *
       frame) (fun2set (m, s.memaddrs))
Proof
  rw [mwi_and_neg_neg_fix_pan_body_def]
  >> once_rewrite_tac [GSYM stack_evaluate]
  >> walk
  >> qmatch_goalsub_abbrev_tac ‘evaluate (_, s')’
  >> qspecl_then [‘xs’, ‘ys’, ‘rs’, ‘s'’, ‘F’, ‘F’, ‘T’] mp_tac
       mwi_and_neg_neg_pan_body_thm
  >> simp [Abbr ‘s'’, dec_clock_def, FUPDATE_LIST_THM, FLOOKUP_SIMP,
           i2w_0, i2w_one, b2w_ite]
  (* TODO SEP_F_TAC swallows 8 < dimindex for some reason... *)
  >> disch_then $ qspec_then ‘frame’ mp_tac >> simp []
  >> strip_tac >> simp []
  >> rpt (walk >> hsimp []) (* TODO fix *)
  >> qmatch_goalsub_abbrev_tac ‘evaluate (_, s')’
  >> qspecl_then [‘mwi_and_neg_neg F F T xs ys’, ‘s'’, ‘z’] mp_tac
                 mw_fix_pan_body_thm
  >> simp [Abbr ‘s'’, dec_clock_def, FUPDATE_LIST_THM, FLOOKUP_SIMP, i2w_one]
  >> simp [Req0 LENGTH_mwi_and_neg_neg]
  >> strip_tac >> SEP_F_TAC >> simp []
  >> simp [el_addr_sub, word_add_n2w]
  >> have ‘z + bytes_in_word * n2w (LENGTH ys + 1) = el_addr z (LENGTH ys + 1)’
  >- simp [el_addr_def]
  >> gvs []
  >> strip_tac >> simp []
  >> rpt (walk >> hsimp []) (* TODO fix *)
  >> hsimp [shape_of_Val, is_valid_value_simps, FLOOKUP_SIMP]
  >> rpt (walk >> hsimp []) (* TODO fix *)
  >> hsimp [size_of_sh_with_ctxt_def, shape_of_Val]
  >> walk
  >> simp [stack_def, empty_locals_def, state_component_equality, set_var_record]
  >> qexists ‘MAP SOME rest’
  >> have
       ‘LENGTH (mw_fix (mwi_and_neg_neg F F T xs ys) ++ rest) = LENGTH ys + 1’
  >- (
    qpat_assum ‘mwi_and_neg_neg _ _ _ _ _ = _’ $ rewrite_tac o single o GSYM
    >> match_mp_tac LENGTH_mwi_and_neg_neg >> simp []
  )
  >> gvs [AC STAR_ASSOC STAR_COMM]
QED

(** mwi_and_neg_neg_flip_fix_pan **********************************************)

Theorem mwi_and_neg_neg_flip_fix_pan_body_thm[local]:
  ∀(xs: α word list) ys rs (s: (α, 'ffi) state) x y z frame.
    LENGTH rs = MAX (LENGTH xs) (LENGTH ys) + 1 ∧
    2 * LENGTH rs + 3 ≤ s.clock ∧
    FLOOKUP s.code «mw_fix_pan» = SOME ^mw_fix_pan_code ∧
    FLOOKUP s.code «mwi_and_neg_neg_pan» = SOME ^mwi_and_neg_neg_pan_code ∧
    FLOOKUP s.code «mwi_and_neg_neg_fix_pan» = SOME ^mwi_and_neg_neg_fix_pan_code ∧
    FLOOKUP s.locals «xs_len» = SOME (Val (n2w (LENGTH xs))) ∧
    FLOOKUP s.locals «xs» = SOME (Val x) ∧
    FLOOKUP s.locals «ys_len» = SOME (Val (n2w (LENGTH ys))) ∧
    FLOOKUP s.locals «ys» = SOME (Val y) ∧
    FLOOKUP s.locals «zs» = SOME (Val z) ∧
    (ones x (MAP SOME xs) *
     ones y (MAP SOME ys) *
     ones z rs *
     frame) (fun2set (s.memory, s.memaddrs)) ∧
    byte_dimindex (:α) ∧ 8 < dimindex (:α)
    ⇒
    ∃m l clk rs'.
      evaluate (mwi_and_neg_neg_flip_fix_pan_body,s) = (
        SOME (Return (RStruct
          [Val 1w; Val (n2w (LENGTH (mw_fix (mwi_and_neg_neg_flip xs ys))))])),
        s with <| memory := m;
                  locals := l;
                  clock := clk |>) ∧
      LENGTH rs' = LENGTH rs - LENGTH (mw_fix (mwi_and_neg_neg_flip xs ys)) ∧
      (ones x (MAP SOME xs) *
       ones y (MAP SOME ys) *
       ones z (MAP SOME (mw_fix (mwi_and_neg_neg_flip xs ys))) *
       ones (el_addr z (LENGTH (mw_fix (mwi_and_neg_neg_flip xs ys)))) rs' *
       frame) (fun2set (m, s.memaddrs))
Proof
  rw [mwi_and_neg_neg_flip_fix_pan_body_def]
  >> ones_is_bounded ‘x’
  >> ones_is_bounded ‘y’
  >> fs []
  >> once_rewrite_tac [GSYM stack_evaluate] (* TODO fix *)
  >> walk
  >> IF_CASES_TAC
  >> walk
  >> qmatch_goalsub_abbrev_tac ‘evaluate (_, s')’
  >- (
    qspecl_then [‘xs’, ‘ys’, ‘rs’, ‘s'’, ‘x’, ‘y’, ‘z’, ‘frame’] mp_tac
      mwi_and_neg_neg_fix_pan_body_thm
    >> simp [Abbr ‘s'’, dec_clock_def]
    >> fs [MAX_ALT]
    >> impl_tac
    >- simp [FUPDATE_LIST_THM, FLOOKUP_SIMP]
    >> strip_tac >> simp []
    >> rpt (walk >> hsimp []) (* TODO fix *)
    >> hsimp [shape_of_RStruct_One_One, set_var_def, size_of_sh_with_ctxt_def]
    >> rpt (walk >> hsimp []) (* TODO fix *)
    >> hsimp [i2w_one]
    >> simp [empty_locals_def, state_component_equality, set_var_record,
             dec_clock_record, stack_def, mwi_and_neg_neg_flip_def]
    >> qpat_assum ‘LENGTH _ = _ - _’ $ irule_at Any
    >> fs [AC STAR_ASSOC STAR_COMM]
  )
  >> qspecl_then [‘ys’, ‘xs’, ‘rs’, ‘s'’, ‘y’, ‘x’, ‘z’] mp_tac
      mwi_and_neg_neg_fix_pan_body_thm
  >> simp [Abbr ‘s'’, dec_clock_def]
  >> gvs [MAX_ALT]
  >> simp [FUPDATE_LIST_THM, FLOOKUP_SIMP]
  >> strip_tac >> SEP_F_TAC
  >> strip_tac >> simp []
  >> rpt (walk >> hsimp []) (* TODO fix *)
  >> hsimp [shape_of_RStruct_One_One, set_var_def, size_of_sh_with_ctxt_def]
  >> rpt (walk >> hsimp []) (* TODO fix *)
  >> hsimp [i2w_one]
  >> simp [empty_locals_def, state_component_equality, set_var_record,
           dec_clock_record, stack_def, mwi_and_neg_neg_flip_def]
  >> qpat_assum ‘LENGTH _ = _ - _’ $ irule_at Any
  >> fs [AC STAR_ASSOC STAR_COMM]
QED

(** mwi_and_fused_pan *********************************************************)

Theorem mwi_and_fused_pan_body_thm[local]:
  ∀sx xs sy ys rs (s: (α, 'ffi) state) x y z sz zs frame.
    LENGTH rs = MAX (LENGTH xs) (LENGTH ys) + 1 ∧
    2 * LENGTH rs + 4 ≤ s.clock ∧
    mwi_and (sx, xs) (sy, ys) = (sz, zs) ∧
    (* shared by all cases *)
    FLOOKUP s.code «mw_fix_pan» = SOME ^mw_fix_pan_code ∧
    (* both negative *)
    FLOOKUP s.code «mwi_and_neg_neg_pan» = SOME ^mwi_and_neg_neg_pan_code ∧
    FLOOKUP s.code «mwi_and_neg_neg_fix_pan» = SOME ^mwi_and_neg_neg_fix_pan_code ∧
    FLOOKUP s.code «mwi_and_neg_neg_flip_fix_pan» =
      SOME ^mwi_and_neg_neg_flip_fix_pan_code ∧
    (* mixed sign *)
    FLOOKUP s.code «copy_words» = SOME ^copy_words_code ∧
    FLOOKUP s.code «mwi_and_neg_pos_pan» = SOME ^mwi_and_neg_pos_pan_code ∧
    FLOOKUP s.code «mwi_and_neg_pos_fix_pan» =
      SOME ^mwi_and_neg_pos_fix_pan_code ∧
    FLOOKUP s.code «mwi_and_pos_neg_pan» = SOME ^mwi_and_pos_neg_pan_code ∧
    FLOOKUP s.code «mwi_and_pos_neg_fix_pan» =
      SOME ^mwi_and_pos_neg_fix_pan_code ∧
    FLOOKUP s.code «mwi_and_mixed_fix_pan» = SOME ^mwi_and_mixed_fix_pan_code ∧
    (* both positive *)
    FLOOKUP s.code «mw_and_pan» = SOME ^mw_and_pan_code ∧
    FLOOKUP s.code «mw_and_fix_pan» = SOME ^mw_and_fix_pan_code ∧
    FLOOKUP s.code «mw_and_flip_fix_pan» = SOME ^mw_and_flip_fix_pan_code ∧
    FLOOKUP s.locals «sx» = SOME (Val (b2w sx)) ∧
    FLOOKUP s.locals «xs_len» = SOME (Val (n2w (LENGTH xs))) ∧
    FLOOKUP s.locals «xs» = SOME (Val x) ∧
    FLOOKUP s.locals «sy» = SOME (Val (b2w sy)) ∧
    FLOOKUP s.locals «ys_len» = SOME (Val (n2w (LENGTH ys))) ∧
    FLOOKUP s.locals «ys» = SOME (Val y) ∧
    FLOOKUP s.locals «zs» = SOME (Val z) ∧
    (ones x (MAP SOME xs) *
     ones y (MAP SOME ys) *
     ones z rs *
     frame) (fun2set (s.memory, s.memaddrs)) ∧
    byte_dimindex (:α) ∧ 8 < dimindex (:α)
    ⇒
    ∃m l clk rs'.
      evaluate (mwi_and_fused_pan_body,s) = (
         SOME (Return (RStruct [Val (b2w sz); Val (n2w (LENGTH zs))])),
         s with <| memory := m;
                   locals := l;
                   clock := clk |>) ∧
      LENGTH rs' = LENGTH rs - LENGTH zs ∧
      (ones x (MAP SOME xs) *
       ones y (MAP SOME ys) *
       ones z (MAP SOME zs) *
       ones (el_addr z (LENGTH zs)) rs' *
       frame) (fun2set (m, s.memaddrs))
Proof
  rw [mwi_and_fused_pan_body_def]
  >> once_rewrite_tac [GSYM stack_evaluate]
  >> ones_is_bounded ‘x’
  >> ones_is_bounded ‘y’
  >> ones_is_bounded ‘z’
  >> fs []
  >> walk
  >> Cases_on ‘sx’
  >> Cases_on ‘sy’
  >> walk
  >> qmatch_goalsub_abbrev_tac ‘evaluate (_, s')’
  (* negative, negative *)
  >- (
    qspecl_then [‘xs’, ‘ys’, ‘rs’, ‘s'’] mp_tac
         mwi_and_neg_neg_flip_fix_pan_body_thm
    >> gvs [Abbr ‘s'’, dec_clock_def]
    >> simp [FUPDATE_LIST_THM, FLOOKUP_SIMP]
    >> disch_then $ qspec_then ‘frame’ mp_tac (* TODO SEP_F_TAC *) >> simp []
    >> strip_tac >> simp []
    >> rpt (walk >> hsimp []) (* TODO fix *)
    >> fs [GSYM mwi_and_fused_thm, mwi_and_fused_def]
    >> simp [b2w_ite, stack_def, empty_locals_def, i2w_one]
    >> simp [state_component_equality]
    >> qexists ‘rs'’ >> gvs []
  )
  (* negative, positive *)
  >- (
    have ‘∃zs₁ zs₂. rs = zs₁ ++ zs₂ ∧ LENGTH zs₁ = LENGTH ys’
    >- (
      qexistsl [‘TAKE (LENGTH ys) rs’, ‘DROP (LENGTH ys) rs’]
      >> simp [] >> DEP_REWRITE_TAC [LENGTH_TAKE]
      >> simp [MAX_ALT]
    )
    >> fs [ones_append]
    >> qspecl_then [‘xs’, ‘ys’, ‘zs₁’, ‘s'’] mp_tac
         mwi_and_mixed_fix_pan_body_thm
    >> gvs [Abbr ‘s'’, dec_clock_def]
    >> simp [FUPDATE_LIST_THM, FLOOKUP_SIMP]
    >> strip_tac >> SEP_F_TAC
    >> impl_tac >- gvs [MAX_ALT]
    >> strip_tac >> simp []
    >> rpt (walk >> hsimp []) (* TODO fix *)
    >> gvs [GSYM mwi_and_fused_thm, mwi_and_fused_def]
    >> simp [b2w_ite, stack_def, empty_locals_def, i2w_0]
    >> simp [state_component_equality]
    >> qexists ‘rs' ++ zs₂’
    >> qspec_then ‘mwi_and_mixed xs ys’ assume_tac LENGTH_mw_fix
    >> have ‘LENGTH (mwi_and_mixed xs ys) = LENGTH ys’
    >- rw [mwi_and_mixed_def, LENGTH_mwi_and_neg_pos, LENGTH_mwi_and_pos_neg]
    >> simp [ones_append, el_addr_el_addr]
    >> gvs [AC STAR_ASSOC STAR_COMM]
  )
  (* positive, negative *)
  >- (
    have ‘∃zs₁ zs₂. rs = zs₁ ++ zs₂ ∧ LENGTH zs₁ = LENGTH xs’
    >- (
      qexistsl [‘TAKE (LENGTH xs) rs’, ‘DROP (LENGTH xs) rs’]
      >> simp [] >> DEP_REWRITE_TAC [LENGTH_TAKE]
      >> simp [MAX_ALT]
    )
    >> fs [ones_append]
    >> qspecl_then [‘ys’, ‘xs’, ‘zs₁’, ‘s'’] mp_tac
         mwi_and_mixed_fix_pan_body_thm
    >> gvs [Abbr ‘s'’, dec_clock_def]
    >> simp [FUPDATE_LIST_THM, FLOOKUP_SIMP]
    >> strip_tac >> SEP_F_TAC
    >> impl_tac >- gvs [MAX_ALT]
    >> strip_tac >> simp []
    >> rpt (walk >> hsimp []) (* TODO fix *)
    >> gvs [GSYM mwi_and_fused_thm, mwi_and_fused_def]
    >> simp [b2w_ite, stack_def, empty_locals_def, i2w_0]
    >> simp [state_component_equality]
    >> qexists ‘rs' ++ zs₂’
    >> qspec_then ‘mwi_and_mixed ys xs’ assume_tac LENGTH_mw_fix
    >> have ‘LENGTH (mwi_and_mixed ys xs) = LENGTH xs’
    >- rw [mwi_and_mixed_def, LENGTH_mwi_and_neg_pos, LENGTH_mwi_and_pos_neg]
    >> simp [ones_append, el_addr_el_addr]
    >> gvs [AC STAR_ASSOC STAR_COMM]
  )
  (* positive, positive *)
  >> qabbrev_tac ‘unfixed_len = MIN (LENGTH xs) (LENGTH ys)’
  >> have ‘∃zs₁ zs₂. rs = zs₁ ++ zs₂ ∧ LENGTH zs₁ = unfixed_len’
  >- (
    qexistsl [‘TAKE unfixed_len rs’, ‘DROP unfixed_len rs’]
    >> simp [Abbr ‘unfixed_len’]
    >> DEP_REWRITE_TAC [LENGTH_TAKE]
    >> simp [MIN_ALT, MAX_ALT]
  )
  >> gvs [ones_append]
  >> qspecl_then [‘xs’, ‘ys’, ‘zs₁’, ‘s'’] mp_tac mw_and_flip_fix_pan_body_thm
  >> gvs [Abbr ‘s'’, dec_clock_def]
  >> simp [FUPDATE_LIST_THM, FLOOKUP_SIMP]
  >> strip_tac >> SEP_F_TAC >> strip_tac >> simp []
  >> rpt (walk >> hsimp []) (* TODO fix *)
  >> gvs [GSYM mwi_and_fused_thm, mwi_and_fused_def]
  >> simp [b2w_ite, stack_def, empty_locals_def, i2w_0]
  >> simp [state_component_equality]
  >> qexists ‘rs' ++ zs₂’
  >> qspec_then ‘mw_and_flip xs ys’ assume_tac LENGTH_mw_fix
  >> have ‘LENGTH (mw_and_flip xs ys) = LENGTH zs₁’
  >- gvs [mw_and_flip_def, LENGTH_mw_and, MIN_ALT, AllCaseEqs()]
  >> simp [ones_append, el_addr_el_addr]
  >> gvs [AC STAR_ASSOC STAR_COMM]
QED
