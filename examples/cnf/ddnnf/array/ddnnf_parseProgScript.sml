(*
  Reads a circuit file one node at a time, and a proof file in chunks,
  from input streams
*)
Theory ddnnf_parseProg
Ancestors
  misc UnsafeProof fsFFIProps ccnf_arrayProg ccnf_parseProg cnf ddnnf
  ddnnf_check ddnnf_parsing mlint smallnum_bits basis_ffi
Libs
  preamble basis

val _ = hide_environments true;

val _ = translation_extends "ccnf_parseProg";

val _ = register_type``:'a node``;
val _ = register_type``:rdpos``;
val _ = register_type``:rdnext``;
val _ = register_type``:pstep``;
val _ = register_type``:step_result``;

val DDNNF_NODE_TYPE_def = fetch "-" "DDNNF_NODE_TYPE_def";
val DDNNF_PARSING_RDPOS_TYPE_def = fetch "-" "DDNNF_PARSING_RDPOS_TYPE_def";
val DDNNF_PARSING_RDNEXT_TYPE_def = fetch "-" "DDNNF_PARSING_RDNEXT_TYPE_def";
val DDNNF_CHECK_PSTEP_TYPE_def = fetch "-" "DDNNF_CHECK_PSTEP_TYPE_def";
val DDNNF_CHECK_STEP_RESULT_TYPE_def =
  fetch "-" "DDNNF_CHECK_STEP_RESULT_TYPE_def";

(* The bounds are those of the unchecked operations *)
Theorem smallnum_and_small[local]:
  c < 1073741824 ⇒ smallnum_and c d < 1073741824
Proof
  metis_tac[smallnum_and_lt,EVAL ``2n ** 30``]
QED

val res = cml_trans_pre "half_pre" half_def;
val res = cml_trans_pre "is_odd_pre" is_odd_def;

Theorem half_pre[local]:
  half_pre c ⇔ c < 1073741824
Proof
  simp[fetch "-" "half_pre_def",semanticPrimitivesTheory.index_in_bounds_def]
QED

val _ = update_precondition half_pre;

Theorem is_odd_pre[local]:
  is_odd_pre c ⇔ c < 1073741824
Proof
  simp[fetch "-" "is_odd_pre_def",int_and_smallnum_and,
    semanticPrimitivesTheory.index_in_bounds_def]>>
  metis_tac[smallnum_and_small]
QED

val _ = update_precondition is_odd_pre;

val res = cml_trans_pre "is_neg_pre" is_neg_def;
val res = cml_trans_pre "quarter_pre" quarter_def;

Theorem is_neg_pre[local]:
  is_neg_pre c ⇔ c < 1073741824
Proof
  simp[fetch "-" "is_neg_pre_def",int_and_smallnum_and,
    semanticPrimitivesTheory.index_in_bounds_def]>>
  metis_tac[smallnum_and_small]
QED

val _ = update_precondition is_neg_pre;

Theorem quarter_pre[local]:
  quarter_pre c ⇔ c < 1073741824
Proof
  simp[fetch "-" "quarter_pre_def",semanticPrimitivesTheory.index_in_bounds_def]
QED

val _ = update_precondition quarter_pre;

val res = cml_trans div2_def;

Theorem code_lit_code:
  code_lit c =
  if c < 1073741824 then if is_odd c then Neg (half c) else Pos (half c)
  else if EVEN c then Pos (c DIV 2) else Neg (c DIV 2)
Proof
  rw[code_lit_def,half_eq,is_odd_eq]>>
  gvs[EVEN_MOD2]
QED

val res = cml_trans code_lit_code;
val res = cml_trans is_var_def;
val res = cml_trans node_edges_def;
val res = cml_trans node_lits_def;

(*** Numbers and strings. pos counts the characters read from is. ***)

(* The stream on file descriptor fd is at the position and characters s, and
  fs is the file system before the first read *)
Definition READ_def:
  READ fs fd is posv s =
    SEP_EXISTS k iv.
      STDIO (forwardFD fs fd k) *
      INSTREAM_STR fd is (SND s) (forwardFD fs fd k) *
      REF posv iv * &NUM (FST s) iv
End

(* A reader that returns what r says, or fails *)
Overload READS = ``λfs fd is posv A r.
  POSTve
    (λv. SEP_EXISTS y s'.
      READ fs fd is posv s' * &(r = SOME (y,s') ∧ A y v))
    (λe. SEP_EXISTS s'. READ fs fd is posv s' * &Fail_exn e)``

Theorem READ_GC:
  READ fs fd is posv s ==>> READ fs fd is posv s * GC
Proof
  xsimpl
QED

Theorem input1_READ:
  app (p : 'ffi ffi_proj) TextIO_input1_v
    [is]
    (READ fs fd is posv s)
    (POSTv chv.
      READ fs fd is posv (FST s,TL (SND s)) *
      &OPTION_TYPE CHAR (oHD (SND s)) chv)
Proof
  simp[READ_def]>>
  xpull>>
  xapp_spec input1_spec_str>>
  qexistsl_tac [`posv ~~> iv`,`SND s`,`forwardFD fs fd k`,`fd`]>>
  xsimpl>>
  rw[]>>
  rename1`forwardFD (forwardFD fs fd k) fd k1`>>
  qexists_tac`k + k1`>>
  simp[fsFFIPropsTheory.forwardFD_o]>>
  xsimpl
QED

Quote add_cakeml:
  fun rd_byte is pos =
    case TextIO.input1 is of
      None => raise Fail "c Unexpected end of file\n"
    | Some c => (pos := !pos + 1; Char.ord c)
End

Theorem rd_byte_spec:
  app (p : 'ffi ffi_proj) ^(fetch_v "rd_byte" (get_ml_prog_state()))
    [is; posv]
    (READ fs fd is posv s)
    (READS fs fd is posv NUM (rd_byte s))
Proof
  xcf "rd_byte" (get_ml_prog_state ())>>
  namedCases_on`s` ["i cs"]>>
  xlet`POSTv chv. READ fs fd is posv (i,TL cs) *
    &OPTION_TYPE CHAR (oHD cs) chv`
  >- (
    xapp_spec input1_READ>>
    qexistsl_tac [`emp`,`(i,cs)`,`posv`,`fs`,`fd`]>>
    xsimpl)>>
  simp[READ_def]>>
  xpull>>
  Cases_on`cs`>>
  gvs[OPTION_TYPE_def]>>
  xmatch
  >- (
    xlet_autop>>
    xraise>>
    xsimpl>>
    simp[Fail_exn_def]>>
    qexistsl_tac [`(i,"")`,`k`]>>
    simp[]>>
    xsimpl)>>
  xlet_autop>>
  gvs[]>>
  xlet_autop>>
  xlet_autop>>
  xapp>>
  first_assum (irule_at Any)>>
  xsimpl>>
  rw[]>>
  qexistsl_tac [`ORD h`,`(i+1,t)`,`k`]>>
  simp[rd_byte_def]>>
  xsimpl
QED

(* The position *)
Theorem deref_READ[local]:
  app (p : 'ffi ffi_proj) deref_v
    [posv]
    (READ fs fd is posv s)
    (POSTv iv. READ fs fd is posv s * &NUM (FST s) iv)
Proof
  simp[READ_def]>>
  xpull>>
  xapp_spec mlbasicsProgTheory.deref_spec>>
  qexistsl_tac [`STDIO (forwardFD fs fd k) *
    INSTREAM_STR fd is (SND s) (forwardFD fs fd k)`,`iv`]>>
  xsimpl>>
  rw[]>>
  qexists_tac`k`>>
  xsimpl
QED

(* TMC *)
Quote add_cakeml:
  fun rd_bytes k is pos =
    if k = 0 then []
    else
      let val b = rd_byte is pos in b :: rd_bytes (k-1) is pos end
End

Theorem rd_bytes_spec:
  ∀k kv s.
  NUM k kv
  ⇒
  app (p : 'ffi ffi_proj) ^(fetch_v "rd_bytes" (get_ml_prog_state()))
    [kv; is; posv]
    (READ fs fd is posv s)
    (READS fs fd is posv (LIST_TYPE NUM)
      (rd_list rd_byte k s))
Proof
  Induct>>
  rw[]>>
  xcf "rd_bytes" (get_ml_prog_state ())>>
  xlet_autop>>
  xif>>
  asm_exists_tac>>
  gvs[]
  >- (
    xcon>>
    xsimpl>>
    simp[rd_list_def,LIST_TYPE_def]>>
    xsimpl)>>
  xlet`READS fs fd is posv NUM (rd_byte s)`
  >- (xapp>>simp[])
  >- xsimpl>>
  xlet_autop>>
  xlet`READS fs fd is posv (LIST_TYPE NUM) (rd_list rd_byte k s')`
  >- (xapp>>simp[])
  >- xsimpl>>
  xcon>>
  xsimpl>>
  simp[rd_list_def,LIST_TYPE_def]>>
  xsimpl
QED

Quote add_cakeml:
  fun rd_uint k is pos =
    if k = 0 then 0
    else
      let val b = rd_byte is pos
          val n = rd_uint (k-1) is pos in
        b + 256 * n
      end
End

Theorem rd_uint_spec:
  ∀k kv s.
  NUM k kv
  ⇒
  app (p : 'ffi ffi_proj) ^(fetch_v "rd_uint" (get_ml_prog_state()))
    [kv; is; posv]
    (READ fs fd is posv s)
    (READS fs fd is posv NUM
      (rd_uint k s))
Proof
  Induct>>
  rw[]>>
  xcf "rd_uint" (get_ml_prog_state ())>>
  xlet_autop>>
  xif>>
  asm_exists_tac>>
  gvs[]
  >- (
    xcon>>
    xsimpl>>
    simp[rd_uint_def]>>
    xsimpl)>>
  xlet`READS fs fd is posv NUM (rd_byte s)`
  >- (xapp>>simp[])
  >- xsimpl>>
  xlet_autop>>
  xlet`READS fs fd is posv NUM (rd_uint k s')`
  >- (xapp>>simp[])
  >- xsimpl>>
  xlet_autop>>
  xapp>>
  xsimpl>>
  fs[NUM_def]>>
  rpt (first_assum (irule_at Any))>>
  simp[rd_uint_def,integerTheory.INT_ADD]>>
  xsimpl
QED

Quote add_cakeml:
  fun rd_leb128 k is pos =
    if k = 0 then raise Fail "c Malformed number\n"
    else
      let val b = rd_byte is pos in
        if b < 128 then b
        else
          let val n = rd_leb128 (k-1) is pos in
            b - 128 + 128 * n
          end
      end
End

Theorem rd_leb128_spec:
  ∀k kv s.
  NUM k kv
  ⇒
  app (p : 'ffi ffi_proj) ^(fetch_v "rd_leb128" (get_ml_prog_state()))
    [kv; is; posv]
    (READ fs fd is posv s)
    (READS fs fd is posv NUM
      (rd_leb128 k s))
Proof
  Induct>>
  rw[]>>
  xcf "rd_leb128" (get_ml_prog_state ())>>
  xlet_autop>>
  xif>>
  asm_exists_tac>>
  gvs[]
  >- (
    xlet_autop>>
    xraise>>
    xsimpl>>
    simp[Fail_exn_def]>>
    irule_at Any READ_GC)>>
  xlet`READS fs fd is posv NUM (rd_byte s)`
  >- (xapp>>simp[])
  >- xsimpl>>
  xlet_autop>>
  xif
  >- (
    xvar>>
    xsimpl>>
    simp[rd_leb128_def]>>
    xsimpl)>>
  xlet_autop>>
  xlet`READS fs fd is posv NUM (rd_leb128 k s')`
  >- (xapp>>simp[])
  >- xsimpl>>
  xlet_autop>>
  xlet_autop>>
  xapp>>
  xsimpl>>
  fs[NUM_def]>>
  rpt (first_assum (irule_at Any))>>
  simp[rd_leb128_def,integerTheory.INT_ADD]>>
  xsimpl
QED

(* Most numbers are small, and the first test is cheaper than the second one,
  which compares with a big number *)
Quote add_cakeml:
  fun rd_varint is pos =
    let val n = rd_leb128 10 is pos in
      if n < 1073741824 then n
      else if n < 18446744073709551616 then n
      else raise Fail "c Malformed number\n"
    end
End

Theorem rd_varint_spec:
  app (p : 'ffi ffi_proj) ^(fetch_v "rd_varint" (get_ml_prog_state()))
    [is; posv]
    (READ fs fd is posv s)
    (READS fs fd is posv NUM
      (rd_varint s))
Proof
  xcf "rd_varint" (get_ml_prog_state ())>>
  xlet`READS fs fd is posv NUM (rd_leb128 10 s)`
  >- (xapp>>simp[])
  >- xsimpl>>
  xlet_autop>>
  xif
  >- (
    xvar>>
    xsimpl>>
    simp[rd_varint_def]>>
    xsimpl)>>
  xlet_autop>>
  xif
  >- (
    xvar>>
    xsimpl>>
    simp[rd_varint_def]>>
    xsimpl)>>
  xlet_autop>>
  xraise>>
  xsimpl>>
  simp[Fail_exn_def]>>
  irule_at Any READ_GC
QED

(* TMC *)
Quote add_cakeml:
  fun rd_varint_pairs k is pos =
    if k = 0 then []
    else
      let val x = rd_varint is pos
          val y = rd_varint is pos in
        (x,y) :: rd_varint_pairs (k-1) is pos
      end
End

Theorem rd_varint_pairs_spec:
  ∀k kv s.
  NUM k kv
  ⇒
  app (p : 'ffi ffi_proj) ^(fetch_v "rd_varint_pairs" (get_ml_prog_state()))
    [kv; is; posv]
    (READ fs fd is posv s)
    (READS fs fd is posv (LIST_TYPE (PAIR_TYPE NUM NUM))
      (rd_list (rd_pair rd_varint) k s))
Proof
  Induct>>
  rw[]>>
  xcf "rd_varint_pairs" (get_ml_prog_state ())>>
  xlet_autop>>
  xif>>
  asm_exists_tac>>
  gvs[]
  >- (
    xcon>>
    xsimpl>>
    simp[rd_list_def,LIST_TYPE_def]>>
    xsimpl)>>
  xlet`READS fs fd is posv NUM (rd_varint s)`
  >- (xapp>>simp[])
  >- xsimpl>>
  xlet`READS fs fd is posv NUM (rd_varint s')`
  >- (xapp>>simp[])
  >- xsimpl>>
  rpt xlet_autop>>
  xlet`READS fs fd is posv (LIST_TYPE (PAIR_TYPE NUM NUM))
    (rd_list (rd_pair rd_varint) k s'')`
  >- (xapp>>simp[])
  >- xsimpl>>
  xlet_autop>>
  xcon>>
  xsimpl>>
  simp[rd_list_def,rd_pair_def,LIST_TYPE_def,PAIR_TYPE_def]>>
  xsimpl
QED

Quote add_cakeml:
  fun skip_bytes k is pos =
    if k = 0 then ()
    else (rd_byte is pos; skip_bytes (k-1) is pos)
End

Theorem skip_bytes_spec:
  ∀k kv s.
  NUM k kv
  ⇒
  app (p : 'ffi ffi_proj) ^(fetch_v "skip_bytes" (get_ml_prog_state()))
    [kv; is; posv]
    (READ fs fd is posv s)
    (READS fs fd is posv (λx. UNIT_TYPE ())
      (rd_list rd_byte k s))
Proof
  Induct>>
  rw[]>>
  xcf "skip_bytes" (get_ml_prog_state ())>>
  xlet_autop>>
  xif>>
  asm_exists_tac>>
  gvs[]
  >- (
    xcon>>
    xsimpl>>
    simp[rd_list_def]>>
    xsimpl)>>
  xlet`READS fs fd is posv NUM (rd_byte s)`
  >- (xapp>>simp[])
  >- xsimpl>>
  xlet_autop>>
  rename1`rd_byte s = SOME (b,s1)`>>
  xapp>>
  qexistsl_tac [`emp`,`s1`]>>
  xsimpl>>
  rw[]>>
  simp[rd_list_def]>>
  xsimpl
QED

Quote add_cakeml:
  fun skip_strs k is pos =
    if k = 0 then ()
    else
      let val n = rd_varint is pos in
        (skip_bytes n is pos; skip_strs (k-1) is pos)
      end
End

Theorem skip_strs_spec:
  ∀k kv s.
  NUM k kv
  ⇒
  app (p : 'ffi ffi_proj) ^(fetch_v "skip_strs" (get_ml_prog_state()))
    [kv; is; posv]
    (READ fs fd is posv s)
    (READS fs fd is posv (λx. UNIT_TYPE ())
      (rd_list rd_str k s))
Proof
  Induct>>
  rw[]>>
  xcf "skip_strs" (get_ml_prog_state ())>>
  xlet_autop>>
  xif>>
  asm_exists_tac>>
  gvs[]
  >- (
    xcon>>
    xsimpl>>
    simp[rd_list_def]>>
    xsimpl)>>
  xlet`READS fs fd is posv NUM (rd_varint s)`
  >- (xapp>>simp[])
  >- xsimpl>>
  rename1`rd_varint s = SOME (n,s1)`>>
  xlet`READS fs fd is posv (λx. UNIT_TYPE ()) (rd_list rd_byte n s1)`
  >- (
    xapp>>
    qexistsl_tac [`emp`,`s1`,`n`,`fs`,`fd`]>>
    xsimpl>>
    simp[])
  >- xsimpl>>
  xlet_autop>>
  rename1`rd_list rd_byte n _ = SOME (bs,s2)`>>
  xapp>>
  qexistsl_tac [`emp`,`s2`]>>
  xsimpl>>
  rw[]>>
  simp[rd_list_def,rd_str_def,rd_counted_def]>>
  xsimpl
QED

Quote add_cakeml:
  fun skip_meta is pos =
    let val n = rd_varint is pos in skip_strs (2 * n) is pos end
End

Theorem skip_meta_spec:
  app (p : 'ffi ffi_proj) ^(fetch_v "skip_meta" (get_ml_prog_state()))
    [is; posv]
    (READ fs fd is posv s)
    (READS fs fd is posv (λx. UNIT_TYPE ())
      (rd_meta s))
Proof
  xcf "skip_meta" (get_ml_prog_state ())>>
  xlet`READS fs fd is posv NUM (rd_varint s)`
  >- (xapp>>simp[])
  >- xsimpl>>
  xlet_autop>>
  rename1`rd_varint s = SOME (n,s1)`>>
  xapp>>
  xsimpl>>
  first_assum (irule_at Any)>>
  qexistsl_tac [`s1`,`fs`,`fd`,`emp`]>>
  xsimpl>>
  rw[]
  >- (
    drule rd_list_pair>>
    rw[]>>
    simp[rd_meta_def,rd_counted_def]>>
    xsimpl)>>
  irule_at Any READ_GC
QED

(*** Nodes ***)

(* k literals, the first with a code of at least m *)
(* TMC *)
Quote add_cakeml:
  fun rd_lits_loop nv k m is pos =
    if k = 0 then []
    else
      let val d = rd_varint is pos
          val c = m + d in
        if is_var nv (div2 c) then
          code_lit c :: rd_lits_loop nv (k-1) (c+1) is pos
        else raise Fail "c Variable out of range in the circuit\n"
      end
End

Theorem rd_lits_loop_spec:
  ∀k kv m mv s.
  NUM k kv ∧ NUM nv nvv ∧ NUM m mv
  ⇒
  app (p : 'ffi ffi_proj) ^(fetch_v "rd_lits_loop" (get_ml_prog_state()))
    [nvv; kv; mv; is; posv]
    (READ fs fd is posv s)
    (READS fs fd is posv (LIST_TYPE (CNF_LIT_TYPE NUM))
      (rd_lits_from nv k m s))
Proof
  Induct>>
  rw[]>>
  xcf "rd_lits_loop" (get_ml_prog_state ())>>
  xlet_autop>>
  xif>>
  asm_exists_tac>>
  gvs[]
  >- (
    xcon>>
    xsimpl>>
    simp[rd_lits_from_def,rd_list_def,undiff_def,LIST_TYPE_def]>>
    xsimpl)>>
  xlet`READS fs fd is posv NUM (rd_varint s)`
  >- (xapp>>simp[])
  >- xsimpl>>
  rename1`rd_varint s = SOME (d,s1)`>>
  rpt xlet_autop>>
  reverse xif
  >- (
    xlet_autop>>
    xraise>>
    xsimpl>>
    simp[Fail_exn_def]>>
    irule_at Any READ_GC)>>
  rpt xlet_autop>>
  xlet`READS fs fd is posv (LIST_TYPE (CNF_LIT_TYPE NUM))
    (rd_lits_from nv k (m + d + 1) s1)`
  >- (xapp>>simp[])
  >- xsimpl>>
  rpt xlet_autop>>
  xcon>>
  xsimpl>>
  gvs[rd_lits_from_def,EXISTS_PROD]>>
  simp[rd_list_def,undiff_def,LIST_TYPE_def]>>
  xsimpl
QED

Quote add_cakeml:
  fun rd_lits nv is pos =
    let val k = rd_varint is pos in rd_lits_loop nv k 0 is pos end
End

Theorem rd_lits_spec:
  NUM nv nvv
  ⇒
  app (p : 'ffi ffi_proj) ^(fetch_v "rd_lits" (get_ml_prog_state()))
    [nvv; is; posv]
    (READ fs fd is posv s)
    (READS fs fd is posv (LIST_TYPE (CNF_LIT_TYPE NUM))
      (rd_lits nv s))
Proof
  rw[]>>
  xcf "rd_lits" (get_ml_prog_state ())>>
  xlet`READS fs fd is posv NUM (rd_varint s)`
  >- (xapp>>simp[])
  >- xsimpl>>
  rename1`rd_varint s = SOME (k,s1)`>>
  xapp>>
  qexistsl_tac [`emp`,`s1`,`nv`,`0`,`k`,`fs`,`fd`]>>
  simp[]>>
  xsimpl>>
  rw[]>>
  gvs[rd_lits_from_def,EXISTS_PROD]>>
  simp[rd_lits_def,rd_incrs_def,rd_counted_def]>>
  xsimpl
QED

(* TMC *)
Quote add_cakeml:
  fun rd_vars_loop nv k m is pos =
    if k = 0 then []
    else
      let val d = rd_varint is pos
          val v = m + d in
        if is_var nv v then
          v :: rd_vars_loop nv (k-1) (v+1) is pos
        else raise Fail "c Variable out of range in the circuit\n"
      end
End

Theorem rd_vars_loop_spec:
  ∀k kv m mv s.
  NUM k kv ∧ NUM nv nvv ∧ NUM m mv
  ⇒
  app (p : 'ffi ffi_proj) ^(fetch_v "rd_vars_loop" (get_ml_prog_state()))
    [nvv; kv; mv; is; posv]
    (READ fs fd is posv s)
    (READS fs fd is posv (LIST_TYPE NUM)
      (rd_vars_from nv k m s))
Proof
  Induct>>
  rw[]>>
  xcf "rd_vars_loop" (get_ml_prog_state ())>>
  xlet_autop>>
  xif>>
  asm_exists_tac>>
  gvs[]
  >- (
    xcon>>
    xsimpl>>
    simp[rd_vars_from_def,rd_list_def,undiff_def,LIST_TYPE_def]>>
    xsimpl)>>
  xlet`READS fs fd is posv NUM (rd_varint s)`
  >- (xapp>>simp[])
  >- xsimpl>>
  rename1`rd_varint s = SOME (d,s1)`>>
  rpt xlet_autop>>
  reverse xif
  >- (
    xlet_autop>>
    xraise>>
    xsimpl>>
    simp[Fail_exn_def]>>
    irule_at Any READ_GC)>>
  rpt xlet_autop>>
  xlet`READS fs fd is posv (LIST_TYPE NUM) (rd_vars_from nv k (m + d + 1) s1)`
  >- (xapp>>simp[])
  >- xsimpl>>
  rpt xlet_autop>>
  xcon>>
  xsimpl>>
  gvs[rd_vars_from_def,EXISTS_PROD]>>
  simp[rd_list_def,undiff_def,LIST_TYPE_def]>>
  xsimpl
QED

Quote add_cakeml:
  fun rd_vars nv is pos =
    let val k = rd_varint is pos in rd_vars_loop nv k 0 is pos end
End

Theorem rd_vars_spec:
  NUM nv nvv
  ⇒
  app (p : 'ffi ffi_proj) ^(fetch_v "rd_vars" (get_ml_prog_state()))
    [nvv; is; posv]
    (READ fs fd is posv s)
    (READS fs fd is posv (LIST_TYPE NUM)
      (rd_vars nv s))
Proof
  rw[]>>
  xcf "rd_vars" (get_ml_prog_state ())>>
  xlet`READS fs fd is posv NUM (rd_varint s)`
  >- (xapp>>simp[])
  >- xsimpl>>
  rename1`rd_varint s = SOME (k,s1)`>>
  xapp>>
  qexistsl_tac [`emp`,`s1`,`nv`,`0`,`k`,`fs`,`fd`]>>
  simp[]>>
  xsimpl>>
  rw[]>>
  gvs[rd_vars_from_def,EXISTS_PROD]>>
  simp[rd_vars_def,rd_incrs_def,rd_counted_def]>>
  xsimpl
QED

Quote add_cakeml:
  fun rd_ref self is pos =
    let val r = rd_varint is pos in
      if r < 2 then r
      else if r < self then self + 1 - r
      else raise Fail "c Child out of range in the circuit\n"
    end
End

Theorem rd_ref_spec:
  NUM self selfv
  ⇒
  app (p : 'ffi ffi_proj) ^(fetch_v "rd_ref" (get_ml_prog_state()))
    [selfv; is; posv]
    (READ fs fd is posv s)
    (READS fs fd is posv NUM
      (rd_ref self s))
Proof
  rw[]>>
  xcf "rd_ref" (get_ml_prog_state ())>>
  xlet`READS fs fd is posv NUM (rd_varint s)`
  >- (xapp>>simp[])
  >- xsimpl>>
  rename1`rd_varint s = SOME (r,s1)`>>
  xlet_autop>>
  xif
  >- (
    xvar>>
    xsimpl>>
    simp[rd_ref_def]>>
    xsimpl)>>
  xlet_autop>>
  reverse xif
  >- (
    xlet_autop>>
    xraise>>
    xsimpl>>
    simp[Fail_exn_def]>>
    irule_at Any READ_GC)>>
  xlet_autop>>
  xapp>>
  xsimpl>>
  fs[NUM_def]>>
  rpt (first_assum (irule_at Any))>>
  simp[rd_ref_def,integerTheory.INT_SUB]>>
  xsimpl
QED

(* TMC *)
Quote add_cakeml:
  fun rd_refs self k is pos =
    if k = 0 then []
    else
      let val c = rd_ref self is pos in c :: rd_refs self (k-1) is pos end
End

Theorem rd_refs_spec:
  ∀k kv s.
  NUM k kv ∧ NUM self selfv
  ⇒
  app (p : 'ffi ffi_proj) ^(fetch_v "rd_refs" (get_ml_prog_state()))
    [selfv; kv; is; posv]
    (READ fs fd is posv s)
    (READS fs fd is posv (LIST_TYPE NUM)
      (rd_list (rd_ref self) k s))
Proof
  Induct>>
  rw[]>>
  xcf "rd_refs" (get_ml_prog_state ())>>
  xlet_autop>>
  xif>>
  asm_exists_tac>>
  gvs[]
  >- (
    xcon>>
    xsimpl>>
    simp[rd_list_def,LIST_TYPE_def]>>
    xsimpl)>>
  xlet`READS fs fd is posv NUM (rd_ref self s)`
  >- (xapp>>simp[])
  >- xsimpl>>
  rename1`rd_ref self s = SOME (c,s1)`>>
  xlet_autop>>
  xlet`READS fs fd is posv (LIST_TYPE NUM) (rd_list (rd_ref self) k s1)`
  >- (xapp>>simp[])
  >- xsimpl>>
  xcon>>
  xsimpl>>
  simp[rd_list_def,LIST_TYPE_def]>>
  xsimpl
QED

(* TMC *)
Quote add_cakeml:
  fun rd_arcs nv self k is pos =
    if k = 0 then []
    else
      let val ls = rd_lits nv is pos
          val c = rd_ref self is pos in
        (ls,c) :: rd_arcs nv self (k-1) is pos
      end
End

Theorem rd_arcs_spec:
  ∀k kv s.
  NUM k kv ∧ NUM nv nvv ∧ NUM self selfv
  ⇒
  app (p : 'ffi ffi_proj) ^(fetch_v "rd_arcs" (get_ml_prog_state()))
    [nvv; selfv; kv; is; posv]
    (READ fs fd is posv s)
    (READS fs fd is posv (LIST_TYPE (PAIR_TYPE (LIST_TYPE (CNF_LIT_TYPE NUM)) NUM))
      (rd_list (rd_arc nv self) k s))
Proof
  Induct>>
  rw[]>>
  xcf "rd_arcs" (get_ml_prog_state ())>>
  xlet_autop>>
  xif>>
  asm_exists_tac>>
  gvs[]
  >- (
    xcon>>
    xsimpl>>
    simp[rd_list_def,LIST_TYPE_def]>>
    xsimpl)>>
  xlet`READS fs fd is posv (LIST_TYPE (CNF_LIT_TYPE NUM)) (rd_lits nv s)`
  >- (xapp>>simp[])
  >- xsimpl>>
  rename1`rd_lits nv s = SOME (ls,s1)`>>
  xlet`READS fs fd is posv NUM (rd_ref self s1)`
  >- (xapp>>simp[])
  >- xsimpl>>
  rename1`rd_ref self s1 = SOME (c,s2)`>>
  xlet_autop>>
  xlet`READS fs fd is posv
    (LIST_TYPE (PAIR_TYPE (LIST_TYPE (CNF_LIT_TYPE NUM)) NUM))
    (rd_list (rd_arc nv self) k s2)`
  >- (xapp>>simp[])
  >- xsimpl>>
  xlet_autop>>
  xcon>>
  xsimpl>>
  simp[rd_list_def,rd_arc_def,LIST_TYPE_def,PAIR_TYPE_def]>>
  xsimpl
QED

(* The kinds of And: bit 2 for units, bit 3 for free variables *)
Definition and_tag_def:
  and_tag tag ⇔ tag = 0 ∨ tag = 4 ∨ tag = 8 ∨ tag = 12n
End

Definition units_tag_def:
  units_tag tag ⇔ tag = 4 ∨ tag = 12n
End

Definition frees_tag_def:
  frees_tag tag ⇔ tag = 8 ∨ tag = 12n
End

val res = cml_trans and_tag_def;
val res = cml_trans units_tag_def;
val res = cml_trans frees_tag_def;

Quote add_cakeml:
  fun rd_node nv self is pos =
    let val tag = rd_byte is pos in
      if tag = 1 then
        let val k = rd_varint is pos in Or (rd_arcs nv self k is pos) end
      else if and_tag tag then
        let val k = rd_varint is pos
            val cs = rd_refs self k is pos
            val us = if units_tag tag then rd_lits nv is pos else []
            val fs = if frees_tag tag then rd_vars nv is pos else []
        in And cs us fs end
      else raise Fail "c Unknown kind of node in the circuit\n"
    end
End

Theorem rd_node_and[local]:
  rd_byte s = SOME (tag,s1) ∧ and_tag tag ∧
  rd_counted (rd_ref self) s1 = SOME (cs,s2) ∧
  (if units_tag tag then rd_lits nv s2 else SOME ([],s2)) = SOME (us,s3) ∧
  (if frees_tag tag then rd_vars nv s3 else SOME ([],s3)) = SOME (fs,s4) ⇒
  rd_node nv self s = SOME (And cs us fs,s4)
Proof
  rw[and_tag_def]>>
  gvs[units_tag_def,frees_tag_def]>>
  simp[rd_node_def]
QED

Theorem rd_node_spec:
  NUM nv nvv ∧ NUM self selfv
  ⇒
  app (p : 'ffi ffi_proj) ^(fetch_v "rd_node" (get_ml_prog_state()))
    [nvv; selfv; is; posv]
    (READ fs fd is posv s)
    (READS fs fd is posv (DDNNF_NODE_TYPE NUM)
      (rd_node nv self s))
Proof
  rw[]>>
  xcf "rd_node" (get_ml_prog_state ())>>
  xlet`READS fs fd is posv NUM (rd_byte s)`
  >- (xapp>>simp[])
  >- xsimpl>>
  rename1`rd_byte s = SOME (tag,s1)`>>
  xlet_autop>>
  xif
  >- (
    xlet`READS fs fd is posv NUM (rd_varint s1)`
    >- (xapp>>simp[])
    >- xsimpl>>
    rename1`rd_varint s1 = SOME (k,s2)`>>
    xlet`READS fs fd is posv
      (LIST_TYPE (PAIR_TYPE (LIST_TYPE (CNF_LIT_TYPE NUM)) NUM))
      (rd_list (rd_arc nv self) k s2)`
    >- (xapp>>simp[])
    >- xsimpl>>
    rename1`rd_list (rd_arc nv self) k s2 = SOME (arcs,s3)`>>
    xcon>>
    xsimpl>>
    simp[rd_node_def,rd_counted_def,DDNNF_NODE_TYPE_def]>>
    xsimpl)>>
  xlet_autop>>
  reverse xif
  >- (
    xlet_autop>>
    xraise>>
    xsimpl>>
    simp[Fail_exn_def]>>
    irule_at Any READ_GC)>>
  xlet`READS fs fd is posv NUM (rd_varint s1)`
  >- (xapp>>simp[])
  >- xsimpl>>
  rename1`rd_varint s1 = SOME (k,s2)`>>
  xlet`READS fs fd is posv (LIST_TYPE NUM) (rd_list (rd_ref self) k s2)`
  >- (xapp>>simp[])
  >- xsimpl>>
  rename1`rd_list (rd_ref self) k s2 = SOME (cs,s3)`>>
  xlet_autop>>
  xlet`READS fs fd is posv (LIST_TYPE (CNF_LIT_TYPE NUM))
    (if units_tag tag then rd_lits nv s3 else SOME ([],s3))`
  >- (
    xif
    >- (xapp>>simp[])>>
    xcon>>
    xsimpl>>
    simp[LIST_TYPE_def])
  >- xsimpl>>
  rename1`(if units_tag _ then _ else _) = SOME (us,s4)`>>
  xlet_autop>>
  xlet`READS fs fd is posv (LIST_TYPE NUM)
    (if frees_tag tag then rd_vars nv s4 else SOME ([],s4))`
  >- (
    xif
    >- (xapp>>simp[])>>
    xcon>>
    xsimpl>>
    simp[LIST_TYPE_def])
  >- xsimpl>>
  rename1`(if frees_tag _ then _ else _) = SOME (fs1,s5)`>>
  xcon>>
  xsimpl>>
  `rd_node nv self s = SOME (And cs us fs1,s5)` by (
    irule rd_node_and>>
    rpt (first_assum (irule_at Any))>>
    simp[rd_counted_def])>>
  simp[DDNNF_NODE_TYPE_def]>>
  xsimpl
QED

(*** Frames ***)

Definition head_ok_def:
  head_ok reserved raw_len len ⇔ reserved = 0n ∧ raw_len = len:num
End

val res = cml_trans head_ok_def;

Quote add_cakeml:
  fun rd_head is pos =
    let val kind = rd_uint 1 is pos
        val codec = rd_uint 1 is pos
        val reserved = rd_uint 2 is pos
        val nnodes = rd_uint 4 is pos
        val len = rd_uint 4 is pos
        val raw_len = rd_uint 4 is pos
        val crc = rd_uint 4 is pos in
      if codec = 0 then
        if head_ok reserved raw_len len then (kind,(nnodes,len))
        else raise Fail "c Malformed frame in the circuit\n"
      else raise Fail "c Compressed circuits are not supported\n"
    end
End

Theorem rd_head_spec:
  app (p : 'ffi ffi_proj) ^(fetch_v "rd_head" (get_ml_prog_state()))
    [is; posv]
    (READ fs fd is posv s)
    (READS fs fd is posv (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))
      (rd_head s))
Proof
  xcf "rd_head" (get_ml_prog_state ())>>
  xlet`READS fs fd is posv NUM (rd_uint 1 s)`
  >- (xapp>>simp[])
  >- xsimpl>>
  rename1`rd_uint 1 s = SOME (kind,s1)`>>
  xlet`READS fs fd is posv NUM (rd_uint 1 s1)`
  >- (xapp>>simp[])
  >- xsimpl>>
  rename1`rd_uint 1 s1 = SOME (codec,s2)`>>
  xlet`READS fs fd is posv NUM (rd_uint 2 s2)`
  >- (xapp>>simp[])
  >- xsimpl>>
  rename1`rd_uint 2 s2 = SOME (reserved,s3)`>>
  xlet`READS fs fd is posv NUM (rd_uint 4 s3)`
  >- (xapp>>simp[])
  >- xsimpl>>
  rename1`rd_uint 4 s3 = SOME (nnodes,s4)`>>
  xlet`READS fs fd is posv NUM (rd_uint 4 s4)`
  >- (xapp>>simp[])
  >- xsimpl>>
  rename1`rd_uint 4 s4 = SOME (len,s5)`>>
  xlet`READS fs fd is posv NUM (rd_uint 4 s5)`
  >- (xapp>>simp[])
  >- xsimpl>>
  rename1`rd_uint 4 s5 = SOME (raw_len,s6)`>>
  xlet`READS fs fd is posv NUM (rd_uint 4 s6)`
  >- (xapp>>simp[])
  >- xsimpl>>
  rename1`rd_uint 4 s6 = SOME (crc,s7)`>>
  xlet_autop>>
  reverse xif
  >- (
    xlet_autop>>
    xraise>>
    xsimpl>>
    simp[Fail_exn_def]>>
    irule_at Any READ_GC)>>
  xlet_autop>>
  reverse xif
  >- (
    xlet_autop>>
    xraise>>
    xsimpl>>
    simp[Fail_exn_def]>>
    irule_at Any READ_GC)>>
  xlet_autop>>
  xcon>>
  xsimpl>>
  fs[rd_head_def,PAIR_TYPE_def,head_ok_def]>>
  xsimpl
QED

Quote add_cakeml:
  fun rd_tail start len is pos =
    if !pos = start + len then
      let val len2 = rd_uint 4 is pos in
        if len2 = len then ()
        else raise Fail "c Malformed frame in the circuit\n"
      end
    else raise Fail "c Malformed frame in the circuit\n"
End

Theorem rd_tail_spec:
  NUM start startv ∧ NUM len lenv
  ⇒
  app (p : 'ffi ffi_proj) ^(fetch_v "rd_tail" (get_ml_prog_state()))
    [startv; lenv; is; posv]
    (READ fs fd is posv s)
    (READS fs fd is posv UNIT_TYPE
      (rd_tail start len s))
Proof
  rw[]>>
  xcf "rd_tail" (get_ml_prog_state ())>>
  xlet_autop>>
  xlet`POSTv iv. READ fs fd is posv s * &NUM (FST s) iv`
  >- (xapp_spec deref_READ>>simp[])>>
  xlet_autop>>
  reverse xif
  >- (
    xlet_autop>>
    xraise>>
    xsimpl>>
    simp[Fail_exn_def]>>
    irule_at Any READ_GC)>>
  xlet`READS fs fd is posv NUM (rd_uint 4 s)`
  >- (xapp>>simp[])
  >- xsimpl>>
  rename1`rd_uint 4 s = SOME (len2,s1)`>>
  xlet_autop>>
  reverse xif
  >- (
    xlet_autop>>
    xraise>>
    xsimpl>>
    simp[Fail_exn_def]>>
    irule_at Any READ_GC)>>
  xcon>>
  xsimpl>>
  simp[rd_tail_def]>>
  xsimpl
QED

(* The footer agrees with what was read before it *)
Definition footer_ok_def:
  footer_ok (self:num) (edges:num) (lits:num) (idx:(num # num) list)
    (defs:num) nnodes nedges nlits root idx2 defs2 ⇔
  nnodes + 2 = self ∧ nedges = edges ∧ nlits = lits ∧ root < self ∧
  idx2 = REVERSE idx ∧ defs2 = defs
End

val res = cml_trans footer_ok_def;

(* The root *)
Quote add_cakeml:
  fun rd_footer self edges lits idx defs is pos =
    let val nnodes = rd_varint is pos
        val nedges = rd_varint is pos
        val nlits = rd_varint is pos
        val root = rd_varint is pos
        val k = rd_varint is pos
        val idx2 = rd_varint_pairs k is pos
        val defs2 = rd_varint is pos
        val u = skip_meta is pos in
      if footer_ok self edges lits idx defs nnodes nedges nlits root idx2 defs2
      then root
      else raise Fail "c The footer does not match the circuit\n"
    end
End

Theorem rd_footer_spec:
  NUM self selfv ∧ NUM edges edgesv ∧ NUM lits litsv ∧
  LIST_TYPE (PAIR_TYPE NUM NUM) idx idxv ∧ NUM defs defsv ∧
  self = LENGTH (ns:(num # num node) list) + 2 ∧
  edges = SUM (MAP (node_edges o SND) ns) ∧
  lits = SUM (MAP (node_lits o SND) ns)
  ⇒
  app (p : 'ffi ffi_proj) ^(fetch_v "rd_footer" (get_ml_prog_state()))
    [selfv; edgesv; litsv; idxv; defsv; is; posv]
    (READ fs fd is posv s)
    (READS fs fd is posv (λr. NUM (FST r))
      (rd_footer ns (REVERSE idx) defs s))
Proof
  rw[]>>
  xcf "rd_footer" (get_ml_prog_state ())>>
  xlet`READS fs fd is posv NUM (rd_varint s)`
  >- (xapp>>simp[])
  >- xsimpl>>
  rename1`rd_varint s = SOME (nnodes,s1)`>>
  xlet`READS fs fd is posv NUM (rd_varint s1)`
  >- (xapp>>simp[])
  >- xsimpl>>
  rename1`rd_varint s1 = SOME (nedges,s2)`>>
  xlet`READS fs fd is posv NUM (rd_varint s2)`
  >- (xapp>>simp[])
  >- xsimpl>>
  rename1`rd_varint s2 = SOME (nlits,s3)`>>
  xlet`READS fs fd is posv NUM (rd_varint s3)`
  >- (xapp>>simp[])
  >- xsimpl>>
  rename1`rd_varint s3 = SOME (root,s4)`>>
  xlet`READS fs fd is posv NUM (rd_varint s4)`
  >- (xapp>>simp[])
  >- xsimpl>>
  rename1`rd_varint s4 = SOME (k,s5)`>>
  xlet`READS fs fd is posv (LIST_TYPE (PAIR_TYPE NUM NUM))
    (rd_list (rd_pair rd_varint) k s5)`
  >- (xapp>>simp[])
  >- xsimpl>>
  rename1`rd_list (rd_pair rd_varint) k s5 = SOME (idx2,s6)`>>
  xlet`READS fs fd is posv NUM (rd_varint s6)`
  >- (xapp>>simp[])
  >- xsimpl>>
  rename1`rd_varint s6 = SOME (defs2,s7)`>>
  xlet`READS fs fd is posv (λx. UNIT_TYPE ()) (rd_meta s7)`
  >- (
    xapp>>
    qexistsl_tac [`emp`,`s7`,`fs`,`fd`]>>
    xsimpl)
  >- xsimpl>>
  rename1`rd_meta s7 = SOME (meta,s8)`>>
  xlet_autop>>
  reverse xif
  >- (
    xlet_autop>>
    xraise>>
    xsimpl>>
    simp[Fail_exn_def]>>
    irule_at Any READ_GC)>>
  xvar>>
  xsimpl>>
  fs[footer_ok_def]>>
  simp[rd_footer_def,rd_counted_def]>>
  xsimpl
QED

val res = cml_trans end_mark_def;

Definition trailer_ok_def:
  trailer_ok start p mark ⇔ p = start:num ∧ mark = end_mark
End

val res = cml_trans trailer_ok_def;

Quote add_cakeml:
  fun rd_trailer start is pos =
    let val p = rd_uint 8 is pos
        val mark = rd_bytes 8 is pos in
      if trailer_ok start p mark then
        (case TextIO.input1 is of
          None => ()
        | Some c => raise Fail "c Text after the end of the circuit\n")
      else raise Fail "c Malformed end of the circuit\n"
    end
End

Theorem rd_trailer_spec:
  NUM start startv
  ⇒
  app (p : 'ffi ffi_proj) ^(fetch_v "rd_trailer" (get_ml_prog_state()))
    [startv; is; posv]
    (READ fs fd is posv s)
    (POSTve
      (λv. SEP_EXISTS s'.
        READ fs fd is posv s' *
        &(rd_trailer start s = SOME () ∧ UNIT_TYPE () v))
      (λe. SEP_EXISTS s'. READ fs fd is posv s' * &Fail_exn e))
Proof
  rw[]>>
  xcf "rd_trailer" (get_ml_prog_state ())>>
  xlet`READS fs fd is posv NUM (rd_uint 8 s)`
  >- (xapp>>simp[])
  >- xsimpl>>
  rename1`rd_uint 8 s = SOME (p1,s1)`>>
  xlet`READS fs fd is posv (LIST_TYPE NUM) (rd_list rd_byte 8 s1)`
  >- (xapp>>simp[])
  >- xsimpl>>
  rename1`rd_list rd_byte 8 s1 = SOME (mark,s2)`>>
  xlet_autop>>
  reverse xif
  >- (
    xlet_autop>>
    xraise>>
    xsimpl>>
    simp[Fail_exn_def]>>
    irule_at Any READ_GC)>>
  xlet`POSTv chv. READ fs fd is posv (FST s2,TL (SND s2)) *
    &OPTION_TYPE CHAR (oHD (SND s2)) chv`
  >- (xapp_spec input1_READ>>simp[])>>
  Cases_on`SND s2`>>
  gvs[OPTION_TYPE_def]>>
  xmatch
  >- (
    xcon>>
    xsimpl>>
    fs[trailer_ok_def]>>
    simp[rd_trailer_def]>>
    irule_at Any READ_GC)>>
  xlet_autop>>
  xraise>>
  xsimpl>>
  simp[Fail_exn_def]>>
  irule_at Any READ_GC
QED

Definition is_footer_def:
  is_footer kind nnodes ⇔ kind = 2n ∧ nnodes = 0n
End

val res = cml_trans is_footer_def;

(* The footer's frame at position p, whose head has been read, and the end of
  the file *)
Quote add_cakeml:
  fun rd_last self edges lits idx defs p kind n len is pos =
    if is_footer kind n then
      let val start = !pos
          val root = rd_footer self edges lits idx defs is pos in
        (rd_tail start len is pos;
         rd_trailer p is pos;
         Done root self)
      end
    else raise Fail "c The circuit has a frame of an unsupported kind\n"
End

Theorem rd_last_spec:
  NUM self selfv ∧ NUM edges edgesv ∧ NUM lits litsv ∧
  LIST_TYPE (PAIR_TYPE NUM NUM) idx idxv ∧ NUM defs defsv ∧ NUM q qv ∧
  NUM kind kindv ∧ NUM n nv ∧ NUM len lenv ∧
  self = LENGTH (ns:(num # num node) list) + 2 ∧
  edges = SUM (MAP (node_edges o SND) ns) ∧
  lits = SUM (MAP (node_lits o SND) ns)
  ⇒
  app (p : 'ffi ffi_proj) ^(fetch_v "rd_last" (get_ml_prog_state()))
    [selfv; edgesv; litsv; idxv; defsv; qv; kindv; nv; lenv; is; posv]
    (READ fs fd is posv s)
    (POSTve
      (λv. SEP_EXISTS root meta s'.
        READ fs fd is posv s' *
        &(rd_last ns (REVERSE idx) defs q (kind,n,len) s = SOME (root,meta) ∧
          DDNNF_PARSING_RDNEXT_TYPE (Done root self) v))
      (λe. SEP_EXISTS s'. READ fs fd is posv s' * &Fail_exn e))
Proof
  rw[]>>
  xcf "rd_last" (get_ml_prog_state ())>>
  xlet_autop>>
  reverse xif
  >- (
    xlet_autop>>
    xraise>>
    xsimpl>>
    simp[Fail_exn_def]>>
    irule_at Any READ_GC)>>
  gvs[is_footer_def]>>
  xlet`POSTv startv. READ fs fd is posv s * &NUM (FST s) startv`
  >- (xapp_spec deref_READ>>simp[])>>
  xlet`READS fs fd is posv (λr. NUM (FST r)) (rd_footer ns (REVERSE idx) defs s)`
  >- (
    xapp>>
    qexistsl_tac [`emp`,`s`,`ns`,`idx`,`fs`,`fd`,`defs`]>>
    simp[]>>
    xsimpl)
  >- xsimpl>>
  rename1`rd_footer _ _ _ s = SOME (rm,s1)`>>
  namedCases_on`rm` ["root meta"]>>
  xlet`READS fs fd is posv UNIT_TYPE (rd_tail (FST s) len s1)`
  >- (
    xapp>>
    qexistsl_tac [`emp`,`FST s`,`s1`,`len`,`fs`,`fd`]>>
    simp[]>>
    xsimpl)
  >- xsimpl>>
  rename1`rd_tail _ _ s1 = SOME (u,s2)`>>
  Cases_on`u`>>
  xlet`POSTve
    (λv. SEP_EXISTS s3.
      READ fs fd is posv s3 *
      &(rd_trailer q s2 = SOME () ∧ UNIT_TYPE () v))
    (λe. SEP_EXISTS s3. READ fs fd is posv s3 * &Fail_exn e)`
  >- (xapp>>simp[])
  >- xsimpl>>
  xcon>>
  xsimpl>>
  fs[rd_last_def,DDNNF_PARSING_RDNEXT_TYPE_def]>>
  irule_at Any READ_GC
QED

(* What starts with a frame: node self is the next one, and the nodes before
  it have edges edges, lits literals and the frames idx. A definitions frame
  is read and thrown away. *)
Quote add_cakeml:
  fun rd_frame self edges lits idx is pos =
    let val p = !pos in
      case rd_head is pos of (kind,(n,len)) =>
      let val start = !pos in
        if kind = 1 then
          let val idx = (len + 24, n) :: idx in
            if n = 0 then
              (rd_tail start len is pos;
               rd_frame self edges lits idx is pos)
            else More (Rdpos self (n-1) start len edges lits idx)
          end
        else if kind = 4 then
          if n = 0 then
            Dels (Rdpos self 0 start len edges lits ((len + 24, 0) :: idx))
          else raise Fail "c Malformed frame in the circuit\n"
        else if kind = 3 then
          (skip_bytes len is pos;
           rd_tail start len is pos;
           let val p = !pos in
             case rd_head is pos of (kind,(n,len2)) =>
             rd_last self edges lits idx (len + 24) p kind n len2 is pos
           end)
        else rd_last self edges lits idx 0 p kind n len is pos
      end
    end
End

Theorem rd_frame_spec:
  ∀n s idx idxv.
  LENGTH (SND s) = n ∧
  NUM self selfv ∧ NUM edges edgesv ∧ NUM lits litsv ∧
  LIST_TYPE (PAIR_TYPE NUM NUM) idx idxv ∧
  self = LENGTH ns + 2 ∧ edges = SUM (MAP (node_edges o SND) ns) ∧
  lits = SUM (MAP (node_lits o SND) ns) ∧
  frame_at nv cs ns idx s
  ⇒
  app (p : 'ffi ffi_proj) ^(fetch_v "rd_frame" (get_ml_prog_state()))
    [selfv; edgesv; litsv; idxv; is; posv]
    (READ fs fd is posv s)
    (POSTve
      (λv. SEP_EXISTS nxt s'.
        READ fs fd is posv s' *
        &(DDNNF_PARSING_RDNEXT_TYPE nxt v ∧ rd_at nv cs ns nxt s' ∧
          rd_left nxt s' ≤ LENGTH (SND s)))
      (λe. SEP_EXISTS s'. READ fs fd is posv s' * &Fail_exn e))
Proof
  completeInduct_on`n`>>
  rw[]>>
  xcf "rd_frame" (get_ml_prog_state ())>>
  xlet`POSTv pv. READ fs fd is posv s * &NUM (FST s) pv`
  >- (xapp_spec deref_READ>>simp[])>>
  xlet`READS fs fd is posv (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) (rd_head s)`
  >- (xapp>>simp[])
  >- xsimpl>>
  rename1`rd_head s = SOME (h,s1)`>>
  PairCases_on`h`>>
  rename1`rd_head s = SOME ((kind,n,len),s1)`>>
  `LENGTH (SND s1) < LENGTH (SND s)` by metis_tac[rd_head_LENGTH]>>
  fs[PAIR_TYPE_def]>>
  xmatch>>
  xlet`POSTv startv. READ fs fd is posv s1 * &NUM (FST s1) startv`
  >- (xapp_spec deref_READ>>simp[])>>
  xlet_autop>>
  xif
  >- (
    gvs[]>>
    xlet_autop>>
    xlet_autop>>
    xlet`POSTv idxv1. READ fs fd is posv s1 *
      &LIST_TYPE (PAIR_TYPE NUM NUM) ((len + 24,n)::idx) idxv1`
    >- (
      xcon>>
      xsimpl>>
      simp[LIST_TYPE_def,PAIR_TYPE_def])>>
    xlet_autop>>
    xif
    >- (
      gvs[]>>
      xlet`READS fs fd is posv UNIT_TYPE (rd_tail (FST s1) len s1)`
      >- (
        xapp>>
        qexistsl_tac [`emp`,`FST s1`,`s1`,`len`,`fs`,`fd`]>>
        simp[]>>
        xsimpl)
      >- xsimpl>>
      rename1`rd_tail _ _ _ = SOME (u,s2)`>>
      Cases_on`u`>>
      `LENGTH (SND s2) < LENGTH (SND s)` by (
        assume_tac (GEN_ALL shrinks_rd_tail)>>
        fs[shrinks_def]>>
        res_tac>>
        fs[])>>
      last_x_assum (qspec_then `LENGTH (SND s2)` mp_tac)>>
      impl_tac
      >- simp[]>>
      disch_then (qspecl_then [`s2`,`(len + 24,0)::idx`,`idxv1`] mp_tac)>>
      impl_tac
      >- (
        simp[]>>
        drule_all frame_at_skip>>
        simp[])>>
      strip_tac>>
      xapp>>
      xsimpl>>
      qx_genl_tac [`v`,`nxt`,`s3`]>>
      strip_tac>>
      qexistsl_tac [`nxt`,`s3`]>>
      simp[]>>
      xsimpl)>>
    xlet_autop>>
    drule_all frame_at_nodes>>
    strip_tac>>
    xlet_autop>>
    xcon>>
    xsimpl>>
    first_x_assum (irule_at (Pos (el 2)))>>
    simp[DDNNF_PARSING_RDNEXT_TYPE_def,DDNNF_PARSING_RDPOS_TYPE_def,
      rd_left_def]>>
    xsimpl)
  >- (
    xlet_autop>>
    xif
    >- (
      gvs[]>>
      xlet_autop>>
      reverse xif
      >- (
        xlet_autop>>
        xraise>>
        xsimpl>>
        simp[Fail_exn_def]>>
        irule_at Any READ_GC)>>
      gvs[]>>
      drule_all frame_at_dels>>
      strip_tac>>
      rpt xlet_autop>>
      xcon>>
      xsimpl>>
      first_x_assum (irule_at (Pos (el 2)))>>
      simp[DDNNF_PARSING_RDNEXT_TYPE_def,DDNNF_PARSING_RDPOS_TYPE_def,
        LIST_TYPE_def,PAIR_TYPE_def,rd_left_def]>>
      xsimpl)>>
    xlet_autop>>
    xif
    >- (
      gvs[]>>
      xlet`READS fs fd is posv (λx. UNIT_TYPE ()) (rd_list rd_byte len s1)`
      >- (
        xapp>>
        qexistsl_tac [`emp`,`s1`,`len`,`fs`,`fd`]>>
        simp[]>>
        xsimpl)
      >- xsimpl>>
      rename1`rd_list rd_byte len s1 = SOME (bs,s2)`>>
      xlet`READS fs fd is posv UNIT_TYPE (rd_tail (FST s1) len s2)`
      >- (
        xapp>>
        qexistsl_tac [`emp`,`FST s1`,`s2`,`len`,`fs`,`fd`]>>
        simp[]>>
        xsimpl)
      >- xsimpl>>
      rename1`rd_tail _ _ s2 = SOME (u,s3)`>>
      Cases_on`u`>>
      xlet`POSTv pv1. READ fs fd is posv s3 * &NUM (FST s3) pv1`
      >- (xapp_spec deref_READ>>simp[])>>
      xlet`READS fs fd is posv (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) (rd_head s3)`
      >- (xapp>>simp[])
      >- xsimpl>>
      rename1`rd_head s3 = SOME (h,s4)`>>
      PairCases_on`h`>>
      rename1`rd_head s3 = SOME ((kind2,n2,len2),s4)`>>
      fs[PAIR_TYPE_def]>>
      xmatch>>
      xlet_autop>>
      xapp>>
      qexistsl_tac [`emp`,`LENGTH ns + 2`,`s4`,`FST s3`,`ns`,`n2`,`len2`,`kind2`,
        `idx`,`fs`,`fd`,`len + 24`]>>
      simp[]>>
      xsimpl>>
      rw[]>>
      drule_all frame_at_defs>>
      strip_tac>>
      rpt (first_x_assum (irule_at Any))>>
      simp[rd_left_def]>>
      irule_at Any READ_GC)>>
    xapp>>
    qexistsl_tac [`emp`,`LENGTH ns + 2`,`s1`,`FST s`,`ns`,`n`,`len`,`kind`,`idx`,
      `fs`,`fd`,`0`]>>
    simp[]>>
    xsimpl>>
    rw[]>>
    drule_all frame_at_last>>
    strip_tac>>
    rpt (first_x_assum (irule_at Any))>>
    simp[rd_left_def]>>
    irule_at Any READ_GC)
QED

(* The node at a position, and what comes after it *)
Quote add_cakeml:
  fun rd_next nv rp is pos =
    case rp of Rdpos self left start len edges lits idx =>
    let val nd = rd_node nv self is pos
        val edges = edges + node_edges nd
        val lits = lits + node_lits nd
        val self = self + 1 in
      if left = 0 then
        (rd_tail start len is pos;
         (nd, rd_frame self edges lits idx is pos))
      else (nd, More (Rdpos self (left-1) start len edges lits idx))
    end
End

(* The nodes before the position rp are ns, and nd is the next one *)
Theorem rd_next_spec:
  NUM nv nvv ∧ DDNNF_PARSING_RDPOS_TYPE rp rpv ∧
  rd_at nv cs ns (More rp) s
  ⇒
  app (p : 'ffi ffi_proj) ^(fetch_v "rd_next" (get_ml_prog_state()))
    [nvv; rpv; is; posv]
    (READ fs fd is posv s)
    (POSTve
      (λv. SEP_EXISTS nd nxt s'.
        READ fs fd is posv s' *
        &(PAIR_TYPE (DDNNF_NODE_TYPE NUM) DDNNF_PARSING_RDNEXT_TYPE
            (nd,nxt) v ∧ node_ok nv (LENGTH ns + 2) nd ∧
          rd_at nv cs ((LENGTH ns + 2,nd)::ns) nxt s' ∧
          rd_left nxt s' ≤ LENGTH (SND s)))
      (λe. SEP_EXISTS s'. READ fs fd is posv s' * &Fail_exn e))
Proof
  rw[]>>
  xcf "rd_next" (get_ml_prog_state ())>>
  Cases_on`rp`>>
  rename1`Rdpos self left start len edges lits idx`>>
  fs[DDNNF_PARSING_RDPOS_TYPE_def]>>
  xmatch>>
  xlet`READS fs fd is posv (DDNNF_NODE_TYPE NUM) (rd_node nv self s)`
  >- (xapp>>simp[])
  >- xsimpl>>
  rename1`rd_node nv self s = SOME (nd,s1)`>>
  `LENGTH (SND s1) < LENGTH (SND s)` by metis_tac[rd_node_LENGTH]>>
  `self = LENGTH ns + 2 ∧ edges = SUM (MAP (node_edges o SND) ns) ∧
    lits = SUM (MAP (node_lits o SND) ns)` by fs[rd_at_def]>>
  `node_ok nv (LENGTH ns + 2) nd` by (
    irule rd_node_ok>>
    gvs[]>>
    metis_tac[])>>
  ntac 6 xlet_autop>>
  xif
  >- (
    gvs[]>>
    xlet`READS fs fd is posv UNIT_TYPE (rd_tail start len s1)`
    >- (
      xapp>>
      qexistsl_tac [`emp`,`start`,`s1`,`len`,`fs`,`fd`]>>
      simp[]>>
      xsimpl)
    >- xsimpl>>
    rename1`rd_tail _ _ _ = SOME (u,s2)`>>
    Cases_on`u`>>
    drule_all rd_at_last>>
    strip_tac>>
    `LENGTH (SND s2) ≤ LENGTH (SND s1)` by (
      assume_tac (GEN_ALL shrinks_rd_tail)>>
      fs[shrinks_def]>>
      res_tac)>>
    xlet`POSTve
      (λv. SEP_EXISTS nxt s3.
        READ fs fd is posv s3 *
        &(DDNNF_PARSING_RDNEXT_TYPE nxt v ∧
          rd_at nv cs ((LENGTH ns + 2,nd)::ns) nxt s3 ∧
          rd_left nxt s3 ≤ LENGTH (SND s2)))
      (λe. SEP_EXISTS s3. READ fs fd is posv s3 * &Fail_exn e)`
    >- (
      xapp>>
      simp[ADD1]>>
      metis_tac[])
    >- xsimpl>>
    xcon>>
    xsimpl>>
    simp[PAIR_TYPE_def]>>
    rpt (first_assum (irule_at Any))>>
    xsimpl)>>
  drule_all rd_at_next>>
  strip_tac>>
  rpt xlet_autop>>
  xcon>>
  xsimpl>>
  qexists_tac`nd`>>
  simp[]>>
  first_x_assum (irule_at (Pos (el 2)))>>
  gvs[PAIR_TYPE_def,DDNNF_PARSING_RDNEXT_TYPE_def,DDNNF_PARSING_RDPOS_TYPE_def,
    rd_left_def]>>
  xsimpl
QED

(* Skips the delete frame at rp *)
Quote add_cakeml:
  fun skip_dels rp is pos =
    case rp of Rdpos self left start len edges lits idx =>
      (skip_bytes len is pos;
       rd_tail start len is pos;
       rd_frame self edges lits idx is pos)
End

Theorem skip_dels_spec:
  DDNNF_PARSING_RDPOS_TYPE rp rpv ∧ rd_at nv cs ns (Dels rp) s
  ⇒
  app (p : 'ffi ffi_proj) ^(fetch_v "skip_dels" (get_ml_prog_state()))
    [rpv; is; posv]
    (READ fs fd is posv s)
    (POSTve
      (λv. SEP_EXISTS nxt s'.
        READ fs fd is posv s' *
        &(DDNNF_PARSING_RDNEXT_TYPE nxt v ∧ rd_at nv cs ns nxt s' ∧
          rd_left nxt s' ≤ LENGTH (SND s)))
      (λe. SEP_EXISTS s'. READ fs fd is posv s' * &Fail_exn e))
Proof
  rw[]>>
  xcf "skip_dels" (get_ml_prog_state ())>>
  Cases_on`rp`>>
  rename1`Rdpos self left start len edges lits idx`>>
  fs[DDNNF_PARSING_RDPOS_TYPE_def]>>
  xmatch>>
  xlet`READS fs fd is posv (λx. UNIT_TYPE ()) (rd_list rd_byte len s)`
  >- (
    xapp>>
    qexistsl_tac [`emp`,`s`,`len`,`fs`,`fd`]>>
    simp[]>>
    xsimpl)
  >- xsimpl>>
  rename1`rd_list rd_byte len s = SOME (bs,s1)`>>
  xlet`READS fs fd is posv UNIT_TYPE (rd_tail start len s1)`
  >- (
    xapp>>
    qexistsl_tac [`emp`,`start`,`s1`,`len`,`fs`,`fd`]>>
    simp[]>>
    xsimpl)
  >- xsimpl>>
  rename1`rd_tail _ _ _ = SOME (u,s2)`>>
  Cases_on`u`>>
  `frame_at nv cs ns idx s2 ∧ LENGTH (SND s2) ≤ LENGTH (SND s)` by
    metis_tac[rd_at_dels,by_bytes_rd_bytes]>>
  xapp>>
  fs[rd_at_def]>>
  qexistsl_tac [`emp`,`s2`,`nv`,`ns`,`fs`,`fd`,`cs`]>>
  conj_tac
  >- (
    simp[]>>
    metis_tac[])>>
  xsimpl>>
  qx_genl_tac [`rv`,`nxt`,`s3`]>>
  strip_tac>>
  qexistsl_tac [`nxt`,`s3`]>>
  simp[]>>
  xsimpl
QED

(* Reads the rest of the circuit file, down to its end. Returns the root. *)
Quote add_cakeml:
  fun rd_to_end nv nxt is pos =
    case nxt of
      More rp =>
      (case rd_next nv rp is pos of (nd,nxt) => rd_to_end nv nxt is pos)
    | Dels rp => rd_to_end nv (skip_dels rp is pos) is pos
    | Done root top => (root,nxt)
End

Theorem rd_to_end_spec:
  ∀k ns nxt nxtv s.
  k = rd_left nxt s ∧
  NUM nv nvv ∧ DDNNF_PARSING_RDNEXT_TYPE nxt nxtv ∧ rd_at nv cs ns nxt s
  ⇒
  app (p : 'ffi ffi_proj) ^(fetch_v "rd_to_end" (get_ml_prog_state()))
    [nvv; nxtv; is; posv]
    (READ fs fd is posv s)
    (POSTve
      (λv. SEP_EXISTS root tp ns' s'.
        READ fs fd is posv s' *
        &(PAIR_TYPE NUM DDNNF_PARSING_RDNEXT_TYPE (root,Done root tp) v ∧
          rd_at nv cs ns' (Done root tp) s'))
      (λe. SEP_EXISTS s'. READ fs fd is posv s' * &Fail_exn e))
Proof
  completeInduct_on`k`>>
  rw[]>>
  xcf "rd_to_end" (get_ml_prog_state ())>>
  reverse (Cases_on`nxt`)>>
  gvs[DDNNF_PARSING_RDNEXT_TYPE_def]
  >- (
    xmatch>>
    xcon>>
    xsimpl>>
    simp[PAIR_TYPE_def,DDNNF_PARSING_RDNEXT_TYPE_def]>>
    rpt (first_assum (irule_at Any))>>
    simp[READ_GC])
  >- (
    rename1`DDNNF_PARSING_RDPOS_TYPE rp rpv`>>
    xmatch>>
    xlet`POSTve
      (λv. SEP_EXISTS nxt s'.
        READ fs fd is posv s' *
        &(DDNNF_PARSING_RDNEXT_TYPE nxt v ∧ rd_at nv cs ns nxt s' ∧
          rd_left nxt s' ≤ LENGTH (SND s)))
      (λe. SEP_EXISTS s'. READ fs fd is posv s' * &Fail_exn e)`
    >- (
      xapp>>
      simp[]>>
      metis_tac[])
    >- xsimpl>>
    rename1`DDNNF_PARSING_RDNEXT_TYPE nxt nxtv`>>
    first_x_assum (qspec_then `rd_left nxt s'` mp_tac)>>
    impl_tac
    >- fs[rd_left_def]>>
    disch_then (qspecl_then [`ns`,`nxt`,`nxtv`,`s'`] mp_tac)>>
    impl_tac
    >- simp[]>>
    strip_tac>>
    xapp)>>
  rename1`DDNNF_PARSING_RDPOS_TYPE rp rpv`>>
  xmatch>>
  xlet`POSTve
    (λv. SEP_EXISTS nd nxt s'.
      READ fs fd is posv s' *
      &(PAIR_TYPE (DDNNF_NODE_TYPE NUM) DDNNF_PARSING_RDNEXT_TYPE
          (nd,nxt) v ∧ node_ok nv (LENGTH ns + 2) nd ∧
        rd_at nv cs ((LENGTH ns + 2,nd)::ns) nxt s' ∧
        rd_left nxt s' ≤ LENGTH (SND s)))
    (λe. SEP_EXISTS s'. READ fs fd is posv s' * &Fail_exn e)`
  >- (
    xapp>>
    simp[]>>
    metis_tac[])
  >- xsimpl>>
  qpat_x_assum`PAIR_TYPE _ _ _ _`
    (strip_assume_tac o SRULE [PAIR_TYPE_def])>>
  xmatch>>
  rename1`DDNNF_PARSING_RDNEXT_TYPE nxt nxtv`>>
  first_x_assum (qspec_then `rd_left nxt s'` mp_tac)>>
  impl_tac
  >- fs[rd_left_def]>>
  disch_then (qspecl_then [`(LENGTH ns + 2,nd)::ns`,`nxt`,`nxtv`,`s'`] mp_tac)>>
  impl_tac
  >- simp[]>>
  strip_tac>>
  xapp
QED

val res = cml_trans start_mark_def;

Definition start_ok_def:
  start_ok mark ⇔ mark = start_mark
End

val res = cml_trans start_ok_def;

(* The header of a circuit over the variables 1..nv, and what comes after
  it *)
Quote add_cakeml:
  fun rd_start nv is pos =
    let val mark = rd_bytes 8 is pos
        val version = rd_uint 4 is pos
        val len = rd_uint 4 is pos in
      if start_ok mark then
        if version = 2 then
          let val p = !pos
              val nv2 = rd_varint is pos
              val u = skip_meta is pos in
            if !pos = p + len then
              if nv2 = nv then rd_frame 2 0 0 [] is pos
              else raise Fail
                "c The circuit and the formula have different numbers of variables\n"
            else raise Fail "c Malformed header of the circuit\n"
          end
        else raise Fail "c The circuit is not in version 2 of the format\n"
      else raise Fail "c The circuit file is not a BDNNF file\n"
    end
End

Theorem rd_start_spec:
  NUM nv nvv
  ⇒
  app (p : 'ffi ffi_proj) ^(fetch_v "rd_start" (get_ml_prog_state()))
    [nvv; is; posv]
    (READ fs fd is posv (0,cs))
    (POSTve
      (λv. SEP_EXISTS nxt s'.
        READ fs fd is posv s' *
        &(DDNNF_PARSING_RDNEXT_TYPE nxt v ∧ rd_at nv cs [] nxt s'))
      (λe. SEP_EXISTS s'. READ fs fd is posv s' * &Fail_exn e))
Proof
  rw[]>>
  xcf "rd_start" (get_ml_prog_state ())>>
  xlet`READS fs fd is posv (LIST_TYPE NUM) (rd_list rd_byte 8 (0,cs))`
  >- (xapp>>simp[])
  >- xsimpl>>
  rename1`rd_list rd_byte 8 (0,cs) = SOME (mark,s1)`>>
  xlet`READS fs fd is posv NUM (rd_uint 4 s1)`
  >- (xapp>>simp[])
  >- xsimpl>>
  rename1`rd_uint 4 s1 = SOME (version,s2)`>>
  xlet`READS fs fd is posv NUM (rd_uint 4 s2)`
  >- (xapp>>simp[])
  >- xsimpl>>
  rename1`rd_uint 4 s2 = SOME (len,s3)`>>
  xlet_autop>>
  reverse xif
  >- (
    xlet_autop>>
    xraise>>
    xsimpl>>
    simp[Fail_exn_def]>>
    irule_at Any READ_GC)>>
  xlet_autop>>
  reverse xif
  >- (
    xlet_autop>>
    xraise>>
    xsimpl>>
    simp[Fail_exn_def]>>
    irule_at Any READ_GC)>>
  xlet`POSTv pv. READ fs fd is posv s3 * &NUM (FST s3) pv`
  >- (xapp_spec deref_READ>>simp[])>>
  xlet`READS fs fd is posv NUM (rd_varint s3)`
  >- (xapp>>simp[])
  >- xsimpl>>
  rename1`rd_varint s3 = SOME (nv2,s4)`>>
  xlet`READS fs fd is posv (λx. UNIT_TYPE ()) (rd_meta s4)`
  >- (
    xapp>>
    qexistsl_tac [`emp`,`s4`,`fs`,`fd`]>>
    xsimpl)
  >- xsimpl>>
  rename1`rd_meta s4 = SOME (hmeta,s5)`>>
  xlet_autop>>
  xlet`POSTv iv. READ fs fd is posv s5 * &NUM (FST s5) iv`
  >- (xapp_spec deref_READ>>simp[])>>
  xlet_autop>>
  reverse xif
  >- (
    xlet_autop>>
    xraise>>
    xsimpl>>
    simp[Fail_exn_def]>>
    irule_at Any READ_GC)>>
  xlet_autop>>
  reverse xif
  >- (
    xlet_autop>>
    xraise>>
    xsimpl>>
    simp[Fail_exn_def]>>
    irule_at Any READ_GC)>>
  xlet`POSTv nilv. READ fs fd is posv s5 *
    &LIST_TYPE (PAIR_TYPE NUM NUM) [] nilv`
  >- (
    xcon>>
    xsimpl>>
    simp[LIST_TYPE_def])>>
  `frame_at nv cs [] [] s5` by (
    irule frame_at_start>>
    qexists_tac`hmeta`>>
    gvs[start_ok_def]>>
    simp[rd_header_def])>>
  xapp>>
  qexistsl_tac [`emp`,`s5`,`nv`,`[]`,`fs`,`fd`,`cs`]>>
  conj_tac
  >- (
    simp[]>>
    metis_tac[])>>
  xsimpl>>
  qx_genl_tac [`rv`,`nxt`,`s6`]>>
  strip_tac>>
  qexistsl_tac [`nxt`,`s6`]>>
  simp[]>>
  xsimpl
QED

(*** TODO: move to fsFFIProps. Opening a file and reading from one, next to
  other open files ***)

Theorem file_content_openFileFS[simp]:
  file_content (openFileFS f fs md off) c = file_content fs c
Proof
  rw[file_content_def]
QED

Theorem file_content_forwardFD:
  file_content (forwardFD fs fd k) c = file_content fs c
Proof
  rw[file_content_def]
QED

Theorem nextFD_forwardFD[simp]:
  nextFD (forwardFD fs fd k) = nextFD fs
Proof
  simp[nextFD_def]
QED

Theorem ALOOKUP_openFileFS_other:
  fd ≠ nextFD fs ⇒
  ALOOKUP (openFileFS c fs md off).infds fd = ALOOKUP fs.infds fd
Proof
  rw[openFileFS_def,openFile_def]>>
  every_case_tac>>
  gvs[]
QED

Theorem openFileFS_forwardFD:
  fd ≠ nextFD fs ⇒
  openFileFS c (forwardFD fs fd k) md off = forwardFD (openFileFS c fs md off) fd k
Proof
  rw[openFileFS_def,openFile_def]>>
  Cases_on`nextFD fs ≤ fs.maxFD`>>
  simp[]>>
  namedCases_on`ALOOKUP fs.files c` ["","ino"]>>
  simp[]>>
  Cases_on`ALOOKUP fs.inode_tbl (File ino)`>>
  simp[forwardFD_def,AFUPDKEY_def,IO_fs_component_equality]
QED

Theorem get_fd_content_forwardFD_other:
  fd1 ≠ fd2 ⇒
  get_fd_content (forwardFD fs fd2 k) fd1 = get_fd_content fs fd1
Proof
  rw[get_fd_content_def,forwardFD_def,AFUPDKEY_ALOOKUP]>>
  Cases_on`ALOOKUP fs.infds fd1`>>
  simp[]
QED

Theorem forwardFD_comm:
  fd1 ≠ fd2 ⇒
  forwardFD (forwardFD fs fd1 k1) fd2 k2 = forwardFD (forwardFD fs fd2 k2) fd1 k1
Proof
  rw[forwardFD_def,IO_fs_component_equality]>>
  qspec_tac(`fs.infds`,`ls`)>>
  Induct>>
  simp[FORALL_PROD,AFUPDKEY_def]>>
  rw[AFUPDKEY_def]
QED

(*** Two files that are read side by side ***)

(* The stream on file descriptor fd, without the state of the file system *)
Definition HELD_def:
  HELD fs k fd is posv s =
    SEP_EXISTS iv.
      INSTREAM_STR fd is (SND s) (forwardFD fs fd k) *
      REF posv iv * &NUM (FST s) iv
End

(* The two streams, on different file descriptors fd1 and fd2 *)
Definition READ2_def:
  READ2 fs fd1 is1 pos1 s1 fd2 is2 pos2 s2 =
    SEP_EXISTS k1 k2.
      STDIO (forwardFD (forwardFD fs fd1 k1) fd2 k2) *
      HELD fs k1 fd1 is1 pos1 s1 * HELD fs k2 fd2 is2 pos2 s2
End

Theorem HELD_other[local]:
  fd1 ≠ fd2 ⇒
  HELD (forwardFD fs fd2 k) k1 fd1 is1 pos1 s1 = HELD fs k1 fd1 is1 pos1 s1
Proof
  rw[HELD_def,INSTREAM_STR_def,get_fd_content_forwardFD_other]
QED

Theorem READ_HELD:
  READ fs fd is posv s =
  SEP_EXISTS k. STDIO (forwardFD fs fd k) * HELD fs k fd is posv s
Proof
  rw[READ_def,HELD_def,FUN_EQ_THM,SEP_EXISTS_THM,SEP_CLAUSES,STAR_ASSOC]
QED

(* The first stream alone, and the second one *)
Theorem READ2_fst:
  fd1 ≠ fd2 ⇒
  READ2 fs fd1 is1 pos1 s1 fd2 is2 pos2 s2 =
  SEP_EXISTS k.
    READ (forwardFD fs fd2 k) fd1 is1 pos1 s1 * HELD fs k fd2 is2 pos2 s2
Proof
  rw[READ2_def,READ_HELD,HELD_other,SEP_CLAUSES]>>
  rw[FUN_EQ_THM,SEP_EXISTS_THM]>>
  metis_tac[forwardFD_comm]
QED

Theorem READ2_snd:
  fd1 ≠ fd2 ⇒
  READ2 fs fd1 is1 pos1 s1 fd2 is2 pos2 s2 =
  SEP_EXISTS k.
    READ (forwardFD fs fd1 k) fd2 is2 pos2 s2 * HELD fs k fd1 is1 pos1 s1
Proof
  rw[READ2_def,READ_HELD,HELD_other,SEP_CLAUSES]>>
  simp[AC STAR_ASSOC STAR_COMM]
QED

(* Has the whole file been read? *)
Quote add_cakeml:
  fun rd_is_end is =
    case TextIO.peekChar is of None => True | Some c => False
End

Theorem rd_is_end_spec:
  app (p : 'ffi ffi_proj) ^(fetch_v "rd_is_end" (get_ml_prog_state()))
    [is]
    (READ fs fd is posv s)
    (POSTv v. READ fs fd is posv s * &BOOL (SND s = []) v)
Proof
  xcf "rd_is_end" (get_ml_prog_state ())>>
  xlet`POSTv chv. READ fs fd is posv s * &OPTION_TYPE CHAR (oHD (SND s)) chv`
  >- (
    simp[READ_def]>>
    xpull>>
    xapp_spec peekChar_spec_str>>
    qexistsl_tac [`posv ~~> iv`,`SND s`,`forwardFD fs fd k`,`fd`]>>
    xsimpl>>
    rw[]>>
    rename1`forwardFD (forwardFD fs fd k) fd k1`>>
    qexists_tac`k + k1`>>
    simp[fsFFIPropsTheory.forwardFD_o]>>
    xsimpl)>>
  Cases_on`SND s`>>
  gvs[OPTION_TYPE_def]>>
  xmatch>>
  xcon>>
  xsimpl>>
  EVAL_TAC
QED

(* What a reader of proof files returns: a value v with P v s', where s' is
  what is left of the file *)
Overload READP = ``λfs fd is posv P.
  POSTve
    (λv. SEP_EXISTS s'. READ fs fd is posv s' * &(P v s'))
    (λe. SEP_EXISTS s'. READ fs fd is posv s' * &Fail_exn e)``

(*** The steps of a proof. They are decoded from strings that hold a part of
  the file. ***)

Theorem inputChunk_READ[local]:
  app (p : 'ffi ffi_proj) TextIO_inputChunk_v
    [is]
    (READ fs fd is posv s)
    (POSTv v. SEP_EXISTS xs rest.
      READ fs fd is posv (FST s,rest) *
      &(SND s = xs ++ rest ∧ (xs = "" ⇒ rest = "") ∧
        OPTION_TYPE STRING_TYPE
          (if xs = "" then NONE else SOME (implode xs)) v))
Proof
  simp[READ_def]>>
  xpull>>
  xapp_spec inputChunk_spec>>
  qexistsl_tac [`posv ~~> iv`,`SND s`,`forwardFD fs fd k`,`fd`]>>
  xsimpl>>
  rw[]>>
  rename1`forwardFD (forwardFD fs fd k) fd k1`
  >- (
    qexists_tac`k + k1`>>
    simp[fsFFIPropsTheory.forwardFD_o]>>
    xsimpl)>>
  rename1`SND s = xs ++ rest`>>
  qexistsl_tac [`xs`,`rest`,`k + k1`]>>
  simp[fsFFIPropsTheory.forwardFD_o]>>
  xsimpl
QED

(* Strings from the file, together of at least n characters if it has them *)
(* TMC *)
Quote add_cakeml:
  fun more_chunks is n =
    case TextIO.inputChunk is of
      None => []
    | Some c =>
      let val k = String.size c in
        if k < n then c :: more_chunks is (n - k) else [c]
      end
End

Theorem more_chunks_spec:
  ∀n nv s.
  NUM n nv
  ⇒
  app (p : 'ffi ffi_proj) ^(fetch_v "more_chunks" (get_ml_prog_state()))
    [is; nv]
    (READ fs fd is posv s)
    (POSTv v. SEP_EXISTS cs rest.
      READ fs fd is posv (FST s,rest) *
      &(LIST_TYPE STRING_TYPE cs v ∧ SND s = explode (concat cs) ++ rest ∧
        (if cs = [] then rest = "" else LENGTH rest < LENGTH (SND s))))
Proof
  completeInduct_on`n`>>
  rw[]>>
  xcf "more_chunks" (get_ml_prog_state ())>>
  xlet`POSTv v. SEP_EXISTS xs rest.
    READ fs fd is posv (FST s,rest) *
    &(SND s = xs ++ rest ∧ (xs = "" ⇒ rest = "") ∧
      OPTION_TYPE STRING_TYPE (if xs = "" then NONE else SOME (implode xs)) v)`
  >- (
    xapp_spec inputChunk_READ>>
    qexistsl_tac [`emp`,`s`,`posv`,`fs`,`fd`]>>
    xsimpl)>>
  Cases_on`xs`>>
  gvs[OPTION_TYPE_def]>>
  xmatch
  >- (
    xcon>>
    xsimpl>>
    simp[LIST_TYPE_def])>>
  rename1`SND s = STRING h (t ++ rest)`>>
  xlet_autop>>
  xlet_autop>>
  xif
  >- (
    xlet_autop>>
    xlet`POSTv v. SEP_EXISTS cs rest'.
      READ fs fd is posv (FST s,rest') *
      &(LIST_TYPE STRING_TYPE cs v ∧ rest = explode (concat cs) ++ rest' ∧
        (if cs = [] then rest' = "" else LENGTH rest' < LENGTH rest))`
    >- (
      xapp>>
      qexistsl_tac [`emp`,`(FST s,rest)`]>>
      conj_tac
      >- (
        qexists_tac`n - SUC (STRLEN t)`>>
        simp[])>>
      xsimpl)>>
    xcon>>
    xsimpl>>
    qexistsl_tac [`implode (STRING h t)::cs`,`rest'`]>>
    simp[LIST_TYPE_def,concat_def]>>
    rw[]>>
    gvs[]>>
    xsimpl)>>
  xlet_autop>>
  xcon>>
  xsimpl>>
  qexistsl_tac [`[implode (STRING h t)]`,`rest`]>>
  simp[LIST_TYPE_def,concat_def]>>
  xsimpl
QED

(* What is left of s from position j on, and at least as much again from the
  file; None if there is nothing *)
Quote add_cakeml:
  fun next_chunk is s j =
    let val n = String.size s - j in
      if n = 0 then TextIO.inputChunk is
      else
        case more_chunks is n of
          [] => raise Fail "c Unexpected end of file\n"
        | cs => Some (String.concat (String.substring s j n :: cs))
    end
End

Theorem next_chunk_spec:
  STRING_TYPE s sv ∧ NUM j jv ∧ j ≤ strlen s
  ⇒
  app (p : 'ffi ffi_proj) ^(fetch_v "next_chunk" (get_ml_prog_state()))
    [is; sv; jv]
    (READ fs fd is posv t)
    (POSTve
      (λv. SEP_EXISTS res rest.
        READ fs fd is posv (FST t,rest) *
        &(OPTION_TYPE STRING_TYPE res v ∧
          DROP j (explode s) ++ SND t =
            (case res of NONE => "" | SOME s' => explode s') ++ rest ∧
          (res ≠ NONE ⇒ LENGTH rest < LENGTH (SND t))))
      (λe. SEP_EXISTS t'. READ fs fd is posv t' * &Fail_exn e))
Proof
  rw[]>>
  xcf "next_chunk" (get_ml_prog_state ())>>
  xlet_autop>>
  xlet_autop>>
  xlet_autop>>
  xif
  >- (
    xapp_spec inputChunk_READ>>
    qexistsl_tac [`emp`,`t`,`posv`,`fs`,`fd`]>>
    xsimpl>>
    rpt strip_tac>>
    rename1`SND t = xs ++ rest`>>
    qexistsl_tac [`if xs = "" then NONE else SOME (implode xs)`,`rest`]>>
    Cases_on`xs`>>
    gvs[DROP_LENGTH_TOO_LONG]>>
    xsimpl)>>
  xlet`POSTv v. SEP_EXISTS ds rest.
    READ fs fd is posv (FST t,rest) *
    &(LIST_TYPE STRING_TYPE ds v ∧ SND t = explode (concat ds) ++ rest ∧
      (if ds = [] then rest = "" else LENGTH rest < LENGTH (SND t)))`
  >- (
    xapp>>
    metis_tac[])>>
  namedCases_on`ds` ["","d dt"]>>
  gvs[LIST_TYPE_def]>>
  xmatch
  >- (
    xlet_autop>>
    xraise>>
    xsimpl>>
    simp[Fail_exn_def]>>
    irule_at Any READ_GC)>>
  rpt xlet_autop>>
  qabbrev_tac`s1 = concat (substring s j (strlen s - j)::d::dt)`>>
  xlet`POSTv v. READ fs fd is posv (FST t,rest) * &STRING_TYPE s1 v`
  >- (
    xapp>>
    xsimpl>>
    qexists_tac`substring s j (strlen s - j)::d::dt`>>
    simp[LIST_TYPE_def])>>
  `explode s1 = DROP j (explode s) ++ explode (concat (d::dt))` by (
    simp[Abbr`s1`,Once concat_cons]>>
    Cases_on`s`>>
    gvs[substring_def,DROP_SEG])>>
  xcon>>
  xsimpl>>
  qexistsl_tac [`SOME s1`,`rest`]>>
  simp[OPTION_TYPE_def]>>
  xsimpl
QED

val res = cml_trans_pre "has_byte_pre" has_byte_def;
val res = cml_trans_pre "byte_at_pre" byte_at_def;
val res = cml_trans_pre "next_pos_pre" next_pos_def;
val res = cml_trans_pre "one_byte_pre" one_byte_def;
val res = cml_trans_pre "last_byte_pre" last_byte_def;
val res = cml_trans_pre "more_byte_pre" more_byte_def;
val res = cml_trans_pre "next_weight_pre" next_weight_def;
val res = cml_trans_pre "room_pre" room_def;

Theorem has_byte_pre[local]:
  has_byte_pre b j ⇔ j ≤ 32 * strlen b
Proof
  simp[fetch "-" "has_byte_pre_def",
    semanticPrimitivesTheory.index_in_bounds_def]
QED

val _ = update_precondition has_byte_pre;

Theorem byte_at_pre[local]:
  byte_at_pre b j ⇔ j < strlen b
Proof
  simp[fetch "-" "byte_at_pre_def"]
QED

val _ = update_precondition byte_at_pre;

Theorem next_pos_pre[local]:
  j < strlen b ⇒ next_pos_pre b j
Proof
  simp[fetch "-" "next_pos_pre_def",
    semanticPrimitivesTheory.index_in_bounds_def]
QED

val _ = update_precondition next_pos_pre;

Theorem one_byte_pre[local]:
  one_byte_pre c ⇔ c < 1073741824
Proof
  simp[fetch "-" "one_byte_pre_def",
    semanticPrimitivesTheory.index_in_bounds_def]
QED

val _ = update_precondition one_byte_pre;

Theorem byte_at_lt[local]:
  byte_at s j < 256
Proof
  simp[byte_at_def,ORD_BOUND]
QED

Theorem has_byte_next[local]:
  has_byte s j ⇒ j < strlen s ∧ next_pos s j = j + 1
Proof
  simp[has_byte_def,next_pos_def,smallnum_lt_str_def,smallnum_add_str_def]
QED

(* The weights of the first four bytes of a number *)
Definition is_weight_def:
  is_weight p ⇔ p = 1 ∨ p = 128 ∨ p = 16384 ∨ p = 2097152n
End

(* The arithmetic on a number of at most four bytes, where p is the weight of
  the byte c, and n the value of the bytes before *)
Theorem weight_pre[local]:
  is_weight p ⇒
  room_pre p ∧ (room p ⇒ next_weight_pre p ∧
    is_weight (next_weight p))
Proof
  rw[is_weight_def]>>
  simp[fetch "-" "room_pre_def",fetch "-" "next_weight_pre_def",
    next_weight_def,smallnum_mul_def,
    semanticPrimitivesTheory.index_in_bounds_def]>>
  gvs[room_def,smallnum_lt_def]
QED

Theorem last_byte_pre[local]:
  is_weight p ∧ n < p ∧ one_byte c ⇒
  last_byte_pre n c p ∧ last_byte n c p < 268435456
Proof
  rw[is_weight_def,one_byte_def,smallnum_lt_def]>>
  gvs[fetch "-" "last_byte_pre_def",last_byte_def,smallnum_add_def,
    smallnum_mul_def,semanticPrimitivesTheory.index_in_bounds_def]
QED

Theorem more_byte_pre[local]:
  is_weight p ∧ n < p ∧ ¬one_byte c ∧ c < 256 ⇒
  more_byte_pre n c p ∧ more_byte n c p < next_weight p
Proof
  rw[is_weight_def,one_byte_def,smallnum_lt_def]>>
  gvs[fetch "-" "more_byte_pre_def",more_byte_def,next_weight_def,
    smallnum_add_def,smallnum_sub_def,smallnum_mul_def,
    semanticPrimitivesTheory.index_in_bounds_def]
QED

val res = cml_trans_pre "rd_big_pre" rd_big_def;

Theorem rd_big_pre[local]:
  ∀p n s j. j ≤ strlen s ⇒ rd_big_pre p n s j
Proof
  recInduct rd_big_ind>>
  rpt gen_tac>>
  ntac 2 strip_tac>>
  simp[Once (fetch "-" "rd_big_pre_def")]>>
  strip_tac>>
  imp_res_tac has_byte_next>>
  `byte_at s j < 256` by simp[byte_at_lt]>>
  gvs[next_pos_pre,one_byte_def,smallnum_lt_def]
QED

val _ = update_precondition rd_big_pre;

val res = cml_trans_pre "num_end_pre" num_end_def;

Theorem num_end_pre[local]:
  ∀s j. j ≤ strlen s ⇒ num_end_pre s j
Proof
  recInduct num_end_ind>>
  rpt gen_tac>>
  ntac 2 strip_tac>>
  simp[Once (fetch "-" "num_end_pre_def")]>>
  strip_tac>>
  imp_res_tac has_byte_next>>
  `byte_at s j < 256` by simp[byte_at_lt]>>
  gvs[next_pos_pre,one_byte_def,smallnum_lt_def]
QED

val _ = update_precondition num_end_pre;

val res = cml_trans_pre "num_loop_pre" num_loop_def;

Theorem num_loop_pre[local]:
  ∀p n s j.
    is_weight p ∧ n < p ∧ j ≤ strlen s ⇒
    num_loop_pre p n s j
Proof
  recInduct num_loop_ind>>
  rpt gen_tac>>
  ntac 2 strip_tac>>
  simp[Once (fetch "-" "num_loop_pre_def")]>>
  strip_tac>>
  drule has_byte_next>>
  strip_tac>>
  `byte_at s j < 256` by simp[byte_at_lt]>>
  drule weight_pre>>
  strip_tac>>
  Cases_on`one_byte (byte_at s j)`
  >- (
    drule_all last_byte_pre>>
    simp[next_pos_pre])>>
  drule_all more_byte_pre>>
  strip_tac>>
  gvs[next_pos_pre,rd_big_pre]
QED

val res = cml_trans_pre "num_at_pre" num_at_def;

Theorem num_at_pre[local]:
  j ≤ strlen s ⇒ num_at_pre s j
Proof
  rw[fetch "-" "num_at_pre_def"]>>
  irule num_loop_pre>>
  simp[is_weight_def]
QED

val _ = update_precondition num_at_pre;

val res = cml_trans_pre "skip_nums_pre" skip_nums_def;

Theorem skip_nums_pre[local]:
  ∀k s j. j ≤ strlen s ⇒ skip_nums_pre k s j
Proof
  recInduct skip_nums_ind>>
  rpt gen_tac>>
  ntac 2 strip_tac>>
  simp[Once (fetch "-" "skip_nums_pre_def")]>>
  ntac 3 strip_tac>>
  imp_res_tac has_byte_next>>
  `byte_at s j < 256` by simp[byte_at_lt]>>
  gvs[next_pos_pre,one_byte_def,smallnum_lt_def]
QED

val _ = update_precondition skip_nums_pre;

val _ = use_sub_check true;

val res = cml_trans_pre "node_at_pre" node_at_def;
val res = cml_trans hint_id_def;

val _ = use_sub_check false;

Theorem node_at_pre[local]:
  node_at_pre i x
Proof
  simp[fetch "-" "node_at_pre_def",smallnum_add_def,
    semanticPrimitivesTheory.index_in_bounds_def]
QED

val _ = update_precondition node_at_pre;

val res = cml_trans node_var_def;
val res = cml_trans lit_on_def;
val res = cml_trans_pre "rd_clause_pre" rd_clause_def;

Theorem rd_clause_pre[local]:
  ∀nv u i k p n acc s j.
    is_weight p ∧ n < p ∧ j ≤ strlen s ⇒
    rd_clause_pre nv u i k p n acc s j
Proof
  `∀m nv u i k p n acc s j.
    m = strlen s - j ∧ is_weight p ∧ n < p ∧ j ≤ strlen s ⇒
    rd_clause_pre nv u i k p n acc s j` suffices_by metis_tac[]>>
  completeInduct_on`m`>>
  fs[PULL_FORALL]>>
  rw[]>>
  simp[Once (fetch "-" "rd_clause_pre_def")]>>
  ntac 3 strip_tac>>
  drule has_byte_next>>
  strip_tac>>
  `byte_at s j < 256` by simp[byte_at_lt]>>
  drule weight_pre>>
  strip_tac>>
  `is_weight 1` by simp[is_weight_def]>>
  Cases_on`one_byte (byte_at s j)`
  >- (
    drule_all last_byte_pre>>
    rw[next_pos_pre])>>
  drule_all more_byte_pre>>
  strip_tac>>
  Cases_on`room p`
  >- gvs[next_pos_pre]>>
  gvs[next_pos_pre,rd_big_pre]>>
  rpt strip_tac>>
  imp_res_tac rd_big_range>>
  gvs[]
QED

val res = cml_trans_pre "rd_ids_pre" rd_ids_def;

Theorem rd_ids_pre[local]:
  ∀id e p n s j.
    is_weight p ∧ n < p ∧ j ≤ strlen s ∧ e ≤ strlen s ⇒
    rd_ids_pre id e p n s j
Proof
  `∀m id e p n s j.
    m = strlen s - j ∧ is_weight p ∧ n < p ∧ j ≤ strlen s ∧ e ≤ strlen s ⇒
    rd_ids_pre id e p n s j` suffices_by metis_tac[]>>
  completeInduct_on`m`>>
  fs[PULL_FORALL]>>
  rw[]>>
  simp[Once (fetch "-" "rd_ids_pre_def")]>>
  strip_tac>>
  `has_byte s j` by gvs[has_byte_def,smallnum_lt_str_def]>>
  drule has_byte_next>>
  strip_tac>>
  `byte_at s j < 256` by simp[byte_at_lt]>>
  drule weight_pre>>
  strip_tac>>
  `is_weight 1` by simp[is_weight_def]>>
  Cases_on`one_byte (byte_at s j)`
  >- (
    drule_all last_byte_pre>>
    rw[next_pos_pre])>>
  drule_all more_byte_pre>>
  strip_tac>>
  Cases_on`room p`
  >- gvs[next_pos_pre]>>
  gvs[next_pos_pre,rd_big_pre]>>
  rpt strip_tac>>
  imp_res_tac rd_big_range>>
  gvs[]
QED

val res = cml_trans_pre "ids_end_pre" ids_end_def;

Theorem ids_end_pre[local]:
  j ≤ strlen s ⇒ ids_end_pre s j
Proof
  rw[fetch "-" "ids_end_pre_def"]>>
  metis_tac[num_end_pre,num_at_pre,skip_nums_pre,num_end_range]
QED

val _ = update_precondition ids_end_pre;

val res = cml_trans_pre "ids_at_pre" ids_at_def;

Theorem ids_at_pre[local]:
  j ≤ strlen s ∧ e ≤ strlen s ⇒ ids_at_pre id e s j
Proof
  rw[fetch "-" "ids_at_pre_def",num_end_pre]>>
  irule rd_ids_pre>>
  simp[is_weight_def,num_end_range]
QED

val _ = update_precondition ids_at_pre;

val res = cml_trans_pre "mod4_pre" mod4_def;

Theorem mod4_pre[local]:
  mod4_pre h
Proof
  simp[fetch "-" "mod4_pre_def",int_and_smallnum_and,
    semanticPrimitivesTheory.index_in_bounds_def,smallnum_and_small]
QED

val _ = update_precondition mod4_pre;

val res = cml_trans div4_def;
val res = cml_trans_pre "step_body_pre" step_body_def;

Theorem step_body_pre[local]:
  j ≤ strlen s ⇒ step_body_pre nv i next id next1 h s j
Proof
  `is_weight 1 ∧ 0 < 1n` by simp[is_weight_def]>>
  rw[fetch "-" "step_body_pre_def"]>>
  metis_tac[rd_clause_pre,num_end_pre,num_at_pre,ids_end_pre,ids_at_pre,
    rd_clause_range,num_end_range,ids_end_range]
QED

val _ = update_precondition step_body_pre;

val res = cml_trans_pre "step_at_pre" step_at_def;

Theorem step_at_pre:
  j ≤ strlen s ⇒ step_at_pre nv i next s j
Proof
  rw[fetch "-" "step_at_pre_def"]>>
  metis_tac[num_end_pre,num_at_pre,step_body_pre,num_end_range]
QED

val _ = update_precondition step_at_pre;

Definition proof_mark_def:
  proof_mark = [0x47n; 0x4E; 0x4B; 0x50; 0x52; 0x4F; 0x4F; 0x46]
End

val res = cml_trans proof_mark_def;

Definition proof_mark_ok_def:
  proof_mark_ok mark ⇔ mark = proof_mark
End

val res = cml_trans proof_mark_ok_def;

Definition sizes_ok_def:
  sizes_ok nv m nv2 m2 ⇔ nv2 = nv:num ∧ m2 = m:num
End

val res = cml_trans sizes_ok_def;

(* The header of a proof for a formula with nv variables and m clauses *)
Quote add_cakeml:
  fun rd_proof_start nv m is pos =
    let val mark = rd_bytes 8 is pos in
      if proof_mark_ok mark then
        let val nv2 = rd_varint is pos
            val m2 = rd_varint is pos in
          if sizes_ok nv m nv2 m2 then ()
          else raise Fail "c The proof is for a different formula\n"
        end
      else raise Fail "c The proof file is not a GNKPROOF file\n"
    end
End

Theorem rd_proof_start_spec:
  NUM nv nvv ∧ NUM m mv
  ⇒
  app (p : 'ffi ffi_proj) ^(fetch_v "rd_proof_start" (get_ml_prog_state()))
    [nvv; mv; is; posv]
    (READ fs fd is posv s)
    (READP fs fd is posv (λv s'. UNIT_TYPE () v))
Proof
  rw[]>>
  xcf "rd_proof_start" (get_ml_prog_state ())>>
  xlet`READS fs fd is posv (LIST_TYPE NUM) (rd_list rd_byte 8 s)`
  >- (xapp>>simp[])
  >- xsimpl>>
  rename1`rd_list rd_byte 8 s = SOME (mark,s1)`>>
  xlet_autop>>
  reverse xif
  >- (
    xlet_autop>>
    xraise>>
    xsimpl>>
    simp[Fail_exn_def]>>
    irule_at Any READ_GC)>>
  xlet`READS fs fd is posv NUM (rd_varint s1)`
  >- (xapp>>simp[])
  >- xsimpl>>
  rename1`rd_varint s1 = SOME (nv2,s2)`>>
  xlet`READS fs fd is posv NUM (rd_varint s2)`
  >- (xapp>>simp[])
  >- xsimpl>>
  rename1`rd_varint s2 = SOME (m2,s3)`>>
  xlet_autop>>
  reverse xif
  >- (
    xlet_autop>>
    xraise>>
    xsimpl>>
    simp[Fail_exn_def]>>
    irule_at Any READ_GC)>>
  xcon>>
  xsimpl>>
  irule_at Any READ_GC
QED
