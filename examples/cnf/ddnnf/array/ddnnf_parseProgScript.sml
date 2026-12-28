(*
  Reads a circuit file one node at a time, and a proof file in chunks,
  from input streams
*)
Theory ddnnf_parseProg
Ancestors
  misc UnsafeProof fsFFIProps array_ofProof ccnf_arrayProg ccnf_parseProg cnf ddnnf
  ddnnf_check ddnnf_parsing mlint smallnum_bits basis_ffi
Libs
  preamble basis

val _ = hide_environments true;

val _ = translation_extends "ccnf_parseProg";

val _ = register_type``:'a node``;
val _ = register_type``:place``;
val _ = register_type``:frame``;
val _ = register_type``:rdpos``;
val _ = register_type``:rdnext``;
val _ = register_type``:pstep``;
val _ = register_type``:step_result``;

val DDNNF_NODE_TYPE_def = fetch "-" "DDNNF_NODE_TYPE_def";
val DDNNF_PARSING_RDPOS_TYPE_def = fetch "-" "DDNNF_PARSING_RDPOS_TYPE_def";
val DDNNF_PARSING_RDNEXT_TYPE_def = fetch "-" "DDNNF_PARSING_RDNEXT_TYPE_def";
val DDNNF_PARSING_PLACE_TYPE_def = fetch "-" "DDNNF_PARSING_PLACE_TYPE_def";
val DDNNF_PARSING_FRAME_TYPE_def = fetch "-" "DDNNF_PARSING_FRAME_TYPE_def";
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

(*** The stream on file descriptor fd holds the characters s, and fs is the
  file system before the first read ***)
Definition READ_def:
  READ fs fd is s =
    SEP_EXISTS k.
      STDIO (forwardFD fs fd k) * INSTREAM_STR fd is s (forwardFD fs fd k)
End

Theorem input1_READ:
  app (p : 'ffi ffi_proj) TextIO_input1_v
    [is]
    (READ fs fd is s)
    (POSTv chv. READ fs fd is (TL s) * &OPTION_TYPE CHAR (oHD s) chv)
Proof
  simp[READ_def]>>
  xpull>>
  xapp_spec input1_spec_str>>
  qexistsl_tac [`emp`,`s`,`forwardFD fs fd k`,`fd`]>>
  xsimpl>>
  rw[]>>
  rename1`forwardFD (forwardFD fs fd k) fd k1`>>
  qexists_tac`k + k1`>>
  simp[fsFFIPropsTheory.forwardFD_o]>>
  xsimpl
QED

(*** Strings from the file ***)

Theorem inputChunk_READ[local]:
  app (p : 'ffi ffi_proj) TextIO_inputChunk_v
    [is]
    (READ fs fd is s)
    (POSTv v. SEP_EXISTS xs rest.
      READ fs fd is rest *
      &(s = xs ++ rest ∧ (xs = "" ⇒ rest = "") ∧
        OPTION_TYPE STRING_TYPE
          (if xs = "" then NONE else SOME (implode xs)) v))
Proof
  simp[READ_def]>>
  xpull>>
  xapp_spec inputChunk_spec>>
  qexistsl_tac [`emp`,`s`,`forwardFD fs fd k`,`fd`]>>
  xsimpl>>
  rw[]>>
  rename1`forwardFD (forwardFD fs fd k) fd k1`
  >- (
    qexists_tac`k + k1`>>
    simp[fsFFIPropsTheory.forwardFD_o]>>
    xsimpl)>>
  rename1`xs ≠ ""`>>
  rename1`INSTREAM_STR fd is rest (forwardFD (forwardFD fs fd k) fd k1)`>>
  qexistsl_tac [`xs`,`rest`,`k + k1`]>>
  simp[fsFFIPropsTheory.forwardFD_o]>>
  xsimpl
QED

(* The next n or more characters, or all that are left, as strings. TMC *)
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
    (READ fs fd is s)
    (POSTv v. SEP_EXISTS cs rest.
      READ fs fd is rest *
      &(LIST_TYPE STRING_TYPE cs v ∧ s = explode (concat cs) ++ rest ∧
        (if cs = [] then rest = "" else LENGTH rest < LENGTH s)))
Proof
  completeInduct_on`n`>>
  rw[]>>
  xcf "more_chunks" (get_ml_prog_state ())>>
  xlet`POSTv v. SEP_EXISTS xs rest.
    READ fs fd is rest *
    &(s = xs ++ rest ∧ (xs = "" ⇒ rest = "") ∧
      OPTION_TYPE STRING_TYPE (if xs = "" then NONE else SOME (implode xs)) v)`
  >- (
    xapp_spec inputChunk_READ>>
    qexistsl_tac [`emp`,`s`,`fs`,`fd`]>>
    xsimpl)>>
  namedCases_on`xs` ["","h t"]>>
  gvs[OPTION_TYPE_def]>>
  xmatch
  >- (
    xcon>>
    xsimpl>>
    simp[LIST_TYPE_def])>>
  xlet_autop>>
  xlet_autop>>
  xif
  >- (
    xlet_autop>>
    xlet`POSTv v. SEP_EXISTS cs rest'.
      READ fs fd is rest' *
      &(LIST_TYPE STRING_TYPE cs v ∧ rest = explode (concat cs) ++ rest' ∧
        (if cs = [] then rest' = "" else LENGTH rest' < LENGTH rest))`
    >- (
      xapp>>
      first_assum (irule_at Any)>>
      simp[])>>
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
    (READ fs fd is t)
    (POSTve
      (λv. SEP_EXISTS res rest.
        READ fs fd is rest *
        &(OPTION_TYPE STRING_TYPE res v ∧
          DROP j (explode s) ++ t =
            (case res of NONE => "" | SOME s' => explode s') ++ rest ∧
          (res ≠ NONE ⇒ LENGTH rest < LENGTH t)))
      (λe. SEP_EXISTS t'. READ fs fd is t' * &Fail_exn e))
Proof
  rw[]>>
  xcf "next_chunk" (get_ml_prog_state ())>>
  xlet_autop>>
  xlet_autop>>
  xlet_autop>>
  xif
  >- (
    xapp_spec inputChunk_READ>>
    qexistsl_tac [`emp`,`t`,`fs`,`fd`]>>
    xsimpl>>
    rpt strip_tac>>
    rename1`t = xs ++ rest`>>
    qexistsl_tac [`if xs = "" then NONE else SOME (implode xs)`,`rest`]>>
    Cases_on`xs`>>
    gvs[DROP_LENGTH_TOO_LONG]>>
    xsimpl)>>
  xlet`POSTv v. SEP_EXISTS ds rest.
    READ fs fd is rest *
    &(LIST_TYPE STRING_TYPE ds v ∧ t = explode (concat ds) ++ rest ∧
      (if ds = [] then rest = "" else LENGTH rest < LENGTH t))`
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
    irule_at Any SEP_IMP_REFL_gc)>>
  rpt xlet_autop>>
  qabbrev_tac`s1 = concat (substring s j (strlen s - j)::d::dt)`>>
  xlet`POSTv v. READ fs fd is rest * &STRING_TYPE s1 v`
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

Theorem num_end_pre:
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

Theorem num_at_pre:
  j ≤ strlen s ⇒ num_at_pre s j
Proof
  rw[fetch "-" "num_at_pre_def"]>>
  irule num_loop_pre>>
  simp[is_weight_def]
QED

val _ = update_precondition num_at_pre;
val res = cml_trans_pre "skip_nums_pre" skip_nums_def;

Theorem skip_nums_pre:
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

(*** Nodes, read from strings that hold a part of the file ***)

val _ = use_sub_check true;
val res = cml_trans child_def;
val _ = use_sub_check false;

val res = cml_trans_pre "refs_end_pre" refs_end_def;

Theorem refs_end_pre[local]:
  ∀k j. j ≤ strlen s ⇒ refs_end_pre self k s j
Proof
  Induct_on`k`>>
  rw[]>>
  simp[Once (fetch "-" "refs_end_pre_def")]>>
  simp[num_end_pre,num_at_pre,num_end_range]
QED

val _ = update_precondition refs_end_pre;

val res = cml_trans_pre "refs_at_pre" refs_at_def;

Theorem refs_at_pre[local]:
  ∀k j. j ≤ strlen s ⇒ refs_at_pre self k s j
Proof
  Induct_on`k`>>
  rw[]>>
  simp[Once (fetch "-" "refs_at_pre_def")]>>
  simp[num_end_pre,num_at_pre,num_end_range]
QED

val _ = update_precondition refs_at_pre;

val res = cml_trans small_vars_def;

val res = cml_trans_pre "gaps_end_pre" gaps_end_def;

Theorem gaps_end_pre[local]:
  ∀k m j.
    j ≤ strlen s ∧ lo < 536870912 ∧ hi < 536870912 ∧ k ≤ hi ∧
    m ≤ hi + 1 ⇒
    gaps_end_pre lo hi k m s j
Proof
  Induct_on`k`>>
  rw[]>>
  simp[Once (fetch "-" "gaps_end_pre_def")]>>
  rw[]>>
  imp_res_tac has_byte_next>>
  `byte_at s j < 256` by simp[byte_at_lt]>>
  gvs[num_end_pre,num_at_pre,next_pos_pre,num_end_range,smallnum_add_def,
    smallnum_sub_def,smallnum_le_def]
QED

val _ = update_precondition gaps_end_pre;

val res = cml_trans_pre "small_lit_pre" small_lit_def;

Theorem small_lit_pre[local]:
  c < 1073741824 ⇒ small_lit_pre c
Proof
  simp[fetch "-" "small_lit_pre_def",half_pre,is_odd_pre]
QED

val _ = update_precondition small_lit_pre;

val res = cml_trans_pre "lits_from_pre" lits_from_def;

Theorem lits_from_pre[local]:
  ∀k m j.
    j ≤ strlen s ∧ hi < 536870912 ∧ k ≤ hi ∧ gaps_end lo hi k m s j ≠ 0 ⇒
    lits_from_pre k m s j
Proof
  Induct_on`k`
  >- simp[Once (fetch "-" "lits_from_pre_def")]>>
  simp[gaps_end_SUC]>>
  rpt gen_tac>>
  IF_CASES_TAC>>
  simp[]>>
  strip_tac>>
  `num_end s j ≤ strlen s ∧ k ≤ hi` by (
    simp[]>>
    metis_tac[num_end_range])>>
  first_x_assum drule_all>>
  strip_tac>>
  `has_byte s j` by metis_tac[num_end_has_byte]>>
  drule_then strip_assume_tac has_byte_next>>
  `byte_at s j < 256` by simp[byte_at_lt]>>
  simp[Once (fetch "-" "lits_from_pre_def")]>>
  Cases_on`one_byte (byte_at s j)`>>
  gvs[one_byte_num,num_end_pre,num_at_pre,next_pos_pre,small_lit_pre,
    smallnum_add_def,smallnum_sub_def]
QED

val _ = update_precondition lits_from_pre;

val res = cml_trans_pre "vars_from_pre" vars_from_def;

Theorem vars_from_pre[local]:
  ∀k m j. j ≤ strlen s ⇒ vars_from_pre k m s j
Proof
  Induct_on`k`>>
  rw[]>>
  simp[Once (fetch "-" "vars_from_pre_def")]>>
  simp[num_at_pre,num_end_pre,num_end_range]
QED

val _ = update_precondition vars_from_pre;

val res = cml_trans_pre "list_end_pre" list_end_def;

Theorem list_end_pre[local]:
  j ≤ strlen s ∧ lo < 536870912 ∧ hi < 536870912 ⇒ list_end_pre lo hi s j
Proof
  rw[fetch "-" "list_end_pre_def"]>>
  simp[num_end_pre,num_at_pre,gaps_end_pre,num_end_range]
QED

val _ = update_precondition list_end_pre;

val res = cml_trans_pre "lits_end_pre" lits_end_def;

Theorem lits_end_pre[local]:
  j ≤ strlen s ∧ small_vars nv ⇒ lits_end_pre nv s j
Proof
  rw[fetch "-" "lits_end_pre_def",small_vars_def]>>
  simp[list_end_pre,smallnum_add_def]
QED

val _ = update_precondition lits_end_pre;

val res = cml_trans_pre "lits_at_pre" lits_at_def;

Theorem lits_at_pre[local]:
  j ≤ strlen s ∧ small_vars nv ∧ lits_end nv s j ≠ 0 ⇒ lits_at_pre s j
Proof
  simp[fetch "-" "lits_at_pre_def",lits_end_def,list_end_def,
    small_vars_def,smallnum_add_def]>>
  IF_CASES_TAC>>
  simp[]>>
  IF_CASES_TAC>>
  simp[]>>
  strip_tac>>
  simp[num_end_pre,num_at_pre]>>
  irule lits_from_pre>>
  simp[num_end_range]>>
  first_assum (irule_at Any)>>
  simp[]
QED

val _ = update_precondition lits_at_pre;

val res = cml_trans_pre "vars_end_pre" vars_end_def;

Theorem vars_end_pre[local]:
  j ≤ strlen s ∧ small_vars nv ⇒ vars_end_pre nv s j
Proof
  rw[fetch "-" "vars_end_pre_def",small_vars_def]>>
  simp[list_end_pre]
QED

val _ = update_precondition vars_end_pre;

val res = cml_trans_pre "vars_at_pre" vars_at_def;

Theorem vars_at_pre[local]:
  j ≤ strlen s ⇒ vars_at_pre s j
Proof
  simp[fetch "-" "vars_at_pre_def",num_end_pre,num_at_pre,vars_from_pre,
    num_end_range]
QED

val _ = update_precondition vars_at_pre;

val res = cml_trans_pre "get_arcs_pre" get_arcs_def;

Theorem get_arcs_pre[local]:
  ∀k acc j.
    j ≤ strlen s ∧ small_vars nv ⇒ get_arcs_pre nv self k acc s j
Proof
  Induct_on`k`>>
  rw[]>>
  `lits_end nv s j ≠ 0 ⇒ lits_end nv s j ≤ strlen s` by
    metis_tac[lits_end_list]>>
  simp[Once (fetch "-" "get_arcs_pre_def")]>>
  rw[]>>
  fs[lits_end_pre,num_end_pre,num_at_pre]
  >- (
    first_x_assum irule>>
    metis_tac[num_end_range])>>
  irule lits_at_pre>>
  simp[]>>
  first_assum (irule_at Any)>>
  simp[]
QED

val _ = update_precondition get_arcs_pre;

val res = cml_trans and_tag_def;
val res = cml_trans units_tag_def;
val res = cml_trans frees_tag_def;

val res = cml_trans_pre "get_and_pre" get_and_def;

Theorem get_and_pre[local]:
  j ≤ strlen s ∧ small_vars nv ⇒ get_and_pre nv self units frees k s j
Proof
  strip_tac>>
  `refs_end self k s j ≠ 0 ⇒ refs_end self k s j ≤ strlen s` by
    metis_tac[refs_end_list]>>
  `∀i. lits_end nv s i ≠ 0 ⇒ lits_end nv s i ≤ strlen s` by
    metis_tac[lits_end_list]>>
  rw[fetch "-" "get_and_pre_def"]>>
  gvs[refs_end_pre,refs_at_pre,lits_end_pre,vars_end_pre,vars_at_pre]>>
  metis_tac[lits_at_pre]
QED

val _ = update_precondition get_and_pre;

val res = cml_trans_pre "get_node_pre" get_node_def;

Theorem get_node_pre[local]:
  j ≤ strlen s ∧ small_vars nv ⇒ get_node_pre nv self s j
Proof
  strip_tac>>
  simp[fetch "-" "get_node_pre_def"]>>
  strip_tac>>
  drule_then strip_assume_tac has_byte_next>>
  rw[]>>
  gvs[next_pos_pre,num_end_pre,num_at_pre,num_end_range,get_arcs_pre,
    get_and_pre]
QED

val _ = update_precondition get_node_pre;

(*** Places in the file ***)

(* A place that has at least k characters after it in its string *)
Quote add_cakeml:
  fun have k pl is =
    case pl of At s j =>
    if k <= String.size s - j then pl
    else
      case next_chunk is s j of
        None => raise Fail "c Unexpected end of file\n"
      | Some s => have k (At s 0) is
End

Theorem have_spec:
  ∀n s j plv t.
  LENGTH t = n ∧
  NUM k kv ∧ DDNNF_PARSING_PLACE_TYPE (At s j) plv ∧ j ≤ strlen s
  ⇒
  app (p : 'ffi ffi_proj) ^(fetch_v "have" (get_ml_prog_state()))
    [kv; plv; is]
    (READ fs fd is t)
    (POSTve
      (λv. SEP_EXISTS s' j' t'.
        READ fs fd is t' *
        &(DDNNF_PARSING_PLACE_TYPE (At s' j') v ∧ j' + k ≤ strlen s' ∧
          input s' j' t' = input s j t))
      (λe. SEP_EXISTS t'. READ fs fd is t' * &Fail_exn e))
Proof
  completeInduct_on`n`>>
  rw[]>>
  xcf "have" (get_ml_prog_state ())>>
  qpat_x_assum`DDNNF_PARSING_PLACE_TYPE _ _`
    (strip_assume_tac o SRULE [DDNNF_PARSING_PLACE_TYPE_def])>>
  xmatch>>
  rpt xlet_autop>>
  xif
  >- (
    xvar>>
    xsimpl>>
    qexistsl_tac [`s`,`j`,`t`]>>
    simp[DDNNF_PARSING_PLACE_TYPE_def]>>
    xsimpl)>>
  xlet`POSTve
    (λv. SEP_EXISTS res rest.
      READ fs fd is rest *
      &(OPTION_TYPE STRING_TYPE res v ∧
        DROP j (explode s) ++ t =
          (case res of NONE => "" | SOME s' => explode s') ++ rest ∧
        (res ≠ NONE ⇒ LENGTH rest < LENGTH t)))
    (λe. SEP_EXISTS t'. READ fs fd is t' * &Fail_exn e)`
  >- (xapp>>simp[])
  >- xsimpl>>
  namedCases_on`res` ["","s1"]>>
  gvs[OPTION_TYPE_def]>>
  xmatch
  >- (
    xlet_autop>>
    xraise>>
    xsimpl>>
    simp[Fail_exn_def]>>
    irule_at Any SEP_IMP_REFL_gc)>>
  xlet`POSTv plv1. READ fs fd is rest *
    &DDNNF_PARSING_PLACE_TYPE (At s1 0) plv1`
  >- (
    xcon>>
    xsimpl>>
    simp[DDNNF_PARSING_PLACE_TYPE_def])>>
  `input s j t = input s1 0 rest` by gvs[input_def]>>
  pop_assum SUBST_ALL_TAC>>
  first_x_assum (qspec_then `LENGTH rest` mp_tac)>>
  impl_tac
  >- simp[]>>
  disch_then (qspecl_then [`s1`,`0`,`plv1`,`rest`] mp_tac)>>
  impl_tac
  >- simp[]>>
  strip_tac>>
  xapp
QED

(* The place k characters later *)
Quote add_cakeml:
  fun skip k pl is =
    case pl of At s j =>
    let val n = String.size s - j in
      if k <= n then At s (j + k)
      else
        case TextIO.inputChunk is of
          None => raise Fail "c Unexpected end of file\n"
        | Some t => skip (k - n) (At t 0) is
    end
End

Theorem skip_spec:
  ∀n k kv s j plv t.
  LENGTH t = n ∧
  NUM k kv ∧ DDNNF_PARSING_PLACE_TYPE (At s j) plv ∧ j ≤ strlen s
  ⇒
  app (p : 'ffi ffi_proj) ^(fetch_v "skip" (get_ml_prog_state()))
    [kv; plv; is]
    (READ fs fd is t)
    (POSTve
      (λv. SEP_EXISTS s' j' t'.
        READ fs fd is t' *
        &(DDNNF_PARSING_PLACE_TYPE (At s' j') v ∧ j' ≤ strlen s' ∧
          rd_skip k (input s j t) = SOME (input s' j' t')))
      (λe. SEP_EXISTS t'. READ fs fd is t' * &Fail_exn e))
Proof
  completeInduct_on`n`>>
  rw[]>>
  xcf "skip" (get_ml_prog_state ())>>
  qpat_x_assum`DDNNF_PARSING_PLACE_TYPE _ _`
    (strip_assume_tac o SRULE [DDNNF_PARSING_PLACE_TYPE_def])>>
  xmatch>>
  rpt xlet_autop>>
  xif
  >- (
    rpt xlet_autop>>
    xcon>>
    xsimpl>>
    qexistsl_tac [`s`,`j + k`,`t`]>>
    simp[DDNNF_PARSING_PLACE_TYPE_def,rd_skip_input]>>
    xsimpl)>>
  xlet`POSTv v. SEP_EXISTS xs rest.
    READ fs fd is rest *
    &(t = xs ++ rest ∧ (xs = "" ⇒ rest = "") ∧
      OPTION_TYPE STRING_TYPE (if xs = "" then NONE else SOME (implode xs)) v)`
  >- (
    xapp_spec inputChunk_READ>>
    qexistsl_tac [`emp`,`t`,`fs`,`fd`]>>
    xsimpl)>>
  Cases_on`xs = ""`>>
  gvs[OPTION_TYPE_def]>>
  xmatch
  >- (
    xlet_autop>>
    xraise>>
    xsimpl>>
    simp[Fail_exn_def]>>
    irule_at Any SEP_IMP_REFL_gc)>>
  xlet`POSTv plv1. READ fs fd is rest *
    &DDNNF_PARSING_PLACE_TYPE (At (implode xs) 0) plv1`
  >- (
    xcon>>
    xsimpl>>
    simp[DDNNF_PARSING_PLACE_TYPE_def])>>
  xlet_autop>>
  rename1`NUM (j + k - strlen s) kv1`>>
  first_x_assum (qspec_then `LENGTH rest` mp_tac)>>
  impl_tac
  >- (Cases_on`xs`>>fs[])>>
  disch_then (qspecl_then [`j + k - strlen s`,`kv1`,`implode xs`,`0`,`plv1`,
    `rest`] mp_tac)>>
  impl_tac
  >- simp[]>>
  strip_tac>>
  xapp>>
  xsimpl>>
  rpt strip_tac>>
  rpt (first_assum (irule_at Any))>>
  irule_at Any SEP_IMP_REFL_gc>>
  qpat_x_assum`rd_skip _ _ = _` mp_tac>>
  rw[rd_skip_def,input_def]>>
  fs[DROP_APPEND,DROP_LENGTH_TOO_LONG]
QED

(*** Frames ***)

val res = cml_trans_pre "uint_at_pre" uint_at_def;

Theorem uint_at_pre[local]:
  ∀k j. j + k ≤ strlen s ⇒ uint_at_pre k s j
Proof
  Induct>>
  rw[]>>
  simp[Once (fetch "-" "uint_at_pre_def")]
QED

val _ = update_precondition uint_at_pre;

val res = cml_trans_pre "head_at_pre" head_at_def;

Theorem head_at_pre[local]:
  j + 20 ≤ strlen s ⇒ head_at_pre s j
Proof
  rw[fetch "-" "head_at_pre_def"]>>
  simp[uint_at_pre]
QED

val _ = update_precondition head_at_pre;

val res = cml_trans_pre "head_ok_pre" head_ok_def;

Theorem head_ok_pre[local]:
  j + 20 ≤ strlen s ⇒ head_ok_pre s j
Proof
  rw[fetch "-" "head_ok_pre_def"]>>
  simp[uint_at_pre]
QED

val _ = update_precondition head_ok_pre;

(* The head of the frame at the place pl, and the place after it *)
Quote add_cakeml:
  fun rd_head pl is =
    case have 20 pl is of At s j =>
    if head_ok s j then (head_at s j,At s (j + 20))
    else raise Fail "c Malformed head of a frame in the circuit\n"
End

Theorem rd_head_spec:
  DDNNF_PARSING_PLACE_TYPE (At s j) plv ∧ j ≤ strlen s
  ⇒
  app (p : 'ffi ffi_proj) ^(fetch_v "rd_head" (get_ml_prog_state()))
    [plv; is]
    (READ fs fd is t)
    (POSTve
      (λv. SEP_EXISTS s' j' t'.
        READ fs fd is t' *
        &(PAIR_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))
            DDNNF_PARSING_PLACE_TYPE (head_at s' j',At s' (j' + 20)) v ∧
          j' + 20 ≤ strlen s' ∧ head_ok s' j' ∧
          input s' j' t' = input s j t))
      (λe. SEP_EXISTS t'. READ fs fd is t' * &Fail_exn e))
Proof
  rw[]>>
  xcf "rd_head" (get_ml_prog_state ())>>
  xlet`POSTve
    (λv. SEP_EXISTS s1 j1 t1.
      READ fs fd is t1 *
      &(DDNNF_PARSING_PLACE_TYPE (At s1 j1) v ∧ j1 + 20 ≤ strlen s1 ∧
        input s1 j1 t1 = input s j t))
    (λe. SEP_EXISTS t1. READ fs fd is t1 * &Fail_exn e)`
  >- (
    xapp>>
    simp[]>>
    metis_tac[])
  >- xsimpl>>
  qpat_x_assum`DDNNF_PARSING_PLACE_TYPE (At s1 _) _`
    (strip_assume_tac o SRULE [DDNNF_PARSING_PLACE_TYPE_def])>>
  xmatch>>
  xlet`POSTv v. READ fs fd is t1 * &BOOL (head_ok s1 j1) v`
  >- (
    xapp>>
    xsimpl>>
    rpt (first_assum (irule_at Any))>>
    simp[head_ok_pre])>>
  reverse xif
  >- (
    xlet_autop>>
    xraise>>
    xsimpl>>
    simp[Fail_exn_def]>>
    irule_at Any SEP_IMP_REFL_gc)>>
  xlet_autop>>
  xlet_autop>>
  xlet`POSTv v. READ fs fd is t1 *
    &(PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) (head_at s1 j1) v`
  >- (
    xapp>>
    xsimpl>>
    rpt (first_assum (irule_at Any))>>
    simp[head_at_pre])>>
  xcon>>
  xsimpl>>
  qexistsl_tac [`s1`,`j1`,`t1`]>>
  simp[PAIR_TYPE_def,DDNNF_PARSING_PLACE_TYPE_def]>>
  xsimpl
QED

(* The place after the end of a frame, whose payload had length len *)
Quote add_cakeml:
  fun rd_tail len pl is =
    case have 4 pl is of At s j =>
    if uint_at 4 s j = len then At s (j + 4)
    else raise Fail "c Malformed end of a frame in the circuit\n"
End

Theorem rd_tail_spec:
  NUM len lenv ∧ DDNNF_PARSING_PLACE_TYPE (At s j) plv ∧ j ≤ strlen s
  ⇒
  app (p : 'ffi ffi_proj) ^(fetch_v "rd_tail" (get_ml_prog_state()))
    [lenv; plv; is]
    (READ fs fd is t)
    (POSTve
      (λv. SEP_EXISTS s' j' t'.
        READ fs fd is t' *
        &(DDNNF_PARSING_PLACE_TYPE (At s' j') v ∧ j' ≤ strlen s' ∧
          rd_uint 4 (input s j t) = SOME (len,input s' j' t')))
      (λe. SEP_EXISTS t'. READ fs fd is t' * &Fail_exn e))
Proof
  rw[]>>
  xcf "rd_tail" (get_ml_prog_state ())>>
  xlet`POSTve
    (λv. SEP_EXISTS s1 j1 t1.
      READ fs fd is t1 *
      &(DDNNF_PARSING_PLACE_TYPE (At s1 j1) v ∧ j1 + 4 ≤ strlen s1 ∧
        input s1 j1 t1 = input s j t))
    (λe. SEP_EXISTS t1. READ fs fd is t1 * &Fail_exn e)`
  >- (
    xapp>>
    simp[]>>
    metis_tac[])
  >- xsimpl>>
  qpat_x_assum`DDNNF_PARSING_PLACE_TYPE (At s1 _) _`
    (strip_assume_tac o SRULE [DDNNF_PARSING_PLACE_TYPE_def])>>
  xmatch>>
  qpat_x_assum`_ = input s j t` (SUBST_ALL_TAC o SYM)>>
  xlet`POSTv v. READ fs fd is t1 * &NUM (uint_at 4 s1 j1) v`
  >- (
    xapp>>
    xsimpl>>
    rpt (first_assum (irule_at Any))>>
    simp[uint_at_pre])>>
  rpt xlet_autop>>
  reverse xif
  >- (
    xlet_autop>>
    xraise>>
    xsimpl>>
    simp[Fail_exn_def]>>
    irule_at Any SEP_IMP_REFL_gc)>>
  xlet_autop>>
  xcon>>
  xsimpl>>
  qexistsl_tac [`s1`,`j1 + 4`,`t1`]>>
  simp[DDNNF_PARSING_PLACE_TYPE_def,rd_uint_input]>>
  xsimpl
QED

(* The place after a frame with its payload, of length len, at pl *)
Quote add_cakeml:
  fun past_frame len pl is = rd_tail len (skip len pl is) is
End

Theorem past_frame_spec:
  NUM len lenv ∧ DDNNF_PARSING_PLACE_TYPE (At s j) plv ∧ j ≤ strlen s
  ⇒
  app (p : 'ffi ffi_proj) ^(fetch_v "past_frame" (get_ml_prog_state()))
    [lenv; plv; is]
    (READ fs fd is t)
    (POSTve
      (λv. SEP_EXISTS s' j' t'.
        READ fs fd is t' *
        &(DDNNF_PARSING_PLACE_TYPE (At s' j') v ∧ j' ≤ strlen s' ∧
          LENGTH (input s' j' t') < LENGTH (input s j t) ∧
          ∀nv ns.
            OPTION_BIND (rd_skip len (input s j t))
              (λu. rd_close nv len ns u) = rd_rest nv ns (input s' j' t')))
      (λe. SEP_EXISTS t'. READ fs fd is t' * &Fail_exn e))
Proof
  rw[]>>
  xcf "past_frame" (get_ml_prog_state ())>>
  xlet`POSTve
    (λv. SEP_EXISTS s1 j1 t1.
      READ fs fd is t1 *
      &(DDNNF_PARSING_PLACE_TYPE (At s1 j1) v ∧ j1 ≤ strlen s1 ∧
        rd_skip len (input s j t) = SOME (input s1 j1 t1)))
    (λe. SEP_EXISTS t1. READ fs fd is t1 * &Fail_exn e)`
  >- (
    xapp>>
    simp[]>>
    metis_tac[])
  >- xsimpl>>
  drule rd_skip_LENGTH>>
  strip_tac>>
  xapp>>
  qexistsl_tac [`emp`,`t1`,`s1`,`len`,`j1`,`fs`,`fd`]>>
  simp[]>>
  xsimpl>>
  rpt strip_tac
  >- (
    drule rd_uint_LENGTH>>
    strip_tac>>
    first_assum (irule_at Any)>>
    fs[rd_close_def]>>
    irule_at Any SEP_IMP_REFL_gc>>
    simp[])>>
  irule_at Any SEP_IMP_REFL_gc
QED

val res = cml_trans_pre "footer_at_pre" footer_at_def;

Theorem footer_at_pre[local]:
  j ≤ strlen s ⇒ footer_at_pre self len s j
Proof
  rw[fetch "-" "footer_at_pre_def"]>>
  simp[skip_nums_pre,num_end_pre,num_at_pre,skip_nums_range]
QED

val _ = update_precondition footer_at_pre;

val res = cml_trans_pre "trailer_ok_pre" trailer_ok_def;

Theorem trailer_ok_pre[local]:
  j + 16 ≤ strlen s ⇒ trailer_ok_pre s j
Proof
  simp[fetch "-" "trailer_ok_pre_def"]
QED

val _ = update_precondition trailer_ok_pre;

(* The end of the file *)
Quote add_cakeml:
  fun rd_trailer pl is =
    case have 16 pl is of At s j =>
    if trailer_ok s j then
      if String.size s = j + 16 then
        case TextIO.inputChunk is of
          None => ()
        | Some c => raise Fail "c Text after the end of the circuit\n"
      else raise Fail "c Text after the end of the circuit\n"
    else raise Fail "c Malformed end of the circuit\n"
End

Theorem rd_trailer_spec:
  DDNNF_PARSING_PLACE_TYPE (At s j) plv ∧ j ≤ strlen s
  ⇒
  app (p : 'ffi ffi_proj) ^(fetch_v "rd_trailer" (get_ml_prog_state()))
    [plv; is]
    (READ fs fd is t)
    (POSTve
      (λv. SEP_EXISTS t'.
        READ fs fd is t' * &(UNIT_TYPE () v ∧ is_trailer (input s j t)))
      (λe. SEP_EXISTS t'. READ fs fd is t' * &Fail_exn e))
Proof
  rw[]>>
  xcf "rd_trailer" (get_ml_prog_state ())>>
  xlet`POSTve
    (λv. SEP_EXISTS s1 j1 t1.
      READ fs fd is t1 *
      &(DDNNF_PARSING_PLACE_TYPE (At s1 j1) v ∧ j1 + 16 ≤ strlen s1 ∧
        input s1 j1 t1 = input s j t))
    (λe. SEP_EXISTS t1. READ fs fd is t1 * &Fail_exn e)`
  >- (
    xapp>>
    simp[]>>
    metis_tac[])
  >- xsimpl>>
  qpat_x_assum`DDNNF_PARSING_PLACE_TYPE (At s1 _) _`
    (strip_assume_tac o SRULE [DDNNF_PARSING_PLACE_TYPE_def])>>
  xmatch>>
  qpat_x_assum`_ = input s j t` (SUBST_ALL_TAC o SYM)>>
  xlet`POSTv v. READ fs fd is t1 * &BOOL (trailer_ok s1 j1) v`
  >- (
    xapp>>
    xsimpl>>
    rpt (first_assum (irule_at Any))>>
    simp[trailer_ok_pre])>>
  reverse xif
  >- (
    xlet_autop>>
    xraise>>
    xsimpl>>
    simp[Fail_exn_def]>>
    irule_at Any SEP_IMP_REFL_gc)>>
  rpt xlet_autop>>
  reverse xif
  >- (
    xlet_autop>>
    xraise>>
    xsimpl>>
    simp[Fail_exn_def]>>
    irule_at Any SEP_IMP_REFL_gc)>>
  xlet`POSTv v. SEP_EXISTS xs rest.
    READ fs fd is rest *
    &(t1 = xs ++ rest ∧ (xs = "" ⇒ rest = "") ∧
      OPTION_TYPE STRING_TYPE (if xs = "" then NONE else SOME (implode xs)) v)`
  >- (
    xapp_spec inputChunk_READ>>
    qexistsl_tac [`emp`,`t1`,`fs`,`fd`]>>
    xsimpl)>>
  reverse (Cases_on`xs = ""`)>>
  gvs[OPTION_TYPE_def]>>
  xmatch
  >- (
    xlet_autop>>
    xraise>>
    xsimpl>>
    simp[Fail_exn_def]>>
    irule_at Any SEP_IMP_REFL_gc)>>
  xcon>>
  xsimpl>>
  irule_at Any SEP_IMP_REFL_gc>>
  irule trailer_ok_input>>
  simp[]
QED

(* The rest of the file from the footer's payload, of length len, on *)
Quote add_cakeml:
  fun rd_last self len pl is =
    case have len pl is of At s j =>
    case footer_at self len s j of
      None => raise Fail "c Malformed footer of the circuit\n"
    | Some root =>
        (rd_trailer (rd_tail len (At s (j + len)) is) is;
         Done root self)
End

Theorem rd_last_spec:
  NUM self selfv ∧ NUM len lenv ∧
  DDNNF_PARSING_PLACE_TYPE (At s j) plv ∧ j ≤ strlen s
  ⇒
  app (p : 'ffi ffi_proj) ^(fetch_v "rd_last" (get_ml_prog_state()))
    [selfv; lenv; plv; is]
    (READ fs fd is t)
    (POSTve
      (λv. SEP_EXISTS root payload u u' t'.
        READ fs fd is t' *
        &(DDNNF_PARSING_RDNEXT_TYPE (Done root self) v ∧ root < self ∧
          rd_chars len (input s j t) = SOME (payload,u) ∧
          rd_uint 4 u = SOME (len,u') ∧
          rd_footer payload = SOME root ∧ is_trailer u'))
      (λe. SEP_EXISTS t'. READ fs fd is t' * &Fail_exn e))
Proof
  rw[]>>
  xcf "rd_last" (get_ml_prog_state ())>>
  xlet`POSTve
    (λv. SEP_EXISTS s1 j1 t1.
      READ fs fd is t1 *
      &(DDNNF_PARSING_PLACE_TYPE (At s1 j1) v ∧ j1 + len ≤ strlen s1 ∧
        input s1 j1 t1 = input s j t))
    (λe. SEP_EXISTS t1. READ fs fd is t1 * &Fail_exn e)`
  >- (
    xapp>>
    simp[]>>
    metis_tac[])
  >- xsimpl>>
  qpat_x_assum`DDNNF_PARSING_PLACE_TYPE (At s1 _) _`
    (strip_assume_tac o SRULE [DDNNF_PARSING_PLACE_TYPE_def])>>
  xmatch>>
  qpat_x_assum`_ = input s j t` (SUBST_ALL_TAC o SYM)>>
  xlet`POSTv v. READ fs fd is t1 *
    &OPTION_TYPE NUM (footer_at self len s1 j1) v`
  >- (
    xapp>>
    xsimpl>>
    rpt (first_assum (irule_at Any))>>
    simp[footer_at_pre])>>
  namedCases_on`footer_at self len s1 j1` ["","root"]>>
  gvs[OPTION_TYPE_def]>>
  xmatch
  >- (
    xlet_autop>>
    xraise>>
    xsimpl>>
    simp[Fail_exn_def]>>
    irule_at Any SEP_IMP_REFL_gc)>>
  drule footer_at_footer>>
  strip_tac>>
  xlet_autop>>
  xlet`POSTv plv1. READ fs fd is t1 *
    &DDNNF_PARSING_PLACE_TYPE (At s1 (j1 + len)) plv1`
  >- (
    xcon>>
    xsimpl>>
    simp[DDNNF_PARSING_PLACE_TYPE_def])>>
  xlet`POSTve
    (λv. SEP_EXISTS s2 j2 t2.
      READ fs fd is t2 *
      &(DDNNF_PARSING_PLACE_TYPE (At s2 j2) v ∧ j2 ≤ strlen s2 ∧
        rd_uint 4 (input s1 (j1 + len) t1) = SOME (len,input s2 j2 t2)))
    (λe. SEP_EXISTS t2. READ fs fd is t2 * &Fail_exn e)`
  >- (
    xapp>>
    simp[]>>
    metis_tac[])
  >- xsimpl>>
  xlet`POSTve
    (λv. SEP_EXISTS t3.
      READ fs fd is t3 * &(UNIT_TYPE () v ∧ is_trailer (input s2 j2 t2)))
    (λe. SEP_EXISTS t3. READ fs fd is t3 * &Fail_exn e)`
  >- (
    xapp>>
    simp[]>>
    metis_tac[])
  >- xsimpl>>
  xcon>>
  xsimpl>>
  simp[DDNNF_PARSING_RDNEXT_TYPE_def,rd_chars_input]>>
  irule_at Any SEP_IMP_REFL_gc
QED

(* What comes at the start of a frame, after the nodes below self *)
Quote add_cakeml:
  fun next_frame self pl is =
    case rd_head pl is of ((kind,(n,len)),pl) =>
    if kind = 1 then
      if n = 0 then
        if len = 0 then next_frame self (rd_tail len pl is) is
        else raise Fail "c Malformed node in the circuit\n"
      else
        case pl of At s j =>
        More (Rdpos self (n-1) j (Frame s (j + len) len))
    else if kind = 4 then Dels self pl len
    else if kind = 3 then next_frame self (past_frame len pl is) is
    else if kind = 2 then rd_last self len pl is
    else raise Fail "c The circuit has a frame of an unsupported kind\n"
End

Theorem next_frame_spec:
  ∀n s j plv t.
  LENGTH (input s j t) = n ∧ NUM self selfv ∧
  DDNNF_PARSING_PLACE_TYPE (At s j) plv ∧ j ≤ strlen s ∧
  self = LENGTH ns + 2 ∧ small_vars nv ∧
  parse_bdnnf cs = rd_rest nv ns (input s j t)
  ⇒
  app (p : 'ffi ffi_proj) ^(fetch_v "next_frame" (get_ml_prog_state()))
    [selfv; plv; is]
    (READ fs fd is t)
    (POSTve
      (λv. SEP_EXISTS nxt t'.
        READ fs fd is t' *
        &(DDNNF_PARSING_RDNEXT_TYPE nxt v ∧ rd_at nv cs ns nxt t' ∧
          rd_left nxt t' ≤ LENGTH (input s j t)))
      (λe. SEP_EXISTS t'. READ fs fd is t' * &Fail_exn e))
Proof
  completeInduct_on`n`>>
  rw[]>>
  xcf "next_frame" (get_ml_prog_state ())>>
  xlet`POSTve
    (λv. SEP_EXISTS s1 j1 t1.
      READ fs fd is t1 *
      &(PAIR_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))
          DDNNF_PARSING_PLACE_TYPE (head_at s1 j1,At s1 (j1 + 20)) v ∧
        j1 + 20 ≤ strlen s1 ∧ head_ok s1 j1 ∧
        input s1 j1 t1 = input s j t))
    (λe. SEP_EXISTS t1. READ fs fd is t1 * &Fail_exn e)`
  >- (
    xapp>>
    simp[]>>
    metis_tac[])
  >- xsimpl>>
  namedCases_on`head_at s1 j1` ["kind n len"]>>
  `strlen s1 - j1 + LENGTH t1 = strlen s - j + LENGTH t` by
    metis_tac[LENGTH_input]>>
  qpat_x_assum`input s1 j1 t1 = _` (SUBST_ALL_TAC o SYM)>>
  drule_all rd_rest_head>>
  disch_then (qspecl_then [`t1`,`nv`,`ns`] assume_tac)>>
  fs[PAIR_TYPE_def]>>
  xmatch>>
  xlet_autop>>
  xif
  >- (
    gvs[]>>
    xlet_autop>>
    xif
    >- (
      gvs[rd_nodes_def]>>
      xlet_autop>>
      reverse xif
      >- (
        xlet_autop>>
        xraise>>
        xsimpl>>
        simp[Fail_exn_def]>>
        irule_at Any SEP_IMP_REFL_gc)>>
      gvs[]>>
      xlet`POSTve
        (λv. SEP_EXISTS s2 j2 t2.
          READ fs fd is t2 *
          &(DDNNF_PARSING_PLACE_TYPE (At s2 j2) v ∧ j2 ≤ strlen s2 ∧
            rd_uint 4 (input s1 (j1 + 20) t1) = SOME (0,input s2 j2 t2)))
        (λe. SEP_EXISTS t2. READ fs fd is t2 * &Fail_exn e)`
      >- (
        xapp>>
        simp[]>>
        metis_tac[])
      >- xsimpl>>
      rename1`DDNNF_PARSING_PLACE_TYPE (At s2 _) plv2`>>
      drule rd_uint_LENGTH>>
      strip_tac>>
      first_x_assum (qspec_then `LENGTH (input s2 j2 t2)` mp_tac)>>
      impl_tac
      >- fs[]>>
      disch_then (qspecl_then [`s2`,`j2`,`plv2`,`t2`] mp_tac)>>
      impl_tac
      >- simp[rd_chars_def,rd_close_def]>>
      strip_tac>>
      xapp>>
      xsimpl>>
      rpt strip_tac>>
      rpt (first_assum (irule_at Any))>>
      fs[SEP_IMP_REFL_gc])>>
    qpat_x_assum`DDNNF_PARSING_PLACE_TYPE (At s1 _) _`
      (strip_assume_tac o SRULE [DDNNF_PARSING_PLACE_TYPE_def])>>
    xmatch>>
    rpt xlet_autop>>
    xcon>>
    xsimpl>>
    qexistsl_tac [`More (Rdpos (LENGTH ns + 2) (n - 1) (j1 + 20)
      (Frame s1 (j1 + (len + 20)) len))`,`t1`]>>
    `SUC (n - 1) = n` by simp[]>>
    fs[DDNNF_PARSING_RDNEXT_TYPE_def,DDNNF_PARSING_RDPOS_TYPE_def,
      DDNNF_PARSING_FRAME_TYPE_def,rd_at_def,rd_left_def]>>
    xsimpl)>>
  xlet_autop>>
  xif
  >- (
    gvs[rd_chars_skip]>>
    xcon>>
    xsimpl>>
    qexistsl_tac [`Dels (LENGTH ns + 2) (At s1 (j1 + 20)) len`,`t1`]>>
    fs[DDNNF_PARSING_RDNEXT_TYPE_def,rd_at_def,rd_left_def]>>
    xsimpl)>>
  xlet_autop>>
  xif
  >- (
    gvs[rd_chars_skip]>>
    xlet`POSTve
      (λv. SEP_EXISTS s2 j2 t2.
        READ fs fd is t2 *
        &(DDNNF_PARSING_PLACE_TYPE (At s2 j2) v ∧ j2 ≤ strlen s2 ∧
          LENGTH (input s2 j2 t2) < LENGTH (input s1 (j1 + 20) t1) ∧
          ∀nv ns.
            OPTION_BIND (rd_skip len (input s1 (j1 + 20) t1))
              (λu. rd_close nv len ns u) = rd_rest nv ns (input s2 j2 t2)))
      (λe. SEP_EXISTS t2. READ fs fd is t2 * &Fail_exn e)`
    >- (
      xapp>>
      simp[]>>
      metis_tac[])
    >- xsimpl>>
    rename1`DDNNF_PARSING_PLACE_TYPE (At s2 _) plv2`>>
    last_x_assum (qspec_then `LENGTH (input s2 j2 t2)` mp_tac)>>
    impl_tac
    >- fs[]>>
    disch_then (qspecl_then [`s2`,`j2`,`plv2`,`t2`] mp_tac)>>
    impl_tac
    >- fs[]>>
    strip_tac>>
    xapp>>
    xsimpl>>
    rpt strip_tac>>
    rpt (first_assum (irule_at Any))>>
    fs[SEP_IMP_REFL_gc])>>
  xlet_autop>>
  xif
  >- (
    gvs[]>>
    xapp>>
    xsimpl>>
    qexistsl_tac [`emp`,`t1`,`LENGTH ns + 2`,`s1`,`len`,`j1 + 20`,`fs`,`fd`]>>
    simp[]>>
    xsimpl>>
    rpt strip_tac
    >- (
      rename1`rd_footer payload = SOME root`>>
      qexists_tac`Done root (LENGTH ns + 2)`>>
      simp[rd_at_def,rd_left_def]>>
      irule_at Any SEP_IMP_REFL_gc)>>
    irule_at Any SEP_IMP_REFL_gc)>>
  xlet_autop>>
  xraise>>
  xsimpl>>
  simp[Fail_exn_def]>>
  irule_at Any SEP_IMP_REFL_gc
QED

(* The node at a position, and what comes after it *)
Quote add_cakeml:
  fun rd_next nv rp is =
    case rp of Rdpos self left j fr =>
    case fr of Frame s stop len =>
    case get_node nv self s j of (nd,e) =>
    if e = 0 then
      if stop <= String.size s then
        raise Fail "c Malformed node in the circuit\n"
      else
        case next_chunk is s j of
          None => raise Fail "c Unexpected end of file\n"
        | Some s =>
          rd_next nv (Rdpos self left 0 (Frame s (stop - j) len)) is
    else if left = 0 then
      if e = stop then
        (nd, next_frame (self + 1) (rd_tail len (At s e) is) is)
      else raise Fail "c Malformed node in the circuit\n"
    else if e <= stop then
      (nd, More (Rdpos (self + 1) (left - 1) e fr))
    else raise Fail "c Malformed node in the circuit\n"
End

(* The nodes before the position rp are ns, and nd is the next one *)
Theorem rd_next_spec:
  ∀n rp rpv t.
  LENGTH t = n ∧
  NUM nv nvv ∧ DDNNF_PARSING_RDPOS_TYPE rp rpv ∧ rd_at nv cs ns (More rp) t
  ⇒
  app (p : 'ffi ffi_proj) ^(fetch_v "rd_next" (get_ml_prog_state()))
    [nvv; rpv; is]
    (READ fs fd is t)
    (POSTve
      (λv. SEP_EXISTS nd nxt t'.
        READ fs fd is t' *
        &(PAIR_TYPE (DDNNF_NODE_TYPE NUM) DDNNF_PARSING_RDNEXT_TYPE
            (nd,nxt) v ∧ node_ok nv (LENGTH ns + 2) nd ∧
          rd_at nv cs ((LENGTH ns + 2,nd)::ns) nxt t' ∧
          rd_left nxt t' < rd_left (More rp) t))
      (λe. SEP_EXISTS t'. READ fs fd is t' * &Fail_exn e))
Proof
  completeInduct_on`n`>>
  rw[]>>
  namedCases_on`rp` ["self left j fr"]>>
  namedCases_on`fr` ["s stop len"]>>
  xcf "rd_next" (get_ml_prog_state ())>>
  qpat_assum`DDNNF_PARSING_RDPOS_TYPE _ _`
    (strip_assume_tac o SRULE [DDNNF_PARSING_RDPOS_TYPE_def,
      DDNNF_PARSING_FRAME_TYPE_def])>>
  xmatch>>
  xmatch>>
  `self = LENGTH ns + 2 ∧ small_vars nv ∧ j ≤ strlen s ∧ j ≤ stop` by
    fs[rd_at_def]>>
  qpat_x_assum`self = _` SUBST_ALL_TAC>>
  xlet`POSTv v. READ fs fd is t *
    &PAIR_TYPE (DDNNF_NODE_TYPE NUM) NUM
      (get_node nv (LENGTH ns + 2) s j) v`
  >- (
    xapp>>
    xsimpl>>
    rpt (first_assum (irule_at Any))>>
    simp[get_node_pre])>>
  namedCases_on`get_node nv (LENGTH ns + 2) s j` ["nd e"]>>
  fs[PAIR_TYPE_def]>>
  xmatch>>
  xlet_autop>>
  xif
  >- (
    xlet_autop>>
    xlet_autop>>
    xif
    >- (
      xlet_autop>>
      xraise>>
      xsimpl>>
      simp[Fail_exn_def]>>
      irule_at Any SEP_IMP_REFL_gc)>>
    xlet`POSTve
      (λv. SEP_EXISTS res rest.
        READ fs fd is rest *
        &(OPTION_TYPE STRING_TYPE res v ∧
          DROP j (explode s) ++ t =
            (case res of NONE => "" | SOME s' => explode s') ++ rest ∧
          (res ≠ NONE ⇒ LENGTH rest < LENGTH t)))
      (λe. SEP_EXISTS t'. READ fs fd is t' * &Fail_exn e)`
    >- (
      xapp>>
      simp[])
    >- xsimpl>>
    namedCases_on`res` ["","s1"]>>
    fs[OPTION_TYPE_def]>>
    xmatch
    >- (
      xlet_autop>>
      xraise>>
      xsimpl>>
      simp[Fail_exn_def]>>
      irule_at Any SEP_IMP_REFL_gc)>>
    xlet_autop>>
    xlet_autop>>
    xlet`POSTv rpv1. READ fs fd is rest *
      &DDNNF_PARSING_RDPOS_TYPE
        (Rdpos (LENGTH ns + 2) left 0 (Frame s1 (stop - j) len)) rpv1`
    >- (
      xcon>>
      xsimpl>>
      simp[DDNNF_PARSING_RDPOS_TYPE_def,DDNNF_PARSING_FRAME_TYPE_def])>>
    `input s j t = input s1 0 rest` by gvs[input_def]>>
    `rd_at nv cs ns
      (More (Rdpos (LENGTH ns + 2) left 0 (Frame s1 (stop - j) len))) rest` by
      fs[rd_at_def]>>
    `LENGTH (input s j t) = LENGTH (input s1 0 rest)` by
      metis_tac[]>>
    first_x_assum (qspec_then `LENGTH rest` mp_tac)>>
    impl_tac
    >- simp[]>>
    disch_then (qspecl_then [`Rdpos (LENGTH ns + 2) left 0
      (Frame s1 (stop - j) len)`,`rpv1`,`rest`] mp_tac)>>
    impl_tac
    >- simp[]>>
    strip_tac>>
    xapp>>
    xsimpl>>
    rpt strip_tac>>
    rpt (first_assum (irule_at Any))>>
    fs[rd_left_def,SEP_IMP_REFL_gc])>>
  `j < e ∧ e ≤ strlen s` by metis_tac[get_node_node]>>
  `node_ok nv (LENGTH ns + 2) nd` by metis_tac[get_node_ok]>>
  xlet_autop>>
  xif
  >- (
    xlet_autop>>
    reverse xif
    >- (
      xlet_autop>>
      xraise>>
      xsimpl>>
      simp[Fail_exn_def]>>
      irule_at Any SEP_IMP_REFL_gc)>>
    gvs[]>>
    xlet`POSTv plv1. READ fs fd is t * &DDNNF_PARSING_PLACE_TYPE (At s e) plv1`
    >- (
      xcon>>
      xsimpl>>
      simp[DDNNF_PARSING_PLACE_TYPE_def])>>
    xlet`POSTve
      (λv. SEP_EXISTS s1 j1 t1.
        READ fs fd is t1 *
        &(DDNNF_PARSING_PLACE_TYPE (At s1 j1) v ∧ j1 ≤ strlen s1 ∧
          rd_uint 4 (input s e t) = SOME (len,input s1 j1 t1)))
      (λe. SEP_EXISTS t1. READ fs fd is t1 * &Fail_exn e)`
    >- (
      xapp>>
      simp[]>>
      metis_tac[])
    >- xsimpl>>
    `parse_bdnnf cs =
      rd_rest nv ((LENGTH ns + 2,nd)::ns) (input s1 j1 t1)` by (
      irule rd_at_last>>
      rpt (first_assum (irule_at Any))>>
      simp[])>>
    drule rd_uint_LENGTH>>
    strip_tac>>
    xlet_autop>>
    xlet`POSTve
      (λv. SEP_EXISTS nxt t2.
        READ fs fd is t2 *
        &(DDNNF_PARSING_RDNEXT_TYPE nxt v ∧
          rd_at nv cs ((LENGTH ns + 2,nd)::ns) nxt t2 ∧
          rd_left nxt t2 ≤ LENGTH (input s1 j1 t1)))
      (λe. SEP_EXISTS t2. READ fs fd is t2 * &Fail_exn e)`
    >- (
      xapp>>
      simp[ADD1])
    >- xsimpl>>
    xcon>>
    xsimpl>>
    rpt (first_assum (irule_at Any))>>
    fs[rd_left_def]>>
    xsimpl)>>
  xlet_autop>>
  reverse xif
  >- (
    xlet_autop>>
    xraise>>
    xsimpl>>
    simp[Fail_exn_def]>>
    irule_at Any SEP_IMP_REFL_gc)>>
  rpt xlet_autop>>
  xcon>>
  xsimpl>>
  drule_all rd_at_next>>
  strip_tac>>
  first_assum (irule_at Any)>>
  fs[DDNNF_PARSING_RDNEXT_TYPE_def,DDNNF_PARSING_RDPOS_TYPE_def,
    DDNNF_PARSING_FRAME_TYPE_def,rd_left_def]>>
  xsimpl
QED

(* Skips a delete frame *)
Quote add_cakeml:
  fun skip_dels self pl len is =
    next_frame self (past_frame len pl is) is
End

Theorem skip_dels_spec:
  NUM self selfv ∧ DDNNF_PARSING_PLACE_TYPE pl plv ∧ NUM len lenv ∧
  rd_at nv cs ns (Dels self pl len) t
  ⇒
  app (p : 'ffi ffi_proj) ^(fetch_v "skip_dels" (get_ml_prog_state()))
    [selfv; plv; lenv; is]
    (READ fs fd is t)
    (POSTve
      (λv. SEP_EXISTS nxt t'.
        READ fs fd is t' *
        &(DDNNF_PARSING_RDNEXT_TYPE nxt v ∧ rd_at nv cs ns nxt t' ∧
          rd_left nxt t' < rd_left (Dels self pl len) t))
      (λe. SEP_EXISTS t'. READ fs fd is t' * &Fail_exn e))
Proof
  namedCases_on`pl` ["s j"]>>
  rw[rd_at_def]>>
  xcf "skip_dels" (get_ml_prog_state ())>>
  xlet`POSTve
    (λv. SEP_EXISTS s2 j2 t2.
      READ fs fd is t2 *
      &(DDNNF_PARSING_PLACE_TYPE (At s2 j2) v ∧ j2 ≤ strlen s2 ∧
        LENGTH (input s2 j2 t2) < LENGTH (input s j t) ∧
        ∀nv ns.
          OPTION_BIND (rd_skip len (input s j t))
            (λu. rd_close nv len ns u) = rd_rest nv ns (input s2 j2 t2)))
    (λe. SEP_EXISTS t2. READ fs fd is t2 * &Fail_exn e)`
  >- (
    xapp>>
    simp[]>>
    metis_tac[])
  >- xsimpl>>
  xapp>>
  qexistsl_tac [`emp`,`t2`,`s2`,`nv`,`ns`,`j2`,`fs`,`fd`,`cs`]>>
  simp[]>>
  xsimpl>>
  rpt strip_tac>>
  rpt (first_assum (irule_at Any))>>
  fs[rd_left_def,SEP_IMP_REFL_gc]
QED

(* Reads the rest of the circuit file, down to its end. Returns the root. *)
Quote add_cakeml:
  fun rd_to_end nv nxt is =
    case nxt of
      More rp => (case rd_next nv rp is of (nd,nxt) => rd_to_end nv nxt is)
    | Dels self pl len => rd_to_end nv (skip_dels self pl len is) is
    | Done root top => (root,nxt)
End

Theorem rd_to_end_spec:
  ∀k ns nxt nxtv s.
  k = rd_left nxt s ∧
  NUM nv nvv ∧ DDNNF_PARSING_RDNEXT_TYPE nxt nxtv ∧ rd_at nv cs ns nxt s
  ⇒
  app (p : 'ffi ffi_proj) ^(fetch_v "rd_to_end" (get_ml_prog_state()))
    [nvv; nxtv; is]
    (READ fs fd is s)
    (POSTve
      (λv. SEP_EXISTS root tp ns' s'.
        READ fs fd is s' *
        &(PAIR_TYPE NUM DDNNF_PARSING_RDNEXT_TYPE (root,Done root tp) v ∧
          rd_at nv cs ns' (Done root tp) s'))
      (λe. SEP_EXISTS s'. READ fs fd is s' * &Fail_exn e))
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
    simp[SEP_IMP_REFL_gc])
  >- (
    rename1`rd_at nv cs ns (Dels self pl len) s`>>
    xmatch>>
    xlet`POSTve
      (λv. SEP_EXISTS nxt s'.
        READ fs fd is s' *
        &(DDNNF_PARSING_RDNEXT_TYPE nxt v ∧ rd_at nv cs ns nxt s' ∧
          rd_left nxt s' < rd_left (Dels self pl len) s))
      (λe. SEP_EXISTS s'. READ fs fd is s' * &Fail_exn e)`
    >- (
      xapp>>
      simp[]>>
      metis_tac[])
    >- xsimpl>>
    rename1`DDNNF_PARSING_RDNEXT_TYPE nxt nxtv`>>
    first_x_assum (qspec_then `rd_left nxt s'` mp_tac)>>
    impl_tac
    >- simp[]>>
    disch_then (qspecl_then [`ns`,`nxt`,`nxtv`,`s'`] mp_tac)>>
    impl_tac
    >- simp[]>>
    strip_tac>>
    xapp)>>
  rename1`DDNNF_PARSING_RDPOS_TYPE rp rpv`>>
  xmatch>>
  xlet`POSTve
    (λv. SEP_EXISTS nd nxt s'.
      READ fs fd is s' *
      &(PAIR_TYPE (DDNNF_NODE_TYPE NUM) DDNNF_PARSING_RDNEXT_TYPE
          (nd,nxt) v ∧ node_ok nv (LENGTH ns + 2) nd ∧
        rd_at nv cs ((LENGTH ns + 2,nd)::ns) nxt s' ∧
        rd_left nxt s' < rd_left (More rp) s))
    (λe. SEP_EXISTS s'. READ fs fd is s' * &Fail_exn e)`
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
  >- simp[]>>
  disch_then (qspecl_then [`(LENGTH ns + 2,nd)::ns`,`nxt`,`nxtv`,`s'`] mp_tac)>>
  impl_tac
  >- simp[]>>
  strip_tac>>
  xapp
QED

val res = cml_trans_pre "start_ok_pre" start_ok_def;

Theorem start_ok_pre[local]:
  j + 8 ≤ strlen s ⇒ start_ok_pre s j
Proof
  simp[fetch "-" "start_ok_pre_def"]
QED

val _ = update_precondition start_ok_pre;

val res = cml_trans_pre "header_at_pre" header_at_def;

Theorem header_at_pre[local]:
  j ≤ strlen s ⇒ header_at_pre len s j
Proof
  rw[fetch "-" "header_at_pre_def"]>>
  simp[num_end_pre,num_at_pre]
QED

val _ = update_precondition header_at_pre;

(* The header of a circuit over the variables 1..nv, and what comes after
  it *)
Quote add_cakeml:
  fun rd_start nv is =
    case have 16 (At "" 0) is of At s j =>
    if start_ok s j then
      if uint_at 4 s (j + 8) = 2 then
        let val len = uint_at 4 s (j + 12) in
          case have len (At s (j + 16)) is of At s j =>
          case header_at len s j of
            None => raise Fail "c Malformed header of the circuit\n"
          | Some nv2 =>
            if nv2 = nv then
              if small_vars nv then next_frame 2 (At s (j + len)) is
              else raise Fail "c The circuit has too many variables\n"
            else raise Fail
              "c The circuit and the formula have different numbers of variables\n"
        end
      else raise Fail "c The circuit is not in version 2 of the format\n"
    else raise Fail "c The circuit file is not a BDNNF file\n"
End

Theorem rd_start_spec:
  NUM nv nvv
  ⇒
  app (p : 'ffi ffi_proj) ^(fetch_v "rd_start" (get_ml_prog_state()))
    [nvv; is]
    (READ fs fd is cs)
    (POSTve
      (λv. SEP_EXISTS nxt s'.
        READ fs fd is s' *
        &(DDNNF_PARSING_RDNEXT_TYPE nxt v ∧ rd_at nv cs [] nxt s'))
      (λe. SEP_EXISTS s'. READ fs fd is s' * &Fail_exn e))
Proof
  rw[]>>
  xcf "rd_start" (get_ml_prog_state ())>>
  xlet`POSTv plv. READ fs fd is cs *
    &DDNNF_PARSING_PLACE_TYPE (At «» 0) plv`
  >- (
    xcon>>
    xsimpl>>
    simp[DDNNF_PARSING_PLACE_TYPE_def])>>
  xlet`POSTve
    (λv. SEP_EXISTS s j t1.
      READ fs fd is t1 *
      &(DDNNF_PARSING_PLACE_TYPE (At s j) v ∧ j + 16 ≤ strlen s ∧
        input s j t1 = input «» 0 cs))
    (λe. SEP_EXISTS t1. READ fs fd is t1 * &Fail_exn e)`
  >- (
    xapp>>
    simp[]>>
    metis_tac[])
  >- xsimpl>>
  qpat_x_assum`DDNNF_PARSING_PLACE_TYPE (At s _) _`
    (strip_assume_tac o SRULE [DDNNF_PARSING_PLACE_TYPE_def])>>
  xmatch>>
  xlet`POSTv v. READ fs fd is t1 * &BOOL (start_ok s j) v`
  >- (
    xapp>>
    xsimpl>>
    rpt (first_assum (irule_at Any))>>
    simp[start_ok_pre])>>
  reverse xif
  >- (
    xlet_autop>>
    xraise>>
    xsimpl>>
    simp[Fail_exn_def]>>
    irule_at Any SEP_IMP_REFL_gc)>>
  xlet_autop>>
  xlet`POSTv v. READ fs fd is t1 * &NUM (uint_at 4 s (j + 8)) v`
  >- (
    xapp>>
    xsimpl>>
    rpt (first_assum (irule_at Any))>>
    simp[uint_at_pre])>>
  xlet_autop>>
  reverse xif
  >- (
    xlet_autop>>
    xraise>>
    xsimpl>>
    simp[Fail_exn_def]>>
    irule_at Any SEP_IMP_REFL_gc)>>
  xlet_autop>>
  xlet`POSTv v. READ fs fd is t1 * &NUM (uint_at 4 s (j + 12)) v`
  >- (
    xapp>>
    xsimpl>>
    rpt (first_assum (irule_at Any))>>
    simp[uint_at_pre])>>
  xlet_autop>>
  xlet`POSTv plv1. READ fs fd is t1 *
    &DDNNF_PARSING_PLACE_TYPE (At s (j + 16)) plv1`
  >- (
    xcon>>
    xsimpl>>
    simp[DDNNF_PARSING_PLACE_TYPE_def])>>
  xlet`POSTve
    (λv. SEP_EXISTS s1 j1 t2.
      READ fs fd is t2 *
      &(DDNNF_PARSING_PLACE_TYPE (At s1 j1) v ∧
        j1 + uint_at 4 s (j + 12) ≤ strlen s1 ∧
        input s1 j1 t2 = input s (j + 16) t1))
    (λe. SEP_EXISTS t2. READ fs fd is t2 * &Fail_exn e)`
  >- (
    xapp>>
    simp[]>>
    metis_tac[])
  >- xsimpl>>
  qpat_x_assum`DDNNF_PARSING_PLACE_TYPE (At s1 _) _`
    (strip_assume_tac o SRULE [DDNNF_PARSING_PLACE_TYPE_def])>>
  xmatch>>
  xlet`POSTv v. READ fs fd is t2 *
    &OPTION_TYPE NUM (header_at (uint_at 4 s (j + 12)) s1 j1) v`
  >- (
    xapp>>
    xsimpl>>
    rpt (first_assum (irule_at Any))>>
    simp[header_at_pre])>>
  namedCases_on`header_at (uint_at 4 s (j + 12)) s1 j1` ["","nv2"]>>
  fs[OPTION_TYPE_def]>>
  xmatch
  >- (
    xlet_autop>>
    xraise>>
    xsimpl>>
    simp[Fail_exn_def]>>
    irule_at Any SEP_IMP_REFL_gc)>>
  xlet_autop>>
  reverse xif
  >- (
    xlet_autop>>
    xraise>>
    xsimpl>>
    simp[Fail_exn_def]>>
    irule_at Any SEP_IMP_REFL_gc)>>
  xlet_autop>>
  reverse xif
  >- (
    xlet_autop>>
    xraise>>
    xsimpl>>
    simp[Fail_exn_def]>>
    irule_at Any SEP_IMP_REFL_gc)>>
  xlet_autop>>
  xlet`POSTv plv2. READ fs fd is t2 *
    &DDNNF_PARSING_PLACE_TYPE (At s1 (j1 + uint_at 4 s (j + 12))) plv2`
  >- (
    xcon>>
    xsimpl>>
    simp[DDNNF_PARSING_PLACE_TYPE_def])>>
  `parse_bdnnf (input s j t1) =
    rd_rest nv [] (input s1 (j1 + uint_at 4 s (j + 12)) t2)` by (
    irule rd_header_at>>
    gvs[])>>
  `input s j t1 = cs` by simp[input_def]>>
  xapp>>
  qexistsl_tac [`emp`,`t2`,`s1`,`nv`,`[]`,`j1 + uint_at 4 s (j + 12)`,`fs`,
    `fd`,`cs`]>>
  gvs[]>>
  xsimpl>>
  rpt strip_tac>>
  rpt (first_assum (irule_at Any))>>
  irule_at Any SEP_IMP_REFL_gc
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
  HELD fs k fd is s = INSTREAM_STR fd is s (forwardFD fs fd k)
End

(* The two streams, on different file descriptors fd1 and fd2 *)
Definition READ2_def:
  READ2 fs fd1 is1 s1 fd2 is2 s2 =
    SEP_EXISTS k1 k2.
      STDIO (forwardFD (forwardFD fs fd1 k1) fd2 k2) *
      HELD fs k1 fd1 is1 s1 * HELD fs k2 fd2 is2 s2
End

Theorem HELD_other[local]:
  fd1 ≠ fd2 ⇒
  HELD (forwardFD fs fd2 k) k1 fd1 is1 s1 = HELD fs k1 fd1 is1 s1
Proof
  rw[HELD_def,INSTREAM_STR_def,get_fd_content_forwardFD_other]
QED

Theorem READ_HELD:
  READ fs fd is s =
  SEP_EXISTS k. STDIO (forwardFD fs fd k) * HELD fs k fd is s
Proof
  rw[READ_def,HELD_def]
QED

(* The first stream alone, and the second one *)
Theorem READ2_fst:
  fd1 ≠ fd2 ⇒
  READ2 fs fd1 is1 s1 fd2 is2 s2 =
  SEP_EXISTS k.
    READ (forwardFD fs fd2 k) fd1 is1 s1 * HELD fs k fd2 is2 s2
Proof
  rw[READ2_def,READ_HELD,HELD_other,SEP_CLAUSES]>>
  rw[FUN_EQ_THM,SEP_EXISTS_THM]>>
  metis_tac[forwardFD_comm]
QED

Theorem READ2_snd:
  fd1 ≠ fd2 ⇒
  READ2 fs fd1 is1 s1 fd2 is2 s2 =
  SEP_EXISTS k.
    READ (forwardFD fs fd1 k) fd2 is2 s2 * HELD fs k fd1 is1 s1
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
    (READ fs fd is s)
    (POSTv v. READ fs fd is s * &BOOL (s = []) v)
Proof
  xcf "rd_is_end" (get_ml_prog_state ())>>
  xlet`POSTv chv. READ fs fd is s * &OPTION_TYPE CHAR (oHD s) chv`
  >- (
    simp[READ_def]>>
    xpull>>
    xapp_spec peekChar_spec_str>>
    qexistsl_tac [`emp`,`s`,`forwardFD fs fd k`,`fd`]>>
    xsimpl>>
    rw[]>>
    rename1`forwardFD (forwardFD fs fd k) fd k1`>>
    qexists_tac`k + k1`>>
    simp[fsFFIPropsTheory.forwardFD_o]>>
    xsimpl)>>
  Cases_on`s`>>
  gvs[OPTION_TYPE_def]>>
  xmatch>>
  xcon>>
  xsimpl>>
  EVAL_TAC
QED

(***
  The steps of a proof, decoded from strings that hold a part of the file
 ***)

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

Definition proof_mark_ok_def:
  proof_mark_ok s j ⇔ substring s j 8 = «GNKPROOF»
End

val res = cml_trans_pre "proof_mark_ok_pre" proof_mark_ok_def;

Theorem proof_mark_ok_pre[local]:
  j + 8 ≤ strlen s ⇒ proof_mark_ok_pre s j
Proof
  simp[fetch "-" "proof_mark_ok_pre_def"]
QED

val _ = update_precondition proof_mark_ok_pre;

Definition sizes_ok_def:
  sizes_ok nv m nv2 m2 ⇔ nv2 = nv:num ∧ m2 = m:num
End

val res = cml_trans sizes_ok_def;

(* The number at a place, and the place after it *)
Quote add_cakeml:
  fun rd_num pl is =
    case pl of At s j =>
    let val e = num_end s j in
      if e = 0 then
        case next_chunk is s j of
          None => raise Fail "c Unexpected end of file\n"
        | Some s => rd_num (At s 0) is
      else (num_at s j,At s e)
    end
End

Theorem rd_num_spec:
  ∀n s j plv t.
  LENGTH t = n ∧ DDNNF_PARSING_PLACE_TYPE (At s j) plv ∧ j ≤ strlen s
  ⇒
  app (p : 'ffi ffi_proj) ^(fetch_v "rd_num" (get_ml_prog_state()))
    [plv; is]
    (READ fs fd is t)
    (POSTve
      (λv. SEP_EXISTS x s' j' t'.
        READ fs fd is t' *
        &(PAIR_TYPE NUM DDNNF_PARSING_PLACE_TYPE (x,At s' j') v ∧
          j' ≤ strlen s'))
      (λe. SEP_EXISTS t'. READ fs fd is t' * &Fail_exn e))
Proof
  completeInduct_on`n`>>
  rw[]>>
  xcf "rd_num" (get_ml_prog_state ())>>
  qpat_x_assum`DDNNF_PARSING_PLACE_TYPE _ _`
    (strip_assume_tac o SRULE [DDNNF_PARSING_PLACE_TYPE_def])>>
  xmatch>>
  xlet`POSTv v. READ fs fd is t * &NUM (num_end s j) v`
  >- (
    xapp>>
    xsimpl>>
    rpt (first_assum (irule_at Any))>>
    simp[num_end_pre])>>
  xlet_autop>>
  reverse xif
  >- (
    xlet`POSTv plv1. READ fs fd is t *
      &DDNNF_PARSING_PLACE_TYPE (At s (num_end s j)) plv1`
    >- (
      xcon>>
      xsimpl>>
      simp[DDNNF_PARSING_PLACE_TYPE_def])>>
    xlet`POSTv v. READ fs fd is t * &NUM (num_at s j) v`
    >- (
      xapp>>
      xsimpl>>
      rpt (first_assum (irule_at Any))>>
      simp[num_at_pre])>>
    xcon>>
    xsimpl>>
    simp[PAIR_TYPE_def]>>
    rpt (first_assum (irule_at Any))>>
    simp[num_end_range]>>
    irule_at Any SEP_IMP_REFL_gc)>>
  xlet`POSTve
    (λv. SEP_EXISTS res rest.
      READ fs fd is rest *
      &(OPTION_TYPE STRING_TYPE res v ∧
        DROP j (explode s) ++ t =
          (case res of NONE => "" | SOME s' => explode s') ++ rest ∧
        (res ≠ NONE ⇒ LENGTH rest < LENGTH t)))
    (λe. SEP_EXISTS t'. READ fs fd is t' * &Fail_exn e)`
  >- (xapp>>simp[])
  >- xsimpl>>
  namedCases_on`res` ["","s1"]>>
  gvs[OPTION_TYPE_def]>>
  xmatch
  >- (
    xlet_autop>>
    xraise>>
    xsimpl>>
    simp[Fail_exn_def]>>
    irule_at Any SEP_IMP_REFL_gc)>>
  xlet`POSTv plv1. READ fs fd is rest *
    &DDNNF_PARSING_PLACE_TYPE (At s1 0) plv1`
  >- (
    xcon>>
    xsimpl>>
    simp[DDNNF_PARSING_PLACE_TYPE_def])>>
  first_x_assum (qspec_then `LENGTH rest` mp_tac)>>
  impl_tac
  >- simp[]>>
  disch_then (qspecl_then [`s1`,`0`,`plv1`,`rest`] mp_tac)>>
  impl_tac
  >- simp[]>>
  strip_tac>>
  xapp
QED

(* The place after the header of a proof *)
Quote add_cakeml:
  fun rd_proof_start nv m is =
    case have 8 (At "" 0) is of At s j =>
    if proof_mark_ok s j then
      case rd_num (At s (j + 8)) is of (nv2,pl) =>
      case rd_num pl is of (m2,pl) =>
      if sizes_ok nv m nv2 m2 then pl
      else raise Fail "c The proof is for a different formula\n"
    else raise Fail "c The proof file is not a GNKPROOF file\n"
End

Theorem rd_proof_start_spec:
  NUM nv nvv ∧ NUM m mv
  ⇒
  app (p : 'ffi ffi_proj) ^(fetch_v "rd_proof_start" (get_ml_prog_state()))
    [nvv; mv; is]
    (READ fs fd is t)
    (POSTve
      (λv. SEP_EXISTS s j t'.
        READ fs fd is t' *
        &(DDNNF_PARSING_PLACE_TYPE (At s j) v ∧ j ≤ strlen s))
      (λe. SEP_EXISTS t'. READ fs fd is t' * &Fail_exn e))
Proof
  rw[]>>
  xcf "rd_proof_start" (get_ml_prog_state ())>>
  xlet`POSTv plv. READ fs fd is t *
    &DDNNF_PARSING_PLACE_TYPE (At «» 0) plv`
  >- (
    xcon>>
    xsimpl>>
    simp[DDNNF_PARSING_PLACE_TYPE_def])>>
  xlet`POSTve
    (λv. SEP_EXISTS s j t1.
      READ fs fd is t1 *
      &(DDNNF_PARSING_PLACE_TYPE (At s j) v ∧ j + 8 ≤ strlen s ∧
        input s j t1 = input «» 0 t))
    (λe. SEP_EXISTS t1. READ fs fd is t1 * &Fail_exn e)`
  >- (
    xapp>>
    simp[]>>
    metis_tac[])
  >- xsimpl>>
  qpat_x_assum`DDNNF_PARSING_PLACE_TYPE (At s _) _`
    (strip_assume_tac o SRULE [DDNNF_PARSING_PLACE_TYPE_def])>>
  xmatch>>
  xlet`POSTv v. READ fs fd is t1 * &BOOL (proof_mark_ok s j) v`
  >- (
    xapp>>
    xsimpl>>
    rpt (first_assum (irule_at Any))>>
    simp[proof_mark_ok_pre])>>
  reverse xif
  >- (
    xlet_autop>>
    xraise>>
    xsimpl>>
    simp[Fail_exn_def]>>
    irule_at Any SEP_IMP_REFL_gc)>>
  xlet_autop>>
  xlet`POSTv plv1. READ fs fd is t1 *
    &DDNNF_PARSING_PLACE_TYPE (At s (j + 8)) plv1`
  >- (
    xcon>>
    xsimpl>>
    simp[DDNNF_PARSING_PLACE_TYPE_def])>>
  xlet`POSTve
    (λv. SEP_EXISTS x2 s2 j2 t2.
      READ fs fd is t2 *
      &(PAIR_TYPE NUM DDNNF_PARSING_PLACE_TYPE (x2,At s2 j2) v ∧
        j2 ≤ strlen s2))
    (λe. SEP_EXISTS t2. READ fs fd is t2 * &Fail_exn e)`
  >- (
    xapp>>
    simp[]>>
    metis_tac[])
  >- xsimpl>>
  qpat_x_assum`PAIR_TYPE _ _ (x2,_) _`
    (strip_assume_tac o SRULE [PAIR_TYPE_def])>>
  xmatch>>
  xlet`POSTve
    (λv. SEP_EXISTS x3 s3 j3 t3.
      READ fs fd is t3 *
      &(PAIR_TYPE NUM DDNNF_PARSING_PLACE_TYPE (x3,At s3 j3) v ∧
        j3 ≤ strlen s3))
    (λe. SEP_EXISTS t3. READ fs fd is t3 * &Fail_exn e)`
  >- (
    xapp>>
    simp[]>>
    metis_tac[])
  >- xsimpl>>
  qpat_x_assum`PAIR_TYPE _ _ (x3,_) _`
    (strip_assume_tac o SRULE [PAIR_TYPE_def])>>
  xmatch>>
  xlet_autop>>
  reverse xif
  >- (
    xlet_autop>>
    xraise>>
    xsimpl>>
    simp[Fail_exn_def]>>
    irule_at Any SEP_IMP_REFL_gc)>>
  xvar>>
  xsimpl>>
  rpt (first_assum (irule_at Any))>>
  irule_at Any SEP_IMP_REFL_gc
QED
