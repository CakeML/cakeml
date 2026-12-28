(*
  Reading circuit files in the BDNNF format one node at a time
*)
Theory ddnnf_parsing
Ancestors
  misc option mlstring mlint cnf ddnnf ddnnf_check
Libs
  preamble monadsyntax

val _ = numLib.temp_prefer_num ();
val _ = temp_enable_monadsyntax ();
val _ = temp_enable_monad "option";

(***
  The circuits that files hold
 ***)

Theorem node_ok_over:
  node_ok nv i nd ⇔ EVERY (λc. c < i) (children nd) ∧ node_over nv nd
Proof
  `∀v. is_var nv v ⇔ v ≠ 0 ∧ v ≤ nv` by simp[is_var_def]>>
  Cases_on`nd`>>
  simp[node_ok_def,node_over_thm,lits_ok_def,EVERY_MEM,MEM_MAP,FORALL_PROD,
    EXISTS_PROD]>>
  metis_tac[]
QED

Theorem nodes_ok_over:
  ∀ns. nodes_ok nv ns ⇔ dag_ok ns ∧ EVERY (node_over nv o SND) ns
Proof
  Induct>>
  simp[FORALL_PROD,nodes_ok_def,dag_ok_def,node_ok_over]>>
  metis_tac[]
QED

Theorem parse_bdnnf_nodes_ok:
  parse_bdnnf cs = SOME b ⇒
  nodes_ok b.nvars (bdnnf_dag b) ∧ b.root < LENGTH (bdnnf_dag b)
Proof
  strip_tac>>
  drule parse_bdnnf_ok>>
  simp[nodes_ok_over,bdnnf_dag_def,node_over_thm]
QED

(***
  Decoding nodes at position j of a string with a part of the file. The end of
  something is the position after it, or 0 if it is malformed or cut off.
 ***)

(* The child of node self that is given by the number r *)
Definition child_def:
  child self r = if r < 2 then r else self + 1 - r:num
End

(* The end of k children of node self, or 0 if one of them is out of range *)
Definition refs_end_def:
  refs_end self k s j =
  if k = 0n then j
  else
    let e = num_end s j in
    if e ≠ 0 ∧ num_at s j < self then refs_end self (k - 1) s e else 0
End

(* The k children that refs_end finds the end of. TMC *)
Definition refs_at_def:
  refs_at self k s j =
  if k = 0n then []
  else
    let r = child self (num_at s j) in
      r :: refs_at self (k - 1) s (num_end s j)
End

(* Few enough variables for the arithmetic on small numbers below *)
Definition small_vars_def:
  small_vars nv ⇔ nv < 268435456n
End

(* The end of k increasing numbers from m on, which must be in lo..hi *)
Definition gaps_end_def:
  gaps_end lo hi k m s j =
  if k = 0n then j
  else if has_byte s j then
    let c = byte_at s j in
    if one_byte c then
      let x = smallnum_add m c in
      if smallnum_le lo x ∧ smallnum_le x hi then
        gaps_end lo hi (smallnum_sub k 1) (smallnum_add x 1) s (next_pos s j)
      else 0
    else
      let e = num_end s j in
      let x = m + num_at s j in
      if e ≠ 0 ∧ lo ≤ x ∧ x ≤ hi then
        gaps_end lo hi (smallnum_sub k 1) (smallnum_add x 1) s e
      else 0
  else 0
Termination
  WF_REL_TAC`measure (λ(lo,hi,k,m,s,j). k)`>>
  simp[smallnum_sub_def]
End

(* code_lit for a small number *)
Definition small_lit_def:
  small_lit c = if is_odd c then Neg (half c) else Pos (half c)
End

(* The k literals whose codes gaps_end finds the end of. TMC *)
Definition lits_from_def:
  lits_from k m s j =
  if k = 0n then []
  else if has_byte s j then
    let c = byte_at s j in
    if one_byte c then
      let x = smallnum_add m c in
      let l = small_lit x in
      l ::
        lits_from (smallnum_sub k 1) (smallnum_add x 1) s (next_pos s j)
    else
      let x = m + num_at s j in
      let l = small_lit x in
      l ::
        lits_from (smallnum_sub k 1) (smallnum_add x 1) s (num_end s j)
  else []
Termination
  WF_REL_TAC`measure (λ(k,m,s,j). k)`>>
  simp[smallnum_sub_def]
End

(* The k variables that gaps_end finds the end of. TMC *)
Definition vars_from_def:
  vars_from k m s j =
  if k = 0n then []
  else
    let v = m + num_at s j in
      v :: vars_from (k - 1) (v + 1) s (num_end s j)
End

(* The end of a list of increasing numbers in lo..hi, after its length. There
  are at most hi of them if lo is not 0. *)
Definition list_end_def:
  list_end lo hi s j =
  let i = num_end s j in
  if i = 0 then 0n
  else
    let k = num_at s j in
    if k ≤ hi then gaps_end lo hi k 0 s i else 0
End

Definition lits_end_def:
  lits_end nv s j = list_end 2 (smallnum_add (smallnum_add nv nv) 1) s j
End

Definition lits_at_def:
  lits_at s j = lits_from (num_at s j) 0 s (num_end s j)
End

Definition vars_end_def:
  vars_end nv s j = list_end 1 nv s j
End

Definition vars_at_def:
  vars_at s j = vars_from (num_at s j) 0 s (num_end s j)
End

(* k arcs of node self, after those in acc *)
Definition get_arcs_def:
  get_arcs nv self k acc s j =
  if k = 0n then (REVERSE acc,j)
  else
    let i = lits_end nv s j in
    if i = 0 then ([],0)
    else
      let e = num_end s i in
      if e = 0 then ([],0)
      else
        let r = num_at s i in
        if r < self then
          get_arcs nv self (k - 1) ((lits_at s j,child self r)::acc) s e
        else ([],0)
End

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

(* An And of k children of node self from position j on *)
Definition get_and_def:
  get_and nv self units frees k s j =
  let i = refs_end self k s j in
  if i = 0 then (Or [],0)
  else
    let u = if units then lits_end nv s i else i in
    if u = 0 then (Or [],0)
    else
      let e = if frees then vars_end nv s u else u in
      if e = 0 then (Or [],0)
      else
        (And (refs_at self k s j) (if units then lits_at s i else [])
           (if frees then vars_at s u else []),e)
End

(* Node self *)
Definition get_node_def:
  get_node nv self s j =
  if has_byte s j then
    let tag = byte_at s j in
    let j = next_pos s j in
    let e = num_end s j in
    if e = 0 then (Or [],0)
    else
      let k = num_at s j in
      if tag = 1 then
        case get_arcs nv self k [] s e of (arcs,j) => (Or arcs,j)
      else if and_tag tag then
        get_and nv self (units_tag tag) (frees_tag tag) k s e
      else (Or [],0)
  else (Or [],0)
End

(*** Frames. The strings are long enough for the integers. ***)

(* The integer of k bytes at position j *)
Definition uint_at_def:
  uint_at k s j =
  if k = 0n then 0n
  else byte_at s j + 256 * uint_at (k - 1) s (j + 1)
End

(* The head of a frame: its kind, its number of nodes, its payload's length *)
Definition head_at_def:
  head_at s j = (uint_at 1 s j,uint_at 4 s (j + 4),uint_at 4 s (j + 8))
End

(* Is it a head without compression? *)
Definition head_ok_def:
  head_ok s j ⇔ uint_at 1 s (j + 1) = 0 ∧ uint_at 2 s (j + 2) = 0
End

(* The root, below self, in a footer with a payload of length len *)
Definition footer_at_def:
  footer_at self len s j =
  let i = skip_nums 3 s j in
  if i = 0 then NONE
  else
    let e = num_end s i in
    let root = num_at s i in
    if e ≠ 0 ∧ e ≤ j + len ∧ root < self then SOME root else NONE
End

(* The end mark, in a trailer at position j *)
Definition trailer_ok_def:
  trailer_ok s j ⇔ substring s (j + 8) 8 = «BDNNFEND»
End

(* Is the start mark of a BDNNF file at position j? *)
Definition start_ok_def:
  start_ok s j ⇔ substring s j 8 = implode (CHR 0x89 :: "BDNNF\r\n")
End

(* The number of variables, in a header with a payload of length len *)
Definition header_at_def:
  header_at len s j =
  let e = num_end s j in
  if e ≠ 0 ∧ e ≤ j + len then SOME (num_at s j) else NONE
End

(*** What is read this way is what the specification reads ***)

(* The input from position j of the string s on, when t comes after s *)
Definition input_def:
  input s j t = DROP j (explode s) ++ t
End

(* The part of it that ends at position stop of s *)
Definition part_def:
  part stop s j t = TAKE (stop - j) (input s j t)
End

Theorem LENGTH_input[simp]:
  LENGTH (input s j t) = strlen s - j + LENGTH t
Proof
  simp[input_def]
QED

Theorem input_next:
  j < strlen s ⇒ input s j t = EL j (explode s) :: input s (j + 1) t
Proof
  Cases_on`s`>>
  simp[input_def,DROP_CONS_EL,ADD1]
QED

Theorem part_next:
  j < strlen s ∧ j < stop ⇒
  part stop s j t = EL j (explode s) :: part stop s (j + 1) t
Proof
  rw[part_def,input_next]>>
  `stop - j = SUC (stop - (j + 1))` by simp[]>>
  simp[]
QED

Theorem part_stop[simp]:
  part stop s stop t = []
Proof
  simp[part_def]
QED

Theorem ORD_byte:
  j < strlen s ⇒ ORD (EL j (explode s)) = byte_at s j
Proof
  Cases_on`s`>>
  simp[byte_at_def,strsub_unsafe_def]
QED

Theorem rd_big_varint:
  ∀p n s j h e.
    rd_big p n s j = (h,e) ∧ e ≠ 0 ⇒
    num_end s j = e ∧
    ∃v. h = n + p * v ∧
      ∀stop t. e ≤ stop ⇒
        rd_varint (part stop s j t) = SOME (v,part stop s e t)
Proof
  recInduct rd_big_ind>>
  rpt gen_tac>>
  strip_tac>>
  rpt gen_tac>>
  simp[Once rd_big_def,Once num_end_def]>>
  reverse IF_CASES_TAC
  >- simp[]>>
  imp_res_tac has_byte_next>>
  `byte_at s j < 256` by simp[byte_at_lt]>>
  IF_CASES_TAC>>
  strip_tac>>
  fs[one_byte_def,smallnum_lt_def]
  >- (
    qexists_tac`byte_at s j`>>
    rw[]>>
    simp[part_next,rd_varint_def,ORD_byte])>>
  qpat_x_assum`next_pos _ _ = _` SUBST_ALL_TAC>>
  first_x_assum drule_all>>
  imp_res_tac rd_big_range>>
  strip_tac>>
  simp[]>>
  qexists_tac`byte_at s j - 128 + 128 * v`>>
  simp[LEFT_ADD_DISTRIB]>>
  rpt strip_tac>>
  simp[Once part_next]>>
  simp[Once rd_varint_def,ORD_byte]
QED

Theorem rd_varint_at:
  num_end s j ≠ 0 ∧ num_end s j ≤ stop ⇒
  rd_varint (part stop s j t) =
    SOME (num_at s j,part stop s (num_end s j) t)
Proof
  strip_tac>>
  Cases_on`rd_big 1 0 s j`>>
  rename1`_ = (h,e)`>>
  `e = num_end s j` by metis_tac[rd_big_end,SND]>>
  `num_at s j = h` by simp[num_at_def,num_loop_big]>>
  drule rd_big_varint>>
  simp[]>>
  strip_tac>>
  simp[]
QED

(* The children of node self *)
Theorem refs_end_list:
  ∀k j.
    refs_end self k s j ≠ 0 ⇒
    j ≤ refs_end self k s j ∧
    (j ≤ strlen s ⇒ refs_end self k s j ≤ strlen s) ∧
    ∀stop t. refs_end self k s j ≤ stop ⇒
      rd_list (rd_ref self) k (part stop s j t) =
        SOME (refs_at self k s j,part stop s (refs_end self k s j) t)
Proof
  Induct>>
  ONCE_REWRITE_TAC[refs_end_def,refs_at_def]>>
  simp[rd_list_def]>>
  rpt gen_tac>>
  IF_CASES_TAC>>
  simp[]>>
  strip_tac>>
  fs[]>>
  imp_res_tac num_end_has_byte>>
  `j < num_end s j ∧ num_end s j ≤ strlen s` by
    metis_tac[num_end_range]>>
  first_x_assum drule>>
  rw[]>>
  gvs[rd_ref_def,rd_varint_at,child_def]
QED

(* One step of the loops over increasing numbers *)
Theorem gaps_end_SUC:
  gaps_end lo hi (SUC k) m s j =
  let x = m + num_at s j in
  if num_end s j ≠ 0 ∧ lo ≤ x ∧ x ≤ hi then
    gaps_end lo hi k (x + 1) s (num_end s j)
  else 0
Proof
  simp[Once gaps_end_def]>>
  reverse (Cases_on`has_byte s j`)
  >- (
    `num_end s j = 0` by metis_tac[num_end_has_byte]>>
    simp[])>>
  Cases_on`one_byte (byte_at s j)`>>
  simp[one_byte_num,smallnum_add_def,smallnum_sub_def,smallnum_le_def]>>
  imp_res_tac has_byte_next>>
  simp[]
QED

Theorem small_lit_eq:
  small_lit c = code_lit c
Proof
  rw[small_lit_def,code_lit_def,half_eq,is_odd_eq]>>
  gvs[EVEN_MOD2]
QED

Theorem lits_from_SUC:
  num_end s j ≠ 0 ⇒
  lits_from (SUC k) m s j =
    code_lit (m + num_at s j) ::
      lits_from k (m + num_at s j + 1) s (num_end s j)
Proof
  strip_tac>>
  imp_res_tac num_end_has_byte>>
  simp[Once lits_from_def]>>
  Cases_on`one_byte (byte_at s j)`>>
  simp[one_byte_num,small_lit_eq,smallnum_add_def,smallnum_sub_def]
QED

Theorem vars_from_SUC:
  num_end s j ≠ 0 ⇒
  vars_from (SUC k) m s j =
    (m + num_at s j) :: vars_from k (m + num_at s j + 1) s (num_end s j)
Proof
  strip_tac>>
  imp_res_tac num_end_has_byte>>
  simp[Once vars_from_def]
QED

(* The increasing numbers with the gaps ds *)
Theorem gaps_end_list:
  ∀k m j.
    gaps_end lo hi k m s j ≠ 0 ⇒
    j ≤ gaps_end lo hi k m s j ∧
    (j ≤ strlen s ⇒ gaps_end lo hi k m s j ≤ strlen s) ∧
    ∃ds.
      lits_from k m s j = MAP code_lit (from_gaps m ds) ∧
      vars_from k m s j = from_gaps m ds ∧
      EVERY (λx. lo ≤ x ∧ x ≤ hi) (from_gaps m ds) ∧
      ∀stop t. gaps_end lo hi k m s j ≤ stop ⇒
        rd_list rd_varint k (part stop s j t) =
          SOME (ds,part stop s (gaps_end lo hi k m s j) t)
Proof
  Induct
  >- (
    ONCE_REWRITE_TAC[gaps_end_def,lits_from_def,vars_from_def]>>
    rw[rd_list_def]>>
    qexists_tac`[]`>>
    simp[from_gaps_def])>>
  simp[gaps_end_SUC]>>
  rpt gen_tac>>
  IF_CASES_TAC>>
  simp[]>>
  strip_tac>>
  fs[]>>
  `j < num_end s j ∧ num_end s j ≤ strlen s` by
    metis_tac[num_end_range]>>
  first_x_assum drule>>
  strip_tac>>
  simp[lits_from_SUC,vars_from_SUC]>>
  qexists_tac`num_at s j::ds`>>
  gvs[rd_list_def,from_gaps_def]>>
  rpt strip_tac>>
  simp[rd_varint_at]
QED

Theorem list_end_list:
  list_end lo hi s j ≠ 0 ⇒
  j < list_end lo hi s j ∧ list_end lo hi s j ≤ strlen s ∧
  ∃xs.
    lits_at s j = MAP code_lit xs ∧ vars_at s j = xs ∧
    EVERY (λx. lo ≤ x ∧ x ≤ hi) xs ∧
    ∀stop t. list_end lo hi s j ≤ stop ⇒
      rd_increasing (part stop s j t) =
        SOME (xs,part stop s (list_end lo hi s j) t)
Proof
  simp[list_end_def]>>
  IF_CASES_TAC>>
  simp[]>>
  IF_CASES_TAC>>
  simp[]>>
  strip_tac>>
  `j < num_end s j ∧ num_end s j ≤ strlen s` by
    metis_tac[num_end_range]>>
  drule_then strip_assume_tac gaps_end_list>>
  gvs[lits_at_def,vars_at_def]>>
  rpt strip_tac>>
  simp[rd_increasing_def,rd_counted_def,rd_varint_at]
QED

Theorem lits_end_list:
  lits_end nv s j ≠ 0 ⇒
  j < lits_end nv s j ∧ lits_end nv s j ≤ strlen s ∧
  ∀stop t. lits_end nv s j ≤ stop ⇒
    rd_litlist nv (part stop s j t) =
      SOME (lits_at s j,part stop s (lits_end nv s j) t)
Proof
  simp[lits_end_def,smallnum_add_def]>>
  strip_tac>>
  drule_then strip_assume_tac list_end_list>>
  simp[rd_litlist_def]>>
  rpt strip_tac>>
  irule EVERY_MONOTONIC>>
  first_assum (irule_at Any)>>
  rw[is_var_def,code_lit_def]>>
  simp[X_LE_DIV,DIV_LE_X]
QED

Theorem vars_end_list:
  vars_end nv s j ≠ 0 ⇒
  j < vars_end nv s j ∧ vars_end nv s j ≤ strlen s ∧
  ∀stop t. vars_end nv s j ≤ stop ⇒
    rd_varlist nv (part stop s j t) =
      SOME (vars_at s j,part stop s (vars_end nv s j) t)
Proof
  simp[vars_end_def]>>
  strip_tac>>
  drule_then strip_assume_tac list_end_list>>
  simp[rd_varlist_def]>>
  rpt strip_tac>>
  irule EVERY_MONOTONIC>>
  first_assum (irule_at Any)>>
  simp[is_var_def]
QED

Theorem get_arcs_list:
  ∀k acc j xs e.
    get_arcs nv self k acc s j = (xs,e) ∧ e ≠ 0 ⇒
    j ≤ e ∧ (j ≤ strlen s ⇒ e ≤ strlen s) ∧
    ∃arcs. xs = REVERSE acc ++ arcs ∧
      ∀stop t. e ≤ stop ⇒
        rd_list (rd_arc nv self) k (part stop s j t) =
          SOME (arcs,part stop s e t)
Proof
  Induct>>
  ONCE_REWRITE_TAC[get_arcs_def]>>
  simp[rd_list_def]>>
  rpt gen_tac>>
  strip_tac>>
  gvs[AllCaseEqs()]>>
  drule_then strip_assume_tac lits_end_list>>
  qabbrev_tac`i = lits_end nv s j`>>
  `i < num_end s i ∧ num_end s i ≤ strlen s` by
    metis_tac[num_end_range]>>
  first_x_assum (drule_then drule)>>
  strip_tac>>
  gvs[]>>
  rpt strip_tac>>
  simp[rd_arc_def,rd_ref_def,rd_varint_at,child_def]
QED

Theorem rd_uint_at:
  ∀k j.
    j + k ≤ strlen s ∧ j + k ≤ stop ⇒
    rd_uint k (part stop s j t) = SOME (uint_at k s j,part stop s (j + k) t)
Proof
  Induct>>
  ONCE_REWRITE_TAC[uint_at_def]>>
  rw[rd_uint_def,part_next,ORD_byte]>>
  simp[ADD1]
QED

Theorem rd_uint_1_at:
  j < strlen s ∧ j < stop ⇒
  rd_uint 1 (part stop s j t) = SOME (byte_at s j,part stop s (j + 1) t)
Proof
  rw[]>>
  simp[rd_uint_at]>>
  simp[Once uint_at_def,Once uint_at_def]
QED

Theorem get_and_node:
  get_and nv self units frees k s j = (nd,e) ∧ e ≠ 0 ⇒
  j ≤ e ∧ (j ≤ strlen s ⇒ e ≤ strlen s) ∧
  ∀stop t. e ≤ stop ⇒
    do
      (cs,s) <- rd_list (rd_ref self) k (part stop s j t);
      (us,s) <- if units then rd_litlist nv s else SOME ([],s);
      (fs,s) <- if frees then rd_varlist nv s else SOME ([],s);
      SOME (And cs us fs,s)
    od = SOME (nd,part stop s e t)
Proof
  simp[get_and_def,AllCaseEqs()]>>
  strip_tac>>
  drule_then strip_assume_tac refs_end_list>>
  Cases_on`units`>>
  Cases_on`frees`>>
  gvs[]>>
  imp_res_tac lits_end_list>>
  imp_res_tac vars_end_list>>
  simp[]>>
  rpt strip_tac>>
  simp[lits_end_list,vars_end_list]
QED

(* Node self *)
Theorem get_node_node:
  get_node nv self s j = (nd,e) ∧ e ≠ 0 ⇒
  j < e ∧ e ≤ strlen s ∧
  ∀stop t. e ≤ stop ⇒
    rd_node nv self (part stop s j t) = SOME (nd,part stop s e t)
Proof
  simp[get_node_def,AllCaseEqs()]>>
  strip_tac>>
  gvs[]>>
  imp_res_tac has_byte_next>>
  gvs[]>>
  `j + 1 < num_end s (j + 1) ∧ num_end s (j + 1) ≤ strlen s` by
    metis_tac[num_end_range]
  >- (
    drule_then (drule_then strip_assume_tac) get_arcs_list>>
    gvs[]>>
    rpt strip_tac>>
    simp[rd_node_def,rd_uint_1_at,rd_counted_def,rd_varint_at])>>
  drule_then (drule_then strip_assume_tac) get_and_node>>
  gvs[and_tag_def,units_tag_def,frees_tag_def]>>
  rpt strip_tac>>
  simp[rd_node_def,rd_uint_1_at,rd_counted_def,rd_varint_at]
QED

Theorem input_part:
  j ≤ strlen s ⇒ input s j t = part (strlen s + LENGTH t) s j t
Proof
  simp[part_def,TAKE_LENGTH_TOO_LONG]
QED

Theorem rd_uint_input:
  j + k ≤ strlen s ⇒
  rd_uint k (input s j t) = SOME (uint_at k s j,input s (j + k) t)
Proof
  simp[input_part,rd_uint_at]
QED

Theorem DROP_input:
  j + k ≤ strlen s ⇒ DROP k (input s j t) = input s (j + k) t
Proof
  simp[input_def,DROP_APPEND1,DROP_DROP]
QED

Theorem rd_skip_input:
  j + k ≤ strlen s ⇒ rd_skip k (input s j t) = SOME (input s (j + k) t)
Proof
  simp[rd_skip_def,DROP_input]
QED

Theorem rd_chars_input:
  j + k ≤ strlen s ⇒
  rd_chars k (input s j t) = SOME (part (j + k) s j t,input s (j + k) t)
Proof
  simp[rd_chars_def,DROP_input,part_def]
QED

Theorem part_substring:
  j + k ≤ strlen s ⇒ part (j + k) s j t = explode (substring s j k)
Proof
  Cases_on`s`>>
  simp[part_def,input_def,substring_def,SEG_TAKE_DROP,TAKE_APPEND]
QED

Theorem skip_nums_part:
  ∀k j.
    skip_nums k s j ≠ 0 ⇒
    j ≤ skip_nums k s j ∧
    ∀stop t. skip_nums k s j ≤ stop ⇒
      ∃xs. rd_list rd_varint k (part stop s j t) =
        SOME (xs,part stop s (skip_nums k s j) t)
Proof
  Induct
  >- (
    ONCE_REWRITE_TAC[skip_nums_def]>>
    simp[rd_list_def])>>
  simp[skip_nums_SUC,rd_list_def]>>
  rpt gen_tac>>
  IF_CASES_TAC>>
  simp[]>>
  strip_tac>>
  `j < num_end s j` by metis_tac[num_end_range]>>
  first_x_assum drule>>
  strip_tac>>
  simp[]>>
  rpt strip_tac>>
  first_x_assum drule>>
  disch_then (qspec_then `t` strip_assume_tac)>>
  simp[rd_varint_at]
QED

Theorem footer_at_footer:
  footer_at self len s j = SOME root ⇒
  root < self ∧ rd_footer (part (j + len) s j t) = SOME root
Proof
  simp[footer_at_def,AllCaseEqs()]>>
  strip_tac>>
  qabbrev_tac`i = skip_nums 3 s j`>>
  `i < num_end s i` by metis_tac[num_end_range]>>
  qspecl_then [`3`,`j`] mp_tac skip_nums_part>>
  simp[]>>
  strip_tac>>
  first_x_assum (qspecl_then [`j + len`,`t`] mp_tac)>>
  simp[]>>
  strip_tac>>
  pop_assum mp_tac>>
  simp[EVAL ``rd_list f 3 s``]>>
  strip_tac>>
  rpt (pairarg_tac>>gvs[])>>
  simp[rd_footer_def,rd_varint_at]
QED

(***
  Reading one node at a time
 ***)

(* Position j of the string s, which holds the current part of the file *)
Datatype:
  place = At mlstring num
End

(* A frame with a payload of length len that ends at stop, maybe beyond s *)
Datatype:
  frame = Frame mlstring num num
  (* s stop len *)
End

(* Node self is at position j of the frame, and left more nodes follow it *)
Datatype:
  rdpos = Rdpos num num num frame
  (* self left j fr *)
End

(* What comes next: a node; a delete frame before node self, with its payload at
  pl; or the end of the file, where all nodes are below top *)
Datatype:
  rdnext = More rdpos | Dels num place num | Done num num
  (* Dels self pl len, Done root top *)
End

(*** What a position means for the file as a whole ***)

(* The circuit, when s comes after the nodes ns *)
Definition rd_rest_def:
  rd_rest nv ns s =
    do
      (ns,root) <- rd_frames nv ns s;
      SOME <| nvars := nv; nodes := ns; root := root |>
    od
End

(* The same when s comes after a frame's payload of length len *)
Definition rd_close_def:
  rd_close nv len ns s =
    do
      (again,s) <- rd_uint 4 s;
      assert (again = len);
      rd_rest nv ns s
    od
End

(* nxt comes after the nodes ns in the file cs, and t is still unread *)
Definition rd_at_def:
  (rd_at nv cs ns (Done root top) t ⇔
    top = LENGTH ns + 2 ∧
    parse_bdnnf cs = SOME <| nvars := nv; nodes := ns; root := root |>) ∧
  (rd_at nv cs ns (More (Rdpos self left j (Frame s stop len))) t ⇔
    self = LENGTH ns + 2 ∧ small_vars nv ∧ j ≤ strlen s ∧ j ≤ stop ∧
    parse_bdnnf cs =
      do
        (payload,u) <- rd_chars (stop - j) (input s j t);
        (ns,rest) <- rd_nodes nv (SUC left) ns payload;
        assert (rest = []);
        rd_close nv len ns u
      od) ∧
  (rd_at nv cs ns (Dels self (At s j) len) t ⇔
    self = LENGTH ns + 2 ∧ small_vars nv ∧ j ≤ strlen s ∧
    parse_bdnnf cs =
      do
        u <- rd_skip len (input s j t);
        rd_close nv len ns u
      od)
End

(* Bounds the number of steps that are left *)
Definition rd_left_def:
  (rd_left (Done root top) t = 0) ∧
  (rd_left (More (Rdpos self left j (Frame s stop len))) t =
    1 + LENGTH (input s j t)) ∧
  (rd_left (Dels self (At s j) len) t = 1 + LENGTH (input s j t))
End

(*** Steps from one position to the next ***)

Theorem rd_header_at:
  start_ok s j ∧ j + 16 ≤ strlen s ∧ uint_at 4 s (j + 8) = 2 ∧
  input s1 j1 t1 = input s (j + 16) t ∧
  j1 + uint_at 4 s (j + 12) ≤ strlen s1 ∧
  header_at (uint_at 4 s (j + 12)) s1 j1 = SOME nv ⇒
  parse_bdnnf (input s j t) =
    rd_rest nv [] (input s1 (j1 + uint_at 4 s (j + 12)) t1)
Proof
  rw[start_ok_def,header_at_def]>>
  simp[parse_bdnnf_def,rd_header_def,rd_chars_input,part_substring,
    rd_uint_input]>>
  qpat_x_assum`input s1 _ _ = _` (SUBST_ALL_TAC o SYM)>>
  simp[rd_chars_input,rd_varint_at,rd_rest_def]
QED

Theorem rd_chars_skip:
  OPTION_BIND (rd_chars k s) (λ(payload,u). f u) = OPTION_BIND (rd_skip k s) f
Proof
  rw[rd_chars_def,rd_skip_def]
QED

Theorem rd_skip_LENGTH:
  rd_skip k s = SOME s' ⇒ LENGTH s = k + LENGTH s'
Proof
  rw[rd_skip_def]>>
  simp[]
QED

(* The frame at position j *)
Theorem rd_rest_head:
  j + 20 ≤ strlen s ∧ head_ok s j ∧ head_at s j = (kind,n,len) ⇒
  rd_rest nv ns (input s j t) =
    do
      (payload,u) <- rd_chars len (input s (j + 20) t);
      if kind = 1 then
        do
          (ns,rest) <- rd_nodes nv n ns payload;
          assert (rest = []);
          rd_close nv len ns u
        od
      else if kind = 2 then
        do
          (again,u) <- rd_uint 4 u;
          root <- rd_footer payload;
          assert (again = len ∧ root < LENGTH ns + 2 ∧ is_trailer u);
          SOME <| nvars := nv; nodes := ns; root := root |>
        od
      else if kind = 3 ∨ kind = 4 then rd_close nv len ns u
      else NONE
    od
Proof
  rw[head_ok_def,head_at_def]>>
  rewrite_tac[rd_rest_def]>>
  ONCE_REWRITE_TAC[rd_frames_def]>>
  simp[rd_frame_def,rd_uint_input,rd_skip_input,rd_close_def,rd_rest_def]>>
  Cases_on`rd_chars (uint_at 4 s (j + 8)) (input s (j + 20) t)`>>
  simp[]>>
  rename1`_ = SOME x`>>
  namedCases_on`x` ["payload u"]>>
  simp[]>>
  Cases_on`rd_uint 4 u`>>
  simp[]
  >- (
    rw[]>>
    Cases_on`rd_nodes nv (uint_at 4 s (j + 4)) ns payload`>>
    simp[]>>
    pairarg_tac>>
    simp[])>>
  rename1`rd_uint 4 u = SOME x`>>
  namedCases_on`x` ["again w"]>>
  reverse (Cases_on`again = uint_at 4 s (j + 8)`)
  >- (
    Cases_on`rd_nodes nv (uint_at 4 s (j + 4)) ns payload`>>
    Cases_on`rd_footer payload`>>
    rw[]>>
    pairarg_tac>>
    simp[])>>
  simp[]>>
  Cases_on`uint_at 1 s j = 1`
  >- (
    simp[]>>
    Cases_on`rd_nodes nv (uint_at 4 s (j + 4)) ns payload`>>
    simp[]>>
    pairarg_tac>>
    simp[]>>
    Cases_on`rest = ""`>>
    simp[])>>
  Cases_on`uint_at 1 s j = 2`
  >- (
    simp[]>>
    Cases_on`rd_footer payload`>>
    simp[]>>
    rename1`root < LENGTH ns + 2`>>
    Cases_on`root < LENGTH ns + 2 ∧ is_trailer w`>>
    gvs[])>>
  rw[]
QED

Theorem trailer_ok_input:
  trailer_ok s j ∧ strlen s = j + 16 ⇒ is_trailer (input s j "")
Proof
  rw[trailer_ok_def,is_trailer_def]>>
  simp[rd_skip_input]>>
  `part (j + 8 + 8) s (j + 8) "" = "BDNNFEND"` by simp[part_substring]>>
  pop_assum mp_tac>>
  simp[part_def,TAKE_LENGTH_TOO_LONG]
QED

Theorem rd_at_last:
  rd_at nv cs ns (More (Rdpos self 0 j (Frame s stop len))) t ∧
  get_node nv self s j = (nd,stop) ∧ stop ≠ 0 ∧
  rd_uint 4 (input s stop t) = SOME (len,u) ⇒
  parse_bdnnf cs = rd_rest nv ((self,nd)::ns) u
Proof
  rw[rd_at_def]>>
  drule_then (drule_then strip_assume_tac) get_node_node>>
  simp[rd_chars_input,rd_close_def]>>
  rewrite_tac[ONE,rd_nodes_def]>>
  simp[LET_THM]
QED

Theorem rd_at_next:
  rd_at nv cs ns (More (Rdpos self left j (Frame s stop len))) t ∧
  get_node nv self s j = (nd,e) ∧ e ≠ 0 ∧ e ≤ stop ∧ left ≠ 0 ⇒
  rd_at nv cs ((self,nd)::ns)
    (More (Rdpos (self + 1) (left - 1) e (Frame s stop len))) t
Proof
  rw[rd_at_def]>>
  drule_then (drule_then strip_assume_tac) get_node_node>>
  `rd_nodes nv (SUC left) ns (part stop s j t) =
    rd_nodes nv left ((LENGTH ns + 2,nd)::ns) (part stop s e t)` by
    simp[rd_nodes_def]>>
  `DROP (stop - j) (input s j t) = DROP (stop - e) (input s e t)` by (
    `input s e t = DROP (e - j) (input s j t)` by simp[DROP_input]>>
    simp[DROP_DROP_T])>>
  `SUC (left - 1) = left` by simp[]>>
  simp[rd_chars_def,GSYM part_def]>>
  rw[]
QED

Theorem get_node_ok:
  get_node nv self s j = (nd,e) ∧ e ≠ 0 ⇒ node_ok nv self nd
Proof
  strip_tac>>
  drule_all get_node_node>>
  strip_tac>>
  first_x_assum (qspecl_then [`e`,`""`] mp_tac)>>
  simp[]>>
  strip_tac>>
  drule rd_node_ok>>
  simp[node_ok_over]
QED

(* The nodes read so far are the first ones of the file *)
Theorem rd_nodes_append:
  ∀n ns s ns' s'.
  rd_nodes nv n ns s = SOME (ns',s') ⇒ ∃l. ns' = l ++ ns
Proof
  Induct>>
  rw[rd_nodes_def]>>
  rpt (pairarg_tac>>gvs[])>>
  res_tac>>
  simp[]
QED

Theorem rd_frames_append:
  ∀nv ns s ns' root.
  rd_frames nv ns s = SOME (ns',root) ⇒ ∃l. ns' = l ++ ns
Proof
  recInduct rd_frames_ind>>
  rpt gen_tac>>
  strip_tac>>
  rpt gen_tac>>
  strip_tac>>
  qpat_x_assum`rd_frames _ _ _ = _`
    (strip_assume_tac o SRULE [Once rd_frames_def])>>
  pairarg_tac>>
  gvs[AllCaseEqs()]>>
  rpt (pairarg_tac>>gvs[])>>
  imp_res_tac rd_nodes_append>>
  gvs[]
QED

Theorem rd_at_nodes:
  rd_at nv cs ns nxt t ∧ parse_bdnnf cs = SOME b ⇒
  b.nvars = nv ∧ ∃l. b.nodes = l ++ ns
Proof
  namedCases_on`nxt` ["rp","self pl len","root top"]
  >- (
    namedCases_on`rp` ["self left j fr"]>>
    namedCases_on`fr` ["s stop len"]>>
    simp[rd_at_def,rd_close_def,rd_rest_def]>>
    strip_tac>>
    gvs[]>>
    rpt (pairarg_tac>>gvs[])>>
    imp_res_tac rd_nodes_append>>
    imp_res_tac rd_frames_append>>
    simp[])
  >- (
    namedCases_on`pl` ["s j"]>>
    simp[rd_at_def,rd_close_def,rd_rest_def]>>
    strip_tac>>
    gvs[]>>
    rpt (pairarg_tac>>gvs[])>>
    imp_res_tac rd_frames_append>>
    simp[])>>
  rw[rd_at_def]>>
  gvs[]
QED
