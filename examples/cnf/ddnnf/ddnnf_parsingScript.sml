(*
  Parsing of circuit files in the BDNNF format, version 2: what a file means
  as a d-DNNF circuit, and reading it one node at a time
*)
Theory ddnnf_parsing
Ancestors
  misc option mlstring cnf ddnnf ddnnf_check
Libs
  preamble monadsyntax

val _ = numLib.temp_prefer_num ();
val _ = temp_enable_monadsyntax ();
val _ = temp_enable_monad "option";

(* What a file holds. Variables are 1..nvars. Stored nodes have ids 2, 3, ...
  in file order; ids 0 and 1 are the constants false and true. The
  properties a file claims are among the pairs of the footer. The definitions
  that a file may give for some of its variables are left out. *)
Datatype:
  bdnnf = <|
    nvars : num;
    header_meta : (string # string) list;
    nodes : (num # num node) list;      (* stored nodes, most recent first *)
    root : num;
    footer_meta : (string # string) list |>
End

(* The circuit of a file, with the constants as nodes 0 and 1 *)
Definition bdnnf_dag_def:
  bdnnf_dag b = b.nodes ++ [(1, And [] [] []); (0, Or [])]
End

(***
  Numbers and strings. An input is a position in the file and the
  characters from there on.
 ***)

Definition rd_byte_def:
  (rd_byte (i:num,[]) = NONE) ∧
  (rd_byte (i,c::cs) = SOME (ORD c, (i+1,cs)))
End

(* An unsigned little-endian integer of k bytes *)
Definition rd_uint_def:
  (rd_uint 0 s = SOME (0n,s)) ∧
  (rd_uint (SUC k) s =
    do
      (b,s) <- rd_byte s;
      (n,s) <- rd_uint k s;
      SOME (b + 256 * n, s)
    od)
End

(* An unsigned LEB128 integer of at most k bytes: 7 bits per byte, least
  significant group first, the high bit set on all but the last byte *)
Definition rd_leb128_def:
  (rd_leb128 0 s = NONE) ∧
  (rd_leb128 (SUC k) s =
    do
      (b,s) <- rd_byte s;
      if b < 128 then SOME (b,s)
      else
        do
          (n,s) <- rd_leb128 k s;
          SOME (b - 128 + 128 * n, s)
        od
    od)
End

(* A varint is an LEB128 integer of at most 10 bytes, below 2^64; the
  encoding need not be the shortest *)
Definition rd_varint_def:
  rd_varint s =
    do
      (n,s) <- rd_leb128 10 s;
      assert (n < 2 ** 64);
      SOME (n,s)
    od
End

(* n items, each read by f *)
Definition rd_list_def:
  (rd_list f 0 s = SOME ([],s)) ∧
  (rd_list f (SUC n) s =
    do
      (x,s) <- f s;
      (xs,s) <- rd_list f n s;
      SOME (x::xs, s)
    od)
End

(* A varint n, then n items, each read by f *)
Definition rd_counted_def:
  rd_counted f s =
    do
      (n,s) <- rd_varint s;
      rd_list f n s
    od
End

Definition rd_pair_def:
  rd_pair f s =
    do
      (x,s) <- f s;
      (y,s) <- f s;
      SOME ((x,y),s)
    od
End

Definition rd_str_def:
  rd_str s =
    do
      (bs,s) <- rd_counted rd_byte s;
      SOME (MAP CHR bs, s)
    od
End

(* Pairs of a key and a value *)
Definition rd_meta_def:
  rd_meta s = rd_counted (rd_pair rd_str) s
End

(***
  Nodes
 ***)

(* Strictly increasing numbers: the first is written as is, each later one
  as its difference to the one before, minus 1. The next number is at least
  m. *)
Definition undiff_def:
  (undiff m [] = []) ∧
  (undiff m (d::ds) = (m + d)::undiff (m + d + 1) ds)
End

Definition rd_incrs_def:
  rd_incrs s =
    do
      (ds,s) <- rd_counted rd_varint s;
      SOME (undiff 0 ds, s)
    od
End

(* The code of a literal is 2v for v and 2v + 1 for ¬v *)
Definition code_lit_def:
  code_lit c = if EVEN c then Pos (c DIV 2) else Neg (c DIV 2)
End

Definition is_var_def:
  is_var nv v ⇔ 1 ≤ v ∧ v ≤ nv:num
End

Definition rd_lits_def:
  rd_lits nv s =
    do
      (cs,s) <- rd_incrs s;
      assert (EVERY (λc. is_var nv (c DIV 2)) cs);
      SOME (MAP code_lit cs, s)
    od
End

Definition rd_vars_def:
  rd_vars nv s =
    do
      (vs,s) <- rd_incrs s;
      assert (EVERY (is_var nv) vs);
      SOME (vs,s)
    od
End

(* A child of node self: 0 and 1 are the constants, and r ≥ 2 is the node
  self - r + 1, which must be a stored node before self *)
Definition rd_ref_def:
  rd_ref self s =
    do
      (r,s) <- rd_varint s;
      if r < 2 then SOME (r,s)
      else
        do
          assert (r < self);
          SOME (self + 1 - r, s)
        od
    od
End

Definition rd_arc_def:
  rd_arc nv self s =
    do
      (ls,s) <- rd_lits nv s;
      (c,s) <- rd_ref self s;
      SOME ((ls,c),s)
    od
End

(* Node self. Its tag holds the kind in bits 0-1, 0 for And and 1 for Or. For
  an And, bit 2 says that it has units and bit 3 that it has free variables.
  All other bits are 0. *)
Definition rd_node_def:
  rd_node nv self s =
    do
      (tag,s) <- rd_byte s;
      if tag = 1 then
        do
          (arcs,s) <- rd_counted (rd_arc nv self) s;
          SOME (Or arcs, s)
        od
      else
        do
          assert (tag ∈ {0; 4; 8; 12});
          (cs,s) <- rd_counted (rd_ref self) s;
          (us,s) <- if tag ∈ {4; 12} then rd_lits nv s else SOME ([],s);
          (fs,s) <- if tag ∈ {8; 12} then rd_vars nv s else SOME ([],s);
          SOME (And cs us fs, s)
        od
    od
End

(* n nodes, the first being node self; ns are the nodes before it *)
Definition rd_nodes_def:
  (rd_nodes nv self 0 ns s = SOME (ns,s)) ∧
  (rd_nodes nv self (SUC n) ns s =
    do
      (nd,s) <- rd_node nv self s;
      rd_nodes nv (self + 1) n ((self,nd)::ns) s
    od)
End

(***
  Frames
 ***)

(* The head of a frame: its kind, its number of nodes and the length of its
  payload. The payload must be stored uncompressed. The checksum is not
  looked at. *)
Definition rd_head_def:
  rd_head s =
    do
      (kind,s) <- rd_uint 1 s;
      (codec,s) <- rd_uint 1 s;
      (reserved,s) <- rd_uint 2 s;
      (nnodes,s) <- rd_uint 4 s;
      (len,s) <- rd_uint 4 s;
      (raw_len,s) <- rd_uint 4 s;
      (crc,s) <- rd_uint 4 s;
      assert (codec = 0 ∧ reserved = 0 ∧ raw_len = len);
      SOME ((kind,nnodes,len),s)
    od
End

(* The end of a frame whose payload has length len and starts at position p:
  the payload has been read exactly, and its length is repeated *)
Definition rd_tail_def:
  rd_tail p len s =
    do
      assert (FST s = p + len);
      (len',s) <- rd_uint 4 s;
      assert (len' = len);
      SOME ((),s)
    od
End

(* The number of edges and of literals of a node, as the footer counts them:
  free variables count as literals *)
Definition node_edges_def:
  (node_edges (And cs us fs) = LENGTH cs) ∧
  (node_edges (Or arcs) = LENGTH arcs)
End

Definition node_lits_def:
  (node_lits (And cs us fs) = LENGTH us + LENGTH fs) ∧
  (node_lits (Or arcs) = SUM (MAP (LENGTH o FST) arcs))
End

(* The payload of the footer. It must agree with the nodes ns, with idx, the
  size and the number of nodes of every node frame, and with defs, the size of
  the definitions frame or 0 if there is none. *)
Definition rd_footer_def:
  rd_footer ns idx defs s =
    do
      (nnodes,s) <- rd_varint s;
      (nedges,s) <- rd_varint s;
      (nlits,s) <- rd_varint s;
      (root,s) <- rd_varint s;
      (idx',s) <- rd_counted (rd_pair rd_varint) s;
      (defs_size,s) <- rd_varint s;
      (meta,s) <- rd_meta s;
      assert
        (nnodes = LENGTH ns ∧
         nedges = SUM (MAP (node_edges o SND) ns) ∧
         nlits = SUM (MAP (node_lits o SND) ns) ∧
         root < LENGTH ns + 2 ∧ idx' = idx ∧ defs_size = defs);
      SOME ((root,meta),s)
    od
End

(* The last 8 characters of a file: BDNNFEND *)
Definition end_mark_def:
  end_mark = [0x42n; 0x44; 0x4E; 0x4E; 0x46; 0x45; 0x4E; 0x44]
End

(* The trailer: the position p of the footer's frame and the end mark, after
  which the file ends *)
Definition rd_trailer_def:
  rd_trailer p s =
    do
      (p',s) <- rd_uint 8 s;
      (mark,s) <- rd_list rd_byte 8 s;
      assert (p' = p ∧ mark = end_mark ∧ SND s = []);
      SOME ()
    od
End

(* The footer's frame and the trailer. The frame is at position p, and its
  head has been read. *)
Definition rd_last_def:
  rd_last ns idx defs p (kind,n,len) s =
    do
      assert (kind = 2 ∧ n = 0);
      ((root,meta),s1) <- rd_footer ns idx defs s;
      (u,s1) <- rd_tail (FST s) len s1;
      rd_trailer p s1;
      SOME (root,meta)
    od
End

(* The node frames, a definitions frame if there is one, then the footer's
  frame and the trailer. Between node frames there can be delete frames, which
  list nodes that no later node uses. They have no nodes, and idx has them too.
  What delete frames and the definitions frame say is not looked at.
  Every frame takes at least one character, so the number of characters bounds
  the number of frames. *)
Definition rd_frames_def:
  (rd_frames 0 nv ns idx s = NONE) ∧
  (rd_frames (SUC k) nv ns idx s =
    do
      ((kind,n,len),s1) <- rd_head s;
      if kind = 1 then
        do
          (ns,s2) <- rd_nodes nv (LENGTH ns + 2) n ns s1;
          (u,s2) <- rd_tail (FST s1) len s2;
          rd_frames k nv ns (idx ++ [(len + 24,n)]) s2
        od
      else if kind = 4 then
        do
          assert (n = 0);
          (bs,s2) <- rd_list rd_byte len s1;
          (u,s2) <- rd_tail (FST s1) len s2;
          rd_frames k nv ns (idx ++ [(len + 24,0)]) s2
        od
      else if kind = 3 then
        do
          (bs,s2) <- rd_list rd_byte len s1;
          (u,s2) <- rd_tail (FST s1) len s2;
          (h,s3) <- rd_head s2;
          (root,meta) <- rd_last ns idx (len + 24) (FST s2) h s3;
          SOME (ns,root,meta)
        od
      else
        do
          (root,meta) <- rd_last ns idx 0 (FST s) (kind,n,len) s1;
          SOME (ns,root,meta)
        od
    od)
End

(* The first 8 characters of a file: a byte that is no ASCII character, BDNNF,
  and a line break *)
Definition start_mark_def:
  start_mark = [0x89n; 0x42; 0x44; 0x4E; 0x4E; 0x46; 0x0D; 0x0A]
End

(* The header: the start mark, version 2, and the number of variables and
  the pairs, whose length in the file is len *)
Definition rd_header_def:
  rd_header s =
    do
      (mark,s) <- rd_list rd_byte 8 s;
      (version,s) <- rd_uint 4 s;
      (len,s) <- rd_uint 4 s;
      assert (mark = start_mark ∧ version = 2);
      (nv,s1) <- rd_varint s;
      (meta,s1) <- rd_meta s1;
      assert (FST s1 = FST s + len);
      SOME ((nv,meta),s1)
    od
End

(* The circuit of a file with the given contents *)
Definition parse_bdnnf_def:
  parse_bdnnf cs =
    do
      ((nv,hmeta),s) <- rd_header (0,cs);
      (ns,root,fmeta) <- rd_frames (LENGTH cs) nv [] [] s;
      SOME <| nvars := nv; header_meta := hmeta; nodes := ns; root := root;
              footer_meta := fmeta |>
    od
End

(***
  The circuits that files hold
 ***)

Theorem rd_list_EVERY:
  ∀n s xs s'.
  rd_list f n s = SOME (xs,s') ∧ (∀s x s'. f s = SOME (x,s') ⇒ P x) ⇒
  EVERY P xs
Proof
  Induct>>
  rw[rd_list_def,EXISTS_PROD]>>
  res_tac>>
  simp[]
QED

Theorem rd_counted_EVERY:
  rd_counted f s = SOME (xs,s') ∧ (∀s x s'. f s = SOME (x,s') ⇒ P x) ⇒
  EVERY P xs
Proof
  rw[rd_counted_def,EXISTS_PROD]>>
  metis_tac[rd_list_EVERY]
QED

Theorem rd_lits_ok:
  rd_lits nv s = SOME (ls,s') ⇒ lits_ok nv ls
Proof
  rw[rd_lits_def,EXISTS_PROD]>>
  fs[lits_ok_def,EVERY_MAP,EVERY_MEM]>>
  rw[]>>
  res_tac>>
  fs[is_var_def,code_lit_def]>>
  rw[]
QED

Theorem rd_vars_ok:
  rd_vars nv s = SOME (vs,s') ⇒ EVERY (λf. f ≠ 0 ∧ f ≤ nv) vs
Proof
  rw[rd_vars_def,EXISTS_PROD]>>
  fs[EVERY_MEM,is_var_def]>>
  strip_tac>>
  res_tac>>
  fs[]
QED

Theorem rd_ref_ok:
  rd_ref self s = SOME (c,s') ∧ 2 ≤ self ⇒ c < self
Proof
  rw[rd_ref_def,EXISTS_PROD]>>
  gvs[AllCaseEqs()]
QED

Theorem rd_refs_ok:
  rd_counted (rd_ref self) s = SOME (cs,s') ∧ 2 ≤ self ⇒
  EVERY (λc. c < self) cs
Proof
  rw[]>>
  drule_then irule rd_counted_EVERY>>
  metis_tac[rd_ref_ok]
QED

Theorem rd_arcs_ok:
  rd_counted (rd_arc nv self) s = SOME (arcs,s') ∧ 2 ≤ self ⇒
  EVERY (λ(ls,c). c < self ∧ lits_ok nv ls) arcs
Proof
  rw[]>>
  drule_then irule rd_counted_EVERY>>
  rw[rd_arc_def,EXISTS_PROD]>>
  simp[]>>
  metis_tac[rd_ref_ok,rd_lits_ok]
QED

Theorem rd_node_ok:
  rd_node nv self s = SOME (nd,s') ∧ 2 ≤ self ⇒ node_ok nv self nd
Proof
  rw[rd_node_def,EXISTS_PROD]>>
  gvs[AllCaseEqs(),EXISTS_PROD]>>
  simp[node_ok_def]>>
  imp_res_tac rd_lits_ok>>
  imp_res_tac rd_vars_ok>>
  imp_res_tac rd_refs_ok>>
  imp_res_tac rd_arcs_ok>>
  fs[lits_ok_def]
QED

Theorem rd_nodes_ok:
  ∀n self ns s ns' s'.
  rd_nodes nv self n ns s = SOME (ns',s') ∧ self = LENGTH ns + 2 ∧
  nodes_ok nv (ns ++ [(1, And [] [] []); (0, Or [])]) ⇒
  nodes_ok nv (ns' ++ [(1, And [] [] []); (0, Or [])])
Proof
  Induct>>
  rw[rd_nodes_def,EXISTS_PROD]>>
  gvs[]>>
  rename1`rd_node _ _ _ = SOME (nd,_)`>>
  drule rd_node_ok>>
  strip_tac>>
  first_x_assum (qspec_then `(LENGTH ns + 2,nd)::ns` mp_tac)>>
  gvs[nodes_ok_def,ADD1]>>
  disch_then drule>>
  simp[]
QED

Theorem rd_last_root:
  rd_last ns idx defs p h s = SOME (root,meta) ⇒ root < LENGTH ns + 2
Proof
  PairCases_on`h`>>
  rw[rd_last_def,rd_footer_def,EXISTS_PROD]>>
  gvs[]
QED

Theorem rd_frames_ok:
  ∀k ns idx s ns' root meta.
  rd_frames k nv ns idx s = SOME (ns',root,meta) ∧
  nodes_ok nv (ns ++ [(1, And [] [] []); (0, Or [])]) ⇒
  nodes_ok nv (ns' ++ [(1, And [] [] []); (0, Or [])]) ∧
  root < LENGTH ns' + 2
Proof
  Induct>>
  rw[rd_frames_def,EXISTS_PROD]>>
  gvs[AllCaseEqs(),EXISTS_PROD]>>
  imp_res_tac rd_nodes_ok>>
  imp_res_tac rd_last_root>>
  fs[]>>
  res_tac
QED

Theorem parse_bdnnf_ok:
  parse_bdnnf cs = SOME b ⇒
  nodes_ok b.nvars (bdnnf_dag b) ∧ b.root < LENGTH (bdnnf_dag b)
Proof
  rw[parse_bdnnf_def,EXISTS_PROD]>>
  drule rd_frames_ok>>
  simp[nodes_ok_def,node_ok_def,lits_ok_def,bdnnf_dag_def]
QED

(***
  Reading one node at a time
 ***)

(* A position in a file just before node self. The node is in a frame whose
  payload starts at position start and has length len, and left more nodes
  follow it in this frame. The nodes before self have edges edges and lits
  literals, and idx is the size and the number of nodes of every node frame
  and delete frame so far, the last one first. *)
Datatype:
  rdpos = Rdpos num num num num num num ((num # num) list)
  (* self left start len edges lits idx *)
End

(* What comes after a node: more nodes, a delete frame, or the end of a file
  with the root root and all nodes below top. For a delete frame the position
  is the one after its head: self is the next node, and left is 0. *)
Datatype:
  rdnext = More rdpos | Dels rdpos | Done num num
  (* Done root top *)
End

(* k literals, the first with a code of at least m *)
Definition rd_lits_from_def:
  rd_lits_from nv k m s =
    do
      (ds,s) <- rd_list rd_varint k s;
      assert (EVERY (λc. is_var nv (c DIV 2)) (undiff m ds));
      SOME (MAP code_lit (undiff m ds), s)
    od
End

(* k variables, the first at least m *)
Definition rd_vars_from_def:
  rd_vars_from nv k m s =
    do
      (vs,s) <- rd_list rd_varint k s;
      assert (EVERY (is_var nv) (undiff m vs));
      SOME (undiff m vs, s)
    od
End

Theorem rd_list_pair:
  ∀n s xs s'.
  rd_list f (2 * n) s = SOME (xs,s') ⇒
  ∃ys. rd_list (rd_pair f) n s = SOME (ys,s')
Proof
  Induct>>
  rpt gen_tac
  >- simp[rd_list_def]>>
  `2 * SUC n = SUC (SUC (2 * n))` by simp[]>>
  pop_assum SUBST_ALL_TAC>>
  PURE_REWRITE_TAC[rd_list_def]>>
  simp[rd_pair_def,EXISTS_PROD]>>
  rw[]>>
  res_tac>>
  simp[]
QED

(*** What a position means for the file as a whole ***)

(* Reads frames, for a file with the header nv and hmeta *)
Definition rd_rest_def:
  rd_rest nv hmeta k ns idx s =
    do
      (ns,root,fmeta) <- rd_frames k nv ns idx s;
      SOME <| nvars := nv; header_meta := hmeta; nodes := ns; root := root;
              footer_meta := fmeta |>
    od
End

(* s is the input before a frame of the file cs, after the nodes ns *)
Definition frame_at_def:
  frame_at nv cs ns idx s ⇔
  ∃hmeta k.
    LENGTH (SND s) ≤ k ∧
    parse_bdnnf cs = rd_rest nv hmeta k ns (REVERSE idx) s
End

(* s is the input at position nxt of the file cs, after the nodes ns *)
Definition rd_at_def:
  (rd_at nv cs ns (Done root top) s ⇔
    top = LENGTH ns + 2 ∧
    ∃hmeta fmeta.
      parse_bdnnf cs = SOME
        <| nvars := nv; header_meta := hmeta; nodes := ns; root := root;
           footer_meta := fmeta |>) ∧
  (rd_at nv cs ns (More (Rdpos self left start len edges lits idx)) s ⇔
    self = LENGTH ns + 2 ∧
    edges = SUM (MAP (node_edges o SND) ns) ∧
    lits = SUM (MAP (node_lits o SND) ns) ∧
    ∃hmeta k.
      LENGTH (SND s) ≤ k ∧
      parse_bdnnf cs =
        do
          (ns,s) <- rd_nodes nv self (SUC left) ns s;
          (u,s) <- rd_tail start len s;
          rd_rest nv hmeta k ns (REVERSE idx) s
        od) ∧
  (rd_at nv cs ns (Dels (Rdpos self left start len edges lits idx)) s ⇔
    self = LENGTH ns + 2 ∧ left = 0 ∧ start = FST s ∧
    edges = SUM (MAP (node_edges o SND) ns) ∧
    lits = SUM (MAP (node_lits o SND) ns) ∧
    ∃hmeta k.
      LENGTH (SND s) ≤ k ∧
      parse_bdnnf cs =
        do
          (bs,s) <- rd_list rd_byte len s;
          (u,s) <- rd_tail start len s;
          rd_rest nv hmeta k ns (REVERSE idx) s
        od)
End

(* A reader never goes back *)
Definition shrinks_def:
  shrinks f ⇔
  ∀s x s'. f s = SOME (x,s') ⇒ LENGTH (SND s') ≤ LENGTH (SND (s:num # string))
End

Theorem rd_byte_LENGTH:
  rd_byte s = SOME (b,s') ⇒ LENGTH (SND s) = SUC (LENGTH (SND s'))
Proof
  Cases_on`s`>>
  Cases_on`r`>>
  rw[rd_byte_def]>>
  simp[]
QED

Theorem shrinks_rd_byte:
  shrinks rd_byte
Proof
  rw[shrinks_def]>>
  drule rd_byte_LENGTH>>
  simp[]
QED

Theorem shrinks_rd_uint:
  ∀k. shrinks (rd_uint k)
Proof
  Induct>>
  fs[shrinks_def,rd_uint_def,EXISTS_PROD]>>
  rw[]>>
  imp_res_tac rd_byte_LENGTH>>
  res_tac>>
  fs[]
QED

Theorem rd_leb128_LENGTH:
  ∀k s n s'. rd_leb128 k s = SOME (n,s') ⇒ LENGTH (SND s') < LENGTH (SND s)
Proof
  Induct>>
  fs[rd_leb128_def,EXISTS_PROD]>>
  rw[]>>
  gvs[AllCaseEqs(),EXISTS_PROD]>>
  imp_res_tac rd_byte_LENGTH>>
  res_tac>>
  fs[]
QED

Theorem rd_varint_LENGTH:
  rd_varint s = SOME (n,s') ⇒ LENGTH (SND s') < LENGTH (SND s)
Proof
  rw[rd_varint_def,EXISTS_PROD]>>
  imp_res_tac rd_leb128_LENGTH
QED

Theorem shrinks_rd_varint:
  shrinks rd_varint
Proof
  rw[shrinks_def]>>
  imp_res_tac rd_varint_LENGTH>>
  simp[]
QED

Theorem shrinks_rd_list:
  shrinks f ⇒ ∀n. shrinks (rd_list f n)
Proof
  strip_tac>>
  Induct>>
  fs[shrinks_def,rd_list_def,EXISTS_PROD]>>
  rw[]>>
  res_tac>>
  fs[]
QED

Theorem shrinks_rd_counted:
  shrinks f ⇒ shrinks (rd_counted f)
Proof
  strip_tac>>
  drule shrinks_rd_list>>
  assume_tac shrinks_rd_varint>>
  fs[shrinks_def,rd_counted_def,EXISTS_PROD]>>
  rw[]>>
  res_tac>>
  fs[]
QED

Theorem shrinks_rd_pair:
  shrinks f ⇒ shrinks (rd_pair f)
Proof
  rw[shrinks_def,rd_pair_def,EXISTS_PROD]>>
  res_tac>>
  fs[]
QED

Theorem shrinks_rd_meta:
  shrinks rd_meta
Proof
  `shrinks rd_str` by (
    assume_tac (MATCH_MP shrinks_rd_counted shrinks_rd_byte)>>
    fs[shrinks_def,rd_str_def,EXISTS_PROD]>>
    rw[]>>
    res_tac)>>
  drule shrinks_rd_pair>>
  strip_tac>>
  drule shrinks_rd_counted>>
  simp[shrinks_def,rd_meta_def]
QED

Theorem shrinks_rd_lits:
  shrinks (rd_lits nv)
Proof
  assume_tac (MATCH_MP shrinks_rd_counted shrinks_rd_varint)>>
  fs[shrinks_def,rd_lits_def,rd_incrs_def,EXISTS_PROD]>>
  rw[]>>
  res_tac
QED

Theorem shrinks_rd_vars:
  shrinks (rd_vars nv)
Proof
  assume_tac (MATCH_MP shrinks_rd_counted shrinks_rd_varint)>>
  fs[shrinks_def,rd_vars_def,rd_incrs_def,EXISTS_PROD]>>
  rw[]>>
  res_tac
QED

Theorem shrinks_rd_ref:
  shrinks (rd_ref self)
Proof
  assume_tac shrinks_rd_varint>>
  fs[shrinks_def,rd_ref_def,EXISTS_PROD]>>
  rw[]>>
  gvs[AllCaseEqs()]>>
  res_tac
QED

Theorem shrinks_rd_arc:
  shrinks (rd_arc nv self)
Proof
  assume_tac shrinks_rd_lits>>
  assume_tac shrinks_rd_ref>>
  fs[shrinks_def,rd_arc_def,EXISTS_PROD]>>
  rw[]>>
  res_tac>>
  fs[]
QED

Theorem rd_node_LENGTH:
  rd_node nv self s = SOME (nd,s') ⇒ LENGTH (SND s') < LENGTH (SND s)
Proof
  assume_tac shrinks_rd_lits>>
  assume_tac shrinks_rd_vars>>
  assume_tac (MATCH_MP shrinks_rd_counted shrinks_rd_ref)>>
  assume_tac (MATCH_MP shrinks_rd_counted shrinks_rd_arc)>>
  fs[shrinks_def,rd_node_def,EXISTS_PROD]>>
  rw[]>>
  gvs[AllCaseEqs(),EXISTS_PROD]>>
  imp_res_tac rd_byte_LENGTH>>
  res_tac>>
  fs[]
QED

Theorem rd_head_LENGTH:
  rd_head s = SOME (x,s') ⇒ LENGTH (SND s') < LENGTH (SND s)
Proof
  rw[rd_head_def,EXISTS_PROD]>>
  qpat_x_assum`rd_uint 1 s = _` mp_tac>>
  simp[Once (EVAL ``rd_uint 1 s``),EXISTS_PROD]>>
  strip_tac>>
  drule rd_byte_LENGTH>>
  assume_tac shrinks_rd_uint>>
  fs[shrinks_def]>>
  res_tac>>
  fs[]
QED

Theorem shrinks_rd_tail:
  shrinks (rd_tail p len)
Proof
  assume_tac (SPEC ``4n`` shrinks_rd_uint)>>
  fs[shrinks_def,rd_tail_def,EXISTS_PROD]>>
  rw[]>>
  res_tac
QED

Theorem shrinks_rd_header:
  shrinks rd_header
Proof
  assume_tac (SPEC ``4n`` shrinks_rd_uint)>>
  assume_tac (SPEC ``8n`` (MATCH_MP shrinks_rd_list shrinks_rd_byte))>>
  assume_tac shrinks_rd_varint>>
  assume_tac shrinks_rd_meta>>
  fs[shrinks_def,rd_header_def,EXISTS_PROD]>>
  rw[]>>
  res_tac>>
  fs[]
QED

(* What f reads can be read as single characters *)
Definition by_bytes_def:
  by_bytes f ⇔
  ∀s x s'. f s = SOME (x,s') ⇒ ∃n bs. rd_list rd_byte n s = SOME (bs,s')
End

Theorem rd_list_append:
  ∀m s xs s1.
  rd_list f m s = SOME (xs,s1) ∧ rd_list f n s1 = SOME (ys,s2) ⇒
  rd_list f (m + n) s = SOME (xs ++ ys,s2)
Proof
  Induct>>
  rw[rd_list_def,EXISTS_PROD,ADD_CLAUSES]>>
  res_tac>>
  simp[]
QED

Theorem rd_bytes_FST:
  ∀n s bs s'. rd_list rd_byte n s = SOME (bs,s') ⇒ FST s' = FST s + n
Proof
  Induct>>
  rw[rd_list_def,EXISTS_PROD]>>
  simp[]>>
  res_tac>>
  Cases_on`s`>>
  rename1`rd_byte (i,cs)`>>
  Cases_on`cs`>>
  gvs[rd_byte_def]
QED

Theorem by_bytes_rd_bytes:
  by_bytes (rd_list rd_byte n)
Proof
  rw[by_bytes_def]>>
  metis_tac[]
QED

Theorem by_bytes_rd_byte:
  by_bytes rd_byte
Proof
  rw[by_bytes_def]>>
  qexistsl_tac [`1`,`[x]`]>>
  simp[EVAL ``rd_list f 1 s``]
QED

Theorem by_bytes_rd_varint:
  by_bytes rd_varint
Proof
  `∀k. by_bytes (rd_leb128 k)` by (
    Induct>>
    fs[by_bytes_def,rd_leb128_def,EXISTS_PROD]>>
    rw[]>>
    gvs[AllCaseEqs(),EXISTS_PROD]>>
    metis_tac[by_bytes_rd_byte,by_bytes_def,rd_list_append])>>
  fs[by_bytes_def,rd_varint_def,EXISTS_PROD]>>
  metis_tac[]
QED

Theorem by_bytes_rd_pair:
  by_bytes f ⇒ by_bytes (rd_pair f)
Proof
  rw[by_bytes_def,rd_pair_def,EXISTS_PROD]>>
  metis_tac[rd_list_append]
QED

Theorem by_bytes_rd_list:
  by_bytes f ⇒ ∀n. by_bytes (rd_list f n)
Proof
  strip_tac>>
  Induct>>
  fs[by_bytes_def,rd_list_def,EXISTS_PROD]>>
  rw[]
  >- (
    qexists_tac`0`>>
    simp[rd_list_def])>>
  metis_tac[rd_list_append]
QED

Theorem by_bytes_rd_counted:
  by_bytes f ⇒ by_bytes (rd_counted f)
Proof
  strip_tac>>
  drule by_bytes_rd_list>>
  assume_tac by_bytes_rd_varint>>
  fs[by_bytes_def,rd_counted_def,EXISTS_PROD]>>
  metis_tac[rd_list_append]
QED

(*** Steps from one position to the next ***)

Theorem frame_at_start:
  rd_header (0,cs) = SOME ((nv,hmeta),s) ⇒ frame_at nv cs [] [] s
Proof
  strip_tac>>
  `LENGTH (SND s) ≤ LENGTH cs` by (
    assume_tac shrinks_rd_header>>
    fs[shrinks_def]>>
    res_tac>>
    fs[])>>
  simp[frame_at_def]>>
  qexistsl_tac [`hmeta`,`LENGTH cs`]>>
  simp[parse_bdnnf_def,rd_rest_def]
QED

Theorem rd_frames_nodes:
  rd_head s = SOME ((1,n,len),s1) ∧ LENGTH (SND s) ≤ k ⇒
  ∃k'.
    LENGTH (SND s1) ≤ k' ∧
    rd_rest nv hmeta k ns idx s =
      do
        (ns,s) <- rd_nodes nv (LENGTH ns + 2) n ns s1;
        (u,s) <- rd_tail (FST s1) len s;
        rd_rest nv hmeta k' ns (idx ++ [(len + 24,n)]) s
      od
Proof
  rw[]>>
  drule rd_head_LENGTH>>
  Cases_on`k`>>
  rw[]>>
  rename1`_ ≤ SUC k`>>
  qexists_tac`k`>>
  simp[rd_rest_def,rd_frames_def]>>
  Cases_on`rd_nodes nv (LENGTH ns + 2) n ns s1`>>
  simp[]>>
  pairarg_tac>>
  simp[]>>
  rename1`rd_tail _ _ s2`>>
  Cases_on`rd_tail (FST s1) len s2`>>
  simp[]>>
  pairarg_tac>>
  simp[]
QED

Theorem frame_at_skip:
  frame_at nv cs ns idx s ∧ rd_head s = SOME ((1,0,len),s1) ∧
  rd_tail (FST s1) len s1 = SOME ((),s2) ⇒
  frame_at nv cs ns ((len + 24,0)::idx) s2
Proof
  strip_tac>>
  `LENGTH (SND s2) ≤ LENGTH (SND s1)` by (
    assume_tac (GEN_ALL shrinks_rd_tail)>>
    fs[shrinks_def]>>
    res_tac)>>
  drule rd_head_LENGTH>>
  strip_tac>>
  fs[frame_at_def]>>
  drule_all rd_frames_nodes>>
  disch_then (qspecl_then [`nv`,`ns`,`REVERSE idx`,`hmeta`] strip_assume_tac)>>
  gvs[rd_nodes_def]>>
  irule_at Any EQ_REFL>>
  simp[]
QED

Theorem frame_at_nodes:
  frame_at nv cs ns idx s ∧ rd_head s = SOME ((1,n,len),s1) ∧ n ≠ 0 ⇒
  rd_at nv cs ns
    (More (Rdpos (LENGTH ns + 2) (n - 1) (FST s1) len
      (SUM (MAP (node_edges o SND) ns)) (SUM (MAP (node_lits o SND) ns))
      ((len + 24,n)::idx))) s1
Proof
  strip_tac>>
  drule rd_head_LENGTH>>
  fs[frame_at_def,rd_at_def]>>
  drule_all rd_frames_nodes>>
  disch_then (qspecl_then [`nv`,`ns`,`REVERSE idx`,`hmeta`] strip_assume_tac)>>
  `SUC (n - 1) = n` by simp[]>>
  simp[]>>
  metis_tac[]
QED

Theorem frame_at_dels:
  frame_at nv cs ns idx s ∧ rd_head s = SOME ((4,0,len),s1) ⇒
  rd_at nv cs ns
    (Dels (Rdpos (LENGTH ns + 2) 0 (FST s1) len
      (SUM (MAP (node_edges o SND) ns)) (SUM (MAP (node_lits o SND) ns))
      ((len + 24,0)::idx))) s1
Proof
  strip_tac>>
  drule rd_head_LENGTH>>
  fs[frame_at_def,rd_at_def]>>
  strip_tac>>
  `LENGTH (SND s1) < k` by simp[]>>
  Cases_on`k`>>
  fs[]>>
  rename1`_ < SUC k`>>
  qexistsl_tac [`hmeta`,`k`]>>
  simp[rd_rest_def,rd_frames_def]>>
  Cases_on`rd_list rd_byte len s1`>>
  simp[]>>
  pairarg_tac>>
  simp[]>>
  rename1`rd_tail _ _ s2`>>
  Cases_on`rd_tail (FST s1) len s2`>>
  simp[]>>
  pairarg_tac>>
  simp[]
QED

(* The frame after a delete frame, whatever its payload was read as *)
Theorem rd_at_dels:
  rd_at nv cs ns (Dels (Rdpos self left start len edges lits idx)) s ∧
  by_bytes f ∧ f s = SOME (x,s1) ∧ rd_tail start len s1 = SOME ((),s2) ⇒
  frame_at nv cs ns idx s2 ∧ LENGTH (SND s2) ≤ LENGTH (SND s)
Proof
  strip_tac>>
  fs[by_bytes_def]>>
  first_x_assum drule>>
  strip_tac>>
  `n = len` by (
    imp_res_tac rd_bytes_FST>>
    fs[rd_at_def,rd_tail_def])>>
  `LENGTH (SND s2) ≤ LENGTH (SND s1) ∧ LENGTH (SND s1) ≤ LENGTH (SND s)` by (
    assume_tac (GEN_ALL shrinks_rd_tail)>>
    assume_tac (MATCH_MP shrinks_rd_list shrinks_rd_byte)>>
    fs[shrinks_def]>>
    res_tac>>
    simp[])>>
  gvs[rd_at_def,frame_at_def]>>
  irule_at Any EQ_REFL>>
  simp[]
QED

Theorem frame_at_defs:
  frame_at nv cs ns idx s ∧ rd_head s = SOME ((3,n,len),s1) ∧
  rd_list rd_byte len s1 = SOME (bs,s2) ∧
  rd_tail (FST s1) len s2 = SOME ((),s3) ∧
  rd_head s3 = SOME (h,s4) ∧
  rd_last ns (REVERSE idx) (len + 24) (FST s3) h s4 = SOME (root,meta) ⇒
  rd_at nv cs ns (Done root (LENGTH ns + 2)) s5
Proof
  rw[frame_at_def,rd_at_def]>>
  qpat_x_assum`rd_head s = _` (fn th => assume_tac th>>
    assume_tac (MATCH_MP rd_head_LENGTH th))>>
  Cases_on`k`>>
  rw[rd_rest_def,rd_frames_def]
QED

Theorem frame_at_last:
  frame_at nv cs ns idx s ∧ rd_head s = SOME ((kind,n,len),s1) ∧
  kind ≠ 1 ∧ kind ≠ 3 ∧ kind ≠ 4 ∧
  rd_last ns (REVERSE idx) 0 (FST s) (kind,n,len) s1 = SOME (root,meta) ⇒
  rd_at nv cs ns (Done root (LENGTH ns + 2)) s2
Proof
  rw[frame_at_def,rd_at_def]>>
  drule rd_head_LENGTH>>
  Cases_on`k`>>
  rw[rd_rest_def,rd_frames_def]
QED

Theorem rd_at_last:
  rd_at nv cs ns (More (Rdpos self 0 start len edges lits idx)) s ∧
  rd_node nv self s = SOME (nd,s1) ∧
  rd_tail start len s1 = SOME ((),s2) ⇒
  frame_at nv cs ((self,nd)::ns) idx s2
Proof
  strip_tac>>
  drule rd_node_LENGTH>>
  `LENGTH (SND s2) ≤ LENGTH (SND s1)` by (
    assume_tac (GEN_ALL shrinks_rd_tail)>>
    fs[shrinks_def]>>
    res_tac)>>
  fs[frame_at_def,rd_at_def,rd_nodes_def]>>
  strip_tac>>
  irule_at Any EQ_REFL>>
  simp[]
QED

Theorem rd_at_next:
  rd_at nv cs ns (More (Rdpos self left start len edges lits idx)) s ∧
  rd_node nv self s = SOME (nd,s1) ∧ left ≠ 0 ⇒
  rd_at nv cs ((self,nd)::ns)
    (More (Rdpos (self + 1) (left - 1) start len (edges + node_edges nd)
      (lits + node_lits nd) idx)) s1
Proof
  strip_tac>>
  drule rd_node_LENGTH>>
  fs[rd_at_def]>>
  strip_tac>>
  Cases_on`left`>>
  gvs[]>>
  qexistsl_tac [`hmeta`,`k`]>>
  simp[Once rd_nodes_def]
QED

Theorem rd_nodes_append:
  ∀n self ns s ns' s'.
  rd_nodes nv self n ns s = SOME (ns',s') ⇒ ∃l. ns' = l ++ ns
Proof
  Induct>>
  rw[rd_nodes_def,EXISTS_PROD]>>
  res_tac>>
  simp[]
QED

Theorem rd_frames_append:
  ∀k ns idx s ns' root meta.
  rd_frames k nv ns idx s = SOME (ns',root,meta) ⇒ ∃l. ns' = l ++ ns
Proof
  Induct>>
  rw[rd_frames_def,EXISTS_PROD]>>
  gvs[AllCaseEqs(),EXISTS_PROD]>>
  res_tac>>
  imp_res_tac rd_nodes_append>>
  simp[]
QED

(* The nodes read so far are the first ones of the file *)
Theorem rd_at_nodes:
  rd_at nv cs ns nxt s ∧ parse_bdnnf cs = SOME b ⇒
  b.nvars = nv ∧ ∃l. b.nodes = l ++ ns
Proof
  Cases_on`nxt`
  >- (
    rename1`More r`>>
    Cases_on`r`>>
    rw[rd_at_def,rd_rest_def]>>
    gvs[EXISTS_PROD]>>
    imp_res_tac rd_nodes_append>>
    imp_res_tac rd_frames_append>>
    simp[])
  >- (
    rename1`Dels r`>>
    Cases_on`r`>>
    rw[rd_at_def,rd_rest_def]>>
    gvs[EXISTS_PROD]>>
    imp_res_tac rd_frames_append>>
    simp[])>>
  rw[rd_at_def]>>
  gvs[]
QED

(* Bounds the number of steps that are left at a position *)
Definition rd_left_def:
  (rd_left (Done root top) s = 0) ∧
  (rd_left (More rp) (s:num # string) = 1 + LENGTH (SND s)) ∧
  (rd_left (Dels rp) s = 1 + LENGTH (SND s))
End
