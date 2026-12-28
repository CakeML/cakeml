(*
  Syntax and semantics of d-DNNF circuits, the BDNNF file format, counting
  models node by node, and circuits with hidden variables
*)
Theory ddnnf
Ancestors
  pred_set cnf
Libs
  preamble monadsyntax

val _ = numLib.temp_prefer_num ();

(***
  Syntax
 ***)

(* A node of a circuit over literals of type 'a lit; children are node ids.

   And cs us fs: the conjunction of the children cs, the unit literals us,
                 and (v ∨ ¬v) for each free variable v in fs
   Or arcs:      the disjunction over its arcs (ls, c) of the conjunction
                 of the literals ls and the child c

   The empty And is true and the empty Or is false. *)
Datatype:
  node =
  | And (num list) ('a lit list) ('a list)
  | Or (('a lit list # num) list)
End

(* A circuit is a list of named nodes, the most recent node first.
   A node's children are looked up among the nodes after it in the list,
   so a circuit is acyclic by construction. *)
Type dag = “:(num # 'a node) list”

Definition children_def[simp]:
  (children (And cs us fs) = cs) ∧
  (children (Or arcs) = MAP SND arcs)
End

(***
  Semantics
 ***)

(* A circuit is evaluated in an algebra: values for false and true, binary
   operations for disjunction and conjunction, and a value for each
   literal. *)
Datatype:
  alg = <| zero : 'b; one : 'b; plus : 'b -> 'b -> 'b; times : 'b -> 'b -> 'b;
           lit : 'a lit -> 'b |>
End

Definition alg_sum_def:
  alg_sum A xs = FOLDR A.plus A.zero xs
End

Definition alg_prod_def:
  alg_prod A xs = FOLDR A.times A.one xs
End

(* A free variable v is the tautology v ∨ ¬v *)
Definition free_val_def:
  free_val A v = A.plus (A.lit (Pos v)) (A.lit (Neg v))
End

(* The value of an arc: its literals times its child *)
Definition arc_val_def:
  arc_val A f (ls,c) = A.times (alg_prod A (MAP A.lit ls)) (f c)
End

(* The value of a node, given the values f of its children *)
Definition node_val_def:
  (node_val A f (And cs us fs) =
    alg_prod A (MAP f cs ++ MAP A.lit us ++ MAP (free_val A) fs)) ∧
  (node_val A f (Or arcs) = alg_sum A (MAP (arc_val A f) arcs))
End

(* The value of node r; a node that is not in the circuit has value zero *)
Definition eval_def:
  (eval A ([]:'a dag) (r:num) = A.zero) ∧
  (eval A ((i,n)::ns) r =
    if i = r then node_val A (λc. eval A ns c) n else eval A ns r)
End

(* Boolean evaluation under an assignment *)
Definition bool_alg_def:
  bool_alg w =
    <| zero := F; one := T; plus := $\/; times := $/\;
       lit := satisfies_lit w |>
End

Definition sat_def:
  sat w dag r ⇔ eval (bool_alg w) dag r
End

Theorem alg_sum_bool_alg:
  alg_sum (bool_alg w) xs ⇔ EXISTS I xs
Proof
  Induct_on ‘xs’ >> gvs[alg_sum_def, bool_alg_def]
QED

(***
  Structural properties
 ***)

(* The variables of an arc: those of its literals and of its child *)
Definition arc_vars_def:
  arc_vars f (ls,c) = set (MAP var_lit ls) ∪ f c
End

(* The variables of a node, given the variables f of its children *)
Definition node_vars_def:
  (node_vars f (And cs us fs) =
    BIGUNION (set (MAP f cs)) ∪ set (MAP var_lit us) ∪ set fs) ∧
  (node_vars f (Or arcs) = BIGUNION (set (MAP (arc_vars f) arcs)))
End

(* The variables mentioned by node r and the nodes below it *)
Definition vars_def:
  (vars ([]:'a dag) (r:num) = {}) ∧
  (vars ((i,n)::ns) r =
    if i = r then node_vars (λc. vars ns c) n else vars ns r)
End

(* P holds of node r and every node below it; P is given each node together
   with the nodes after it *)
Definition every_node_def:
  (every_node P ([]:'a dag) (r:num) ⇔ T) ∧
  (every_node P ((i,n)::ns) r ⇔
    if i = r then P ns n ∧ EVERY (every_node P ns) (children n)
    else every_node P ns r)
End

(* The parts of an And share no variable; the literals of an Or arc are on
   distinct variables, none of them in the arc's child *)
Definition decomposable_node_def:
  (decomposable_node ns (And cs us fs) ⇔
    all_disjoint
      (MAP (vars ns) cs ++ MAP (λl. {var_lit l}) us ++ MAP (λv. {v}) fs)) ∧
  (decomposable_node ns (Or arcs) ⇔
    EVERY (λ(ls,c).
      all_disjoint (MAP (λl. {var_lit l}) ls ++ [vars ns c])) arcs)
End

(* No two arcs of an Or share a model on the variables in X *)
Definition deterministic_node_def:
  (deterministic_node X ns (And cs us fs) ⇔ T) ∧
  (deterministic_node X ns (Or arcs) ⇔
    all_disjoint
      (MAP (λa. models X {w | arc_val (bool_alg w) (sat w ns) a}) arcs))
End

Definition decomposable_def:
  decomposable dag r ⇔ every_node decomposable_node dag r
End

Definition deterministic_def:
  deterministic X dag r ⇔ every_node (deterministic_node X) dag r
End

(* d-DNNF: decomposable, and deterministic on the variables in X *)
Definition ddnnf_def:
  ddnnf X dag r ⇔ decomposable dag r ∧ deterministic X dag r
End

(***
  Circuits whose nodes are numbered from 0 in the order they are built
 ***)

Definition dag_ok_def:
  (dag_ok ([]:'a dag) ⇔ T) ∧
  (dag_ok ((i,n)::ns) ⇔
    i = LENGTH ns ∧ EVERY (λc. c < i) (children n) ∧ dag_ok ns)
End

Theorem dag_ok_APPEND:
  ∀ms. dag_ok (ms ++ ns) ⇒ dag_ok ns
Proof
  Induct>>simp[FORALL_PROD,dag_ok_def]
QED

(* Later nodes do not matter to a node *)
Theorem eval_APPEND:
  ∀ms. dag_ok (ms ++ ns) ∧ r < LENGTH ns ⇒
  eval A (ms ++ ns) r = eval A ns r
Proof
  Induct>>simp[FORALL_PROD,dag_ok_def,eval_def]
QED

(***
  Circuit files in the binary BDNNF format, version 2: a header, frames with
  nodes, a footer and a trailer. What does not matter for the circuit is
  skipped without checking it.
 ***)

val _ = temp_enable_monadsyntax ();
val _ = temp_enable_monad "option";

(* What a file holds. Variables are 1..nvars. Stored nodes have ids 2, 3, ...
  in file order; ids 0 and 1 are the constants false and true. *)
Datatype:
  bdnnf = <|
    nvars : num;
    nodes : (num # num node) list;      (* stored nodes, most recent first *)
    root : num |>
End

(* The circuit of a file, with the constants as nodes 0 and 1 *)
Definition bdnnf_dag_def:
  bdnnf_dag b = b.nodes ++ [(1, And [] [] []); (0, Or [])]
End

(*** Bytes and numbers. A reader returns what it read and the rest of s. ***)

(* The next n characters *)
Definition rd_chars_def:
  rd_chars n s = if n ≤ LENGTH s then SOME (TAKE n s, DROP n s) else NONE
End

(* Skips n characters *)
Definition rd_skip_def:
  rd_skip n s = if n ≤ LENGTH s then SOME (DROP n s) else NONE
End

(* A little-endian integer of k bytes *)
Definition rd_uint_def:
  (rd_uint 0 s = SOME (0n,s)) ∧
  (rd_uint (SUC k) [] = NONE) ∧
  (rd_uint (SUC k) (c::s) =
    do
      (n,s) <- rd_uint k s;
      SOME (ORD c + 256 * n, s)
    od)
End

(* An unsigned LEB128 integer: 7 bits per byte, least significant group first,
  the high bit set on all but the last byte *)
Definition rd_varint_def:
  (rd_varint [] = NONE) ∧
  (rd_varint (c::s) =
    if ORD c < 128 then SOME (ORD c, s)
    else
      do
        (n,s) <- rd_varint s;
        SOME (ORD c - 128 + 128 * n, s)
      od)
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

(*** The header ***)

(* The number of variables; the rest of the payload is skipped *)
Definition rd_header_def:
  rd_header s =
    do
      (magic,s) <- rd_chars 8 s;
      assert (magic = CHR 0x89 :: "BDNNF\r\n");
      (version,s) <- rd_uint 4 s;
      assert (version = 2);
      (hlen,s) <- rd_uint 4 s;
      (payload,s) <- rd_chars hlen s;
      (nvars,skipped) <- rd_varint payload;
      SOME (nvars,s)
    od
End

(*** Frames ***)

(* A frame: its kind, its number of nodes and its uncompressed payload *)
Definition rd_frame_def:
  rd_frame s =
    do
      (kind,s) <- rd_uint 1 s;
      (codec,s) <- rd_uint 1 s;
      (reserved,s) <- rd_uint 2 s;
      assert (codec = 0 ∧ reserved = 0);
      (nnodes,s) <- rd_uint 4 s;
      (stored_len,s) <- rd_uint 4 s;
      s <- rd_skip 4 s;                 (* raw_len *)
      s <- rd_skip 4 s;                 (* crc *)
      (payload,s) <- rd_chars stored_len s;
      (again,s) <- rd_uint 4 s;
      assert (again = stored_len);
      SOME ((kind,nnodes,payload), s)
    od
End

(*** Node records ***)

(* Increasing numbers from m on; ds says how many are left out before each *)
Definition from_gaps_def:
  (from_gaps m [] = []) ∧
  (from_gaps m (d::ds) = (m + d)::from_gaps (m + d + 1) ds)
End

(* A strictly increasing list of numbers, written as gaps *)
Definition rd_increasing_def:
  rd_increasing s =
    do
      (gaps,s) <- rd_counted rd_varint s;
      SOME (from_gaps 0 gaps, s)
    od
End

(* The code of a literal is 2v for v and 2v + 1 for ¬v *)
Definition code_lit_def:
  code_lit code =
    if EVEN code then Pos (code DIV 2) else Neg (code DIV 2)
End

(* The variables of a circuit over nvars variables *)
Definition is_var_def:
  is_var nvars v ⇔ 1 ≤ v ∧ v ≤ nvars:num
End

(* Literals over the variables 1..nvars, strictly increasing by their codes *)
Definition rd_litlist_def:
  rd_litlist nvars s =
    do
      (codes,s) <- rd_increasing s;
      assert (EVERY (is_var nvars o var_lit o code_lit) codes);
      SOME (MAP code_lit codes, s)
    od
End

(* Variables in 1..nvars, strictly increasing *)
Definition rd_varlist_def:
  rd_varlist nvars s =
    do
      (vs,s) <- rd_increasing s;
      assert (EVERY (is_var nvars) vs);
      SOME (vs,s)
    od
End

(* A child of node self: a constant if r < 2, else counted back from self *)
Definition rd_ref_def:
  rd_ref self s =
    do
      (r,s) <- rd_varint s;
      assert (r < self);
      SOME (if r < 2 then r else self + 1 - r, s)
    od
End

(* An arc of an Or: literals and a child *)
Definition rd_arc_def:
  rd_arc nvars self s =
    do
      (ls,s) <- rd_litlist nvars s;
      (child,s) <- rd_ref self s;
      SOME ((ls,child),s)
    od
End

(* Node self. The tag is 1 for an Or. For an And, bit 2 stands for units and
  bit 3 for free variables. *)
Definition rd_node_def:
  rd_node nvars self s =
    do
      (tag,s) <- rd_uint 1 s;
      if tag = 1 then
        do
          (arcs,s) <- rd_counted (rd_arc nvars self) s;
          SOME (Or arcs, s)
        od
      else
        do
          assert (tag ∈ {0; 4; 8; 12});
          (cs,s) <- rd_counted (rd_ref self) s;
          (us,s) <- if tag ∈ {4; 12} then rd_litlist nvars s else SOME ([],s);
          (fs,s) <- if tag ∈ {8; 12} then rd_varlist nvars s else SOME ([],s);
          SOME (And cs us fs, s)
        od
    od
End

(* n nodes after the nodes ns *)
Definition rd_nodes_def:
  (rd_nodes nvars 0 ns s = SOME (ns,s)) ∧
  (rd_nodes nvars (SUC n) ns s =
    do
      self <<- LENGTH ns + 2;
      (nd,s) <- rd_node nvars self s;
      rd_nodes nvars n ((self,nd)::ns) s
    od)
End

(*** The footer and the trailer ***)

(* The root; the counts before it and all that follows are skipped *)
Definition rd_footer_def:
  rd_footer s =
    do
      (nnodes,s) <- rd_varint s;
      (nedges,s) <- rd_varint s;
      (nlits,s) <- rd_varint s;
      (root,skipped) <- rd_varint s;
      SOME root
    od
End

(* The position of the footer, which is skipped, and the end mark *)
Definition is_trailer_def:
  is_trailer s ⇔ rd_skip 8 s = SOME "BDNNFEND"
End

(*** The file ***)

Theorem rd_uint_LENGTH:
  ∀k s n s'. rd_uint k s = SOME (n,s') ⇒ LENGTH s = k + LENGTH s'
Proof
  recInduct rd_uint_ind>>
  rw[rd_uint_def,EXISTS_PROD]>>
  res_tac>>
  simp[]
QED

(* All nodes and the root, when ns have been read. Frames have nodes (kind 1),
  the footer (2), definitions (3) or, as an extension of the format, nodes that
  are not used any more (4). Kinds 3 and 4 are skipped. *)
Definition rd_frames_def:
  rd_frames nvars ns s =
    do
      ((kind,nnodes,payload),s) <- rd_frame s;
      if kind = 1 then
        do
          (ns,rest) <- rd_nodes nvars nnodes ns payload;
          assert (rest = []);
          rd_frames nvars ns s
        od
      else if kind = 2 then
        do
          root <- rd_footer payload;
          assert (root < LENGTH ns + 2 ∧ is_trailer s);
          SOME (ns,root)
        od
      else if kind = 3 ∨ kind = 4 then rd_frames nvars ns s
      else NONE
    od
Termination
  WF_REL_TAC`measure (λ(nvars,ns,s). LENGTH s)`>>
  rw[rd_frame_def,rd_chars_def,rd_skip_def,EXISTS_PROD]>>
  imp_res_tac rd_uint_LENGTH>>
  fs[]
End

(* The circuit of a file with the characters s *)
Definition parse_bdnnf_def:
  parse_bdnnf s =
    do
      (nvars,s) <- rd_header s;
      (ns,root) <- rd_frames nvars [] s;
      SOME <| nvars := nvars; nodes := ns; root := root |>
    od
End

(*** What a file that is read guarantees ***)

(* The node nd itself, without its children, is over the variables 1..nv *)
Definition node_over_def:
  node_over nv nd ⇔ ∀v. v ∈ node_vars (K {}) nd ⇒ is_var nv v
End

Theorem node_over_thm:
  (node_over nv (And cs us fs) ⇔
    EVERY (is_var nv o var_lit) us ∧ EVERY (is_var nv) fs) ∧
  (node_over nv (Or arcs) ⇔
    EVERY (λa. EVERY (is_var nv o var_lit) (FST a)) arcs)
Proof
  simp[node_over_def,node_vars_def,EVERY_MEM,MEM_MAP,PULL_EXISTS,
    FORALL_PROD,arc_vars_def]>>
  metis_tac[]
QED

Theorem rd_list_EVERY[local]:
  ∀n s xs s'.
  rd_list f n s = SOME (xs,s') ∧
  (∀s x s'. f s = SOME (x,s') ⇒ P x) ⇒
  EVERY P xs
Proof
  Induct>>
  rw[rd_list_def]>>
  rpt (pairarg_tac>>gvs[])>>
  last_x_assum drule_all>>
  res_tac>>
  simp[]
QED

Theorem rd_counted_EVERY[local]:
  rd_counted f s = SOME (xs,s') ∧ (∀s x s'. f s = SOME (x,s') ⇒ P x) ⇒
  EVERY P xs
Proof
  rw[rd_counted_def]>>
  rpt (pairarg_tac>>gvs[])>>
  drule_all rd_list_EVERY>>
  simp[]
QED

Theorem rd_ref_less[local]:
  rd_ref self s = SOME (c,s') ⇒ c < self
Proof
  rw[rd_ref_def]>>
  rpt (pairarg_tac>>gvs[])>>
  rw[]
QED

Theorem rd_litlist_over[local]:
  rd_litlist nv s = SOME (ls,s') ⇒ EVERY (is_var nv o var_lit) ls
Proof
  rw[rd_litlist_def]>>
  rpt (pairarg_tac>>gvs[])>>
  fs[EVERY_MAP,combinTheory.o_DEF]
QED

Theorem rd_varlist_over[local]:
  rd_varlist nv s = SOME (vs,s') ⇒ EVERY (is_var nv) vs
Proof
  rw[rd_varlist_def]>>
  rpt (pairarg_tac>>gvs[])
QED

Theorem rd_arc_over[local]:
  rd_arc nv self s = SOME (a,s') ⇒
  EVERY (is_var nv o var_lit) (FST a) ∧ SND a < self
Proof
  strip_tac>>
  fs[rd_arc_def]>>
  rpt (pairarg_tac>>gvs[])>>
  imp_res_tac rd_litlist_over>>
  imp_res_tac rd_ref_less>>
  simp[]
QED

Theorem rd_node_ok:
  rd_node nv self s = SOME (nd,s') ⇒
  EVERY (λc. c < self) (children nd) ∧ node_over nv nd
Proof
  strip_tac>>
  `∀s xs s'. rd_counted (rd_ref self) s = SOME (xs,s') ⇒
    EVERY (λc. c < self) xs` by (
    rpt strip_tac>>
    drule rd_counted_EVERY>>
    disch_then irule>>
    metis_tac[rd_ref_less])>>
  `∀s xs s'. rd_counted (rd_arc nv self) s = SOME (xs,s') ⇒
    EVERY (λa. EVERY (is_var nv o var_lit) (FST a) ∧ SND a < self) xs` by (
    rpt strip_tac>>
    drule rd_counted_EVERY>>
    disch_then irule>>
    metis_tac[rd_arc_over])>>
  fs[rd_node_def]>>
  pairarg_tac>>
  gvs[AllCaseEqs()]>>
  rpt (pairarg_tac>>gvs[])>>
  res_tac>>
  imp_res_tac rd_litlist_over>>
  imp_res_tac rd_varlist_over>>
  fs[node_over_thm,EVERY_MAP,EVERY_CONJ]
QED

Theorem rd_nodes_ok[local]:
  ∀n ns s ns' s'.
  rd_nodes nv n ns s = SOME (ns',s') ∧
  dag_ok (ns ++ [(1,And [] [] []); (0,Or [])]) ∧
  EVERY (node_over nv o SND) ns ⇒
  dag_ok (ns' ++ [(1,And [] [] []); (0,Or [])]) ∧
  EVERY (node_over nv o SND) ns'
Proof
  Induct>>
  simp[rd_nodes_def]>>
  rpt gen_tac>>
  strip_tac>>
  rpt (pairarg_tac>>gvs[])>>
  drule rd_node_ok>>
  strip_tac>>
  last_x_assum drule>>
  simp[dag_ok_def]
QED

Theorem rd_frames_ok[local]:
  ∀nv ns s ns' root.
  rd_frames nv ns s = SOME (ns',root) ∧
  dag_ok (ns ++ [(1,And [] [] []); (0,Or [])]) ∧
  EVERY (node_over nv o SND) ns ⇒
  dag_ok (ns' ++ [(1,And [] [] []); (0,Or [])]) ∧
  EVERY (node_over nv o SND) ns' ∧ root < LENGTH ns' + 2
Proof
  recInduct rd_frames_ind>>
  rpt gen_tac>>
  strip_tac>>
  rpt gen_tac>>
  strip_tac>>
  qpat_x_assum`rd_frames _ _ _ = _`
    (strip_assume_tac o SRULE [Once rd_frames_def])>>
  PairCases_on`x`>>
  gvs[AllCaseEqs()]>>
  pairarg_tac>>
  gvs[]>>
  drule_all rd_nodes_ok>>
  strip_tac>>
  last_x_assum drule_all>>
  simp[]
QED

(* The circuit is well-formed, over the variables 1..nvars, and has the root *)
Theorem parse_bdnnf_ok:
  parse_bdnnf s = SOME b ⇒
  dag_ok (bdnnf_dag b) ∧
  EVERY (node_over b.nvars o SND) b.nodes ∧
  b.root < LENGTH (bdnnf_dag b)
Proof
  strip_tac>>
  fs[parse_bdnnf_def]>>
  rpt (pairarg_tac>>gvs[])>>
  drule rd_frames_ok>>
  simp[bdnnf_dag_def,dag_ok_def]
QED

(***
  Truth values
 ***)

(* The truth values, with any values for the literals *)
Definition lit_alg_def:
  lit_alg L =
    <| zero := F; one := T; plus := $\/; times := $/\; lit := L |>
End

Theorem bool_alg_lit_alg:
  bool_alg w = lit_alg (satisfies_lit w)
Proof
  simp[bool_alg_def,lit_alg_def]
QED

Theorem alg_prod_lit_alg:
  alg_prod (lit_alg L) xs ⇔ EVERY I xs
Proof
  Induct_on`xs`>>gvs[alg_prod_def,lit_alg_def]
QED

Theorem alg_sum_lit_alg:
  alg_sum (lit_alg L) xs ⇔ EXISTS I xs
Proof
  Induct_on`xs`>>gvs[alg_sum_def,lit_alg_def]
QED

Theorem arc_val_lit_alg:
  arc_val (lit_alg L) f (ls,c) ⇔ EVERY L ls ∧ f c
Proof
  simp[arc_val_def,alg_prod_lit_alg,EVERY_MAP]>>
  simp[lit_alg_def,SF ETA_ss]
QED

Theorem free_val_lit_alg:
  free_val (lit_alg L) = λv. L (Pos v) ∨ L (Neg v)
Proof
  simp[FUN_EQ_THM,free_val_def]>>
  simp[lit_alg_def]
QED

Theorem node_val_lit_alg:
  (node_val (lit_alg L) f (And cs us fs) ⇔
    EVERY f cs ∧ EVERY L us ∧ EVERY (λv. L (Pos v) ∨ L (Neg v)) fs) ∧
  (node_val (lit_alg L) f (Or arcs) ⇔
    EXISTS (λ(ls,c). EVERY L ls ∧ f c) arcs)
Proof
  simp[node_val_def,alg_prod_lit_alg,alg_sum_lit_alg,EVERY_MAP,EXISTS_MAP,
    free_val_lit_alg]>>
  simp[EXISTS_MEM,EXISTS_PROD,arc_val_lit_alg]>>
  simp[lit_alg_def,SF ETA_ss,CONJ_ASSOC]
QED

Theorem sat_node:
  (node_val (bool_alg w) f (And cs us fs) ⇔
    EVERY f cs ∧ EVERY (satisfies_lit w) us) ∧
  (node_val (bool_alg w) f (Or arcs) ⇔
    EXISTS (λ(ls,c). EVERY (satisfies_lit w) ls ∧ f c) arcs)
Proof
  simp[bool_alg_lit_alg,node_val_lit_alg]>>
  simp[satisfies_lit_def]
QED

Theorem sat_CONS:
  sat w ((i,n)::ns) r ⇔
  if i = r then node_val (bool_alg w) (sat w ns) n else sat w ns r
Proof
  rw[sat_def,eval_def]>>
  AP_THM_TAC>>
  AP_TERM_TAC>>
  simp[FUN_EQ_THM,sat_def]
QED

(***
  Truth values that depend only on some variables
 ***)

Definition depends_on_def:
  depends_on P V ⇔
  ∀w w'. agree_on V w w' ⇒ (P w ⇔ P w')
End

Theorem depends_on_lit:
  depends_on (λw. satisfies_lit w l) {var_lit l}
Proof
  Cases_on`l`>>
  rw[depends_on_def,agree_on_def,satisfies_lit_def]
QED

Theorem depends_on_T:
  depends_on (λw. T) V
Proof
  rw[depends_on_def,agree_on_def]
QED

Theorem depends_on_SUBSET:
  depends_on P V ∧ V ⊆ V' ⇒ depends_on P V'
Proof
  rw[depends_on_def,agree_on_def,SUBSET_DEF]>>
  metis_tac[]
QED

Theorem depends_on_EVERY:
  (∀x. MEM x xs ⇒ depends_on (λw. P w x) V) ⇒
  depends_on (λw. EVERY (P w) xs) V
Proof
  rw[depends_on_def,agree_on_def]>>
  `∀x. MEM x xs ⇒ (P w x ⇔ P w' x)` by (
    rw[]>>
    first_x_assum drule>>
    disch_then irule>>
    simp[])>>
  fs[EVERY_MEM]
QED

Theorem depends_on_EXISTS:
  (∀x. MEM x xs ⇒ depends_on (λw. P w x) V) ⇒
  depends_on (λw. EXISTS (P w) xs) V
Proof
  rw[depends_on_def,agree_on_def]>>
  `∀x. MEM x xs ⇒ (P w x ⇔ P w' x)` by (
    rw[]>>
    first_x_assum drule>>
    disch_then irule>>
    simp[])>>
  fs[EXISTS_MEM]>>
  metis_tac[]
QED

Theorem depends_on_CONJ:
  depends_on P V ∧ depends_on Q V ⇒
  depends_on (λw. P w ∧ Q w) V
Proof
  rw[depends_on_def,agree_on_def]>>
  first_x_assum drule>>
  first_x_assum drule>>
  simp[]
QED

Theorem depends_on_lits:
  set (MAP var_lit ls) ⊆ V ⇒
  depends_on (λw. EVERY (satisfies_lit w) ls) V
Proof
  rw[]>>
  irule depends_on_EVERY>>
  rw[]>>
  irule depends_on_SUBSET>>
  irule_at Any depends_on_lit>>
  gvs[SUBSET_DEF,MEM_MAP,PULL_EXISTS]
QED

Theorem depends_on_sat:
  ∀ns r. depends_on (λw. sat w ns r) (vars ns r)
Proof
  Induct
  >- simp[depends_on_def,agree_on_def,sat_def,eval_def,bool_alg_def]>>
  simp[FORALL_PROD]>>
  rw[vars_def,sat_CONS]>>
  rename1`node_val _ _ n`>>
  Cases_on`n`>>
  simp[sat_node,node_vars_def]
  >- (
    ho_match_mp_tac depends_on_CONJ>>
    conj_tac
    >- (
      ho_match_mp_tac depends_on_EVERY>>
      rw[]>>
      irule depends_on_SUBSET>>
      first_x_assum (irule_at Any)>>
      simp[SUBSET_DEF,MEM_MAP,PULL_EXISTS]>>
      metis_tac[])>>
    irule depends_on_lits>>
    simp[SUBSET_DEF])>>
  ho_match_mp_tac depends_on_EXISTS>>
  simp[FORALL_PROD]>>
  rw[]>>
  rename1`MEM (ls,c) _`>>
  irule depends_on_SUBSET>>
  qexists_tac`arc_vars (λc. vars ns c) (ls,c)`>>
  conj_tac
  >- (
    simp[SUBSET_DEF,MEM_MAP,PULL_EXISTS]>>
    metis_tac[])>>
  ho_match_mp_tac depends_on_CONJ>>
  simp[arc_vars_def]>>
  conj_tac
  >- (
    irule depends_on_lits>>
    simp[])>>
  irule depends_on_SUBSET>>
  first_x_assum (irule_at Any)>>
  simp[]
QED

(***
  Parts of a circuit, built up from single literals. A part is a condition P
  on assignments, with its variables V, a set J of clauses that it implies,
  and the number n of its models on the variables in X.
 ***)

Definition part_ok_def:
  part_ok X holds P V J n ⇔
  depends_on P V ∧ FINITE V ∧
  (∀j w. j ∈ J ∧ P w ⇒ holds j w) ∧
  n = CARD (models (V ∩ X) {w | P w})
End

Theorem FINITE_models:
  FINITE V ⇒ FINITE (models V ws)
Proof
  rw[models_def]>>
  irule SUBSET_FINITE_I>>
  qexists_tac`POW V`>>
  simp[FINITE_POW,SUBSET_DEF,PULL_EXISTS,IN_POW]
QED

Theorem IN_models:
  a ∈ models D ws ⇔ ∃w. a = D ∩ w ∧ w ∈ ws
Proof
  rw[models_def]
QED

Theorem models_const:
  w ∈ ws ∧ (∀w'. w' ∈ ws ⇒ D ∩ w' = s) ⇒
  models D ws = {s}
Proof
  strip_tac>>
  simp[Once EXTENSION,IN_models]>>
  gen_tac>>
  eq_tac>>
  strip_tac
  >- simp[]>>
  qexists_tac`w`>>
  simp[]
QED

Theorem INTER_fun:
  D ∩ w = D ∩ w' ⇔ agree_on D w w'
Proof
  rw[EXTENSION,agree_on_def]>>
  simp[IN_DEF]>>
  metis_tac[]
QED

Theorem part_ok_T:
  part_ok X holds (λw. T) {} {} 1
Proof
  rw[part_ok_def,depends_on_T]>>
  `models {} 𝕌(:α -> bool) = {{}}` by (
    irule models_const>>
    simp[])>>
  simp[]
QED

Theorem part_ok_F:
  part_ok X holds (λw. F) {} UNIV 0
Proof
  simp[part_ok_def,depends_on_def,agree_on_def,models_def]
QED

Theorem part_ok_lit:
  (∀j w. j ∈ J ∧ satisfies_lit w l ⇒ holds j w) ⇒
  part_ok X holds (λw. satisfies_lit w l) {var_lit l} J 1
Proof
  rw[part_ok_def,depends_on_lit]>>
  `∃b. models ({var_lit l} ∩ X) {w | satisfies_lit w l} = {b}`
    suffices_by (rw[]>>simp[])>>
  qexists_tac`({var_lit l} ∩ X) ∩ {v | l = Pos v}`>>
  irule models_const>>
  Cases_on`l`>>
  simp[satisfies_lit_def,GSPECIFICATION]>>
  rename1`{v}`>>
  rw[]
  >- (rw[EXTENSION]>>gvs[IN_DEF]>>metis_tac[])
  >- (qexists_tac`λx. T`>>simp[])
  >- (rw[EXTENSION]>>gvs[IN_DEF]>>metis_tac[])>>
  qexists_tac`λx. F`>>
  simp[]
QED

Theorem part_ok_free:
  part_ok X holds (λw. T) {v} {} (if v ∈ X then 2 else 1)
Proof
  rw[part_ok_def,depends_on_T]
  >- (
    `{v} ∩ X = {v}` by (rw[EXTENSION]>>metis_tac[])>>
    `models {v} 𝕌(:α -> bool) = POW {v}` by (
      rw[Once EXTENSION,IN_models,IN_POW]>>
      metis_tac[INTER_SUBSET,SUBSET_INTER_ABSORPTION,INTER_COMM])>>
    simp[CARD_POW])>>
  `{v} ∩ X = {}` by (rw[EXTENSION]>>metis_tac[])>>
  `models {} 𝕌(:α -> bool) = {{}}` by (
    irule models_const>>
    simp[])>>
  simp[]
QED

Theorem part_ok_CONJ:
  part_ok X holds P V J n ∧ part_ok X holds Q V' J' n' ∧
  DISJOINT V V' ⇒
  part_ok X holds (λw. P w ∧ Q w) (V ∪ V') (J ∪ J') (n * n')
Proof
  rw[part_ok_def]
  >- (
    ho_match_mp_tac depends_on_CONJ>>
    metis_tac[depends_on_SUBSET,SUBSET_UNION])
  >- metis_tac[]
  >- metis_tac[]>>
  simp[GSYM CARD_CROSS,FINITE_models]>>
  irule FINITE_BIJ_CARD>>
  simp[FINITE_models]>>
  qexists_tac`λ(a,b). a ∪ b`>>
  simp[BIJ_DEF,INJ_DEF,SURJ_DEF,FORALL_PROD,EXISTS_PROD]>>
  conj_asm1_tac
  >- (
    conj_tac
    >- (
      simp[IN_models,PULL_EXISTS]>>
      qx_genl_tac [`w1`,`w2`]>>
      strip_tac>>
      qexists_tac`λx. if x ∈ V then w1 x else w2 x`>>
      rpt conj_tac
      >- (
        fs[DISJOINT_DEF,EXTENSION]>>
        gvs[IN_DEF]>>
        metis_tac[])
      >- (
        qpat_x_assum`depends_on P _`
          (qspecl_then [`w1`,`λx. if x ∈ V then w1 x else w2 x`] mp_tac o
            SRULE [depends_on_def,agree_on_def])>>
        simp[])>>
      qpat_x_assum`depends_on Q _`
        (qspecl_then [`w2`,`λx. if x ∈ V then w1 x else w2 x`] mp_tac o
          SRULE [depends_on_def,agree_on_def])>>
      fs[DISJOINT_DEF,EXTENSION]>>
      metis_tac[])>>
    rw[IN_models]>>
    fs[DISJOINT_DEF,EXTENSION]>>
    metis_tac[])>>
  fs[IN_models,PULL_EXISTS]>>
  rw[]>>
  rename1`P w`>>
  qexistsl_tac [`w`,`w`]>>
  rw[EXTENSION]>>
  metis_tac[]
QED

(* Two parts with the same variables in X, any two models of which differ on
  one of these *)
Theorem part_ok_DISJ:
  part_ok X holds P V J n ∧ part_ok X holds Q V' J' n' ∧
  V ∩ X = V' ∩ X ∧
  (∀w w'. P w ∧ Q w' ⇒ ∃x. x ∈ V ∩ X ∧ (w x ⇎ w' x)) ⇒
  part_ok X holds (λw. P w ∨ Q w) (V ∪ V') (J ∩ J') (n + n')
Proof
  rw[part_ok_def]
  >- (
    fs[depends_on_def,agree_on_def]>>
    metis_tac[IN_UNION])
  >- metis_tac[]
  >- metis_tac[]>>
  `(V ∪ V') ∩ X = V' ∩ X` by (
    fs[EXTENSION]>>
    metis_tac[])>>
  simp[]>>
  DEP_REWRITE_TAC [GSYM CARD_UNION_DISJOINT]>>
  simp[FINITE_models]>>
  conj_tac
  >- (
    simp[DISJOINT_ALT,IN_models,PULL_EXISTS,INTER_fun,agree_on_def]>>
    metis_tac[IN_INTER])>>
  AP_TERM_TAC>>
  rw[Once EXTENSION,IN_models]>>
  metis_tac[]
QED

(***
  Nodes
 ***)

Theorem part_ok_EVERY:
  ∀xs.
  (∀x. MEM x xs ⇒ part_ok X holds (λw. P w x) (V x) (J x) (n x)) ∧
  all_disjoint (MAP V xs) ⇒
  part_ok X holds (λw. EVERY (P w) xs)
    (BIGUNION (set (MAP V xs))) (BIGUNION (set (MAP J xs)))
    (FOLDR (λx m. n x * m) 1 xs)
Proof
  Induct>>
  rw[all_disjoint_CONS]
  >- simp[part_ok_T]>>
  ho_match_mp_tac part_ok_CONJ>>
  simp[]>>
  gvs[EVERY_MEM]
QED

Theorem BIGUNION_singletons:
  BIGUNION (set (MAP (λx. {f x}) xs)) = set (MAP f xs)
Proof
  Induct_on`xs`>>
  simp[INSERT_UNION_EQ]
QED

Theorem BIGUNION_empties:
  BIGUNION (set (MAP (λx. {}) xs)) = {}
Proof
  Cases_on`xs`>>
  simp[EXTENSION,MEM_MAP]>>
  metis_tac[]
QED

Theorem FOLDR_const:
  FOLDR (λx m. m) n xs = n
Proof
  Induct_on`xs`>>
  simp[]
QED

Theorem part_ok_And:
  (∀c. MEM c cs ⇒
    part_ok X holds (λw. sat w ns c) (vars ns c) (J c) (n c)) ∧
  (∀l j w. MEM l us ∧ j ∈ occ l ∧ satisfies_lit w l ⇒ holds j w) ∧
  decomposable_node ns (And cs us fs) ⇒
  part_ok X holds
    (λw. node_val (bool_alg w) (sat w ns) (And cs us fs))
    (node_vars (vars ns) (And cs us fs))
    (BIGUNION (set (MAP J cs)) ∪ BIGUNION (set (MAP occ us)))
    (FOLDR (λc m. n c * m) 1 cs *
      FOLDR (λv m. (if v ∈ X then 2 else 1) * m) 1 fs)
Proof
  rw[decomposable_node_def,all_disjoint_APPEND]>>
  `part_ok X holds (λw. EVERY (sat w ns) cs)
    (BIGUNION (set (MAP (vars ns) cs))) (BIGUNION (set (MAP J cs)))
    (FOLDR (λc m. n c * m) 1 cs)` by (
    ho_match_mp_tac part_ok_EVERY>>
    simp[])>>
  `part_ok X holds (λw. EVERY (satisfies_lit w) us)
    (BIGUNION (set (MAP (λl. {var_lit l}) us))) (BIGUNION (set (MAP occ us)))
    (FOLDR (λl m. 1 * m) 1 us)` by (
    ho_match_mp_tac part_ok_EVERY>>
    rw[]>>
    irule part_ok_lit>>
    metis_tac[])>>
  `part_ok X holds (λw. EVERY (λv. T) fs)
    (BIGUNION (set (MAP (λv. {v}) fs))) (BIGUNION (set (MAP (λv. {}) fs)))
    (FOLDR (λv m. (if v ∈ X then 2 else 1) * m) 1 fs)` by (
    ho_match_mp_tac part_ok_EVERY>>
    simp[part_ok_free])>>
  `part_ok X holds
    (λw. (EVERY (sat w ns) cs ∧ EVERY (satisfies_lit w) us) ∧
      EVERY (λv. T) fs)
    ((BIGUNION (set (MAP (vars ns) cs)) ∪
      BIGUNION (set (MAP (λl. {var_lit l}) us))) ∪
      BIGUNION (set (MAP (λv. {v}) fs)))
    ((BIGUNION (set (MAP J cs)) ∪ BIGUNION (set (MAP occ us))) ∪
      BIGUNION (set (MAP (λv. {}) fs)))
    ((FOLDR (λc m. n c * m) 1 cs * FOLDR (λl m. 1 * m) 1 us) *
      FOLDR (λv m. (if v ∈ X then 2 else 1) * m) 1 fs)` by (
    ho_match_mp_tac part_ok_CONJ>>
    rpt conj_tac
    >- (
      ho_match_mp_tac part_ok_CONJ>>
      rpt conj_tac
      >- first_assum ACCEPT_TAC
      >- first_assum ACCEPT_TAC>>
      simp[])
    >- first_assum ACCEPT_TAC>>
    simp[]>>
    metis_tac[])>>
  pop_assum mp_tac>>
  simp[sat_node,node_vars_def,BIGUNION_singletons,BIGUNION_empties,
    FOLDR_const]
QED

Theorem arc_And:
  arc_val (bool_alg w) f (ls,c) = node_val (bool_alg w) f (And [c] ls []) ∧
  arc_vars g (ls,c) = node_vars g (And [c] ls [])
Proof
  simp[bool_alg_lit_alg,arc_val_lit_alg,node_val_lit_alg,arc_vars_def,
    node_vars_def]>>
  metis_tac[CONJ_COMM,UNION_COMM]
QED

Theorem decomposable_arcs:
  decomposable_node ns (Or arcs) ⇔
  ∀ls c. MEM (ls,c) arcs ⇒ decomposable_node ns (And [c] ls [])
Proof
  simp[decomposable_node_def,EVERY_MEM,FORALL_PROD,all_disjoint_APPEND,
    all_disjoint_CONS]>>
  metis_tac[DISJOINT_SYM]
QED

(* Two lists of literals have opposite literals of a variable in X *)
Definition opposite_def:
  opposite X ls ls' ⇔
  ∃l l'. MEM l ls ∧ MEM l' ls' ∧ l ≠ l' ∧ var_lit l = var_lit l' ∧
    var_lit l ∈ X
End

Definition all_opposite_def:
  (all_opposite X [] ⇔ T) ∧
  (all_opposite X ((ls,c)::arcs) ⇔
    EVERY (λ(ls',c'). opposite X ls ls') arcs ∧ all_opposite X arcs)
End

(* Models of two arcs with opposite literals differ on a variable in X *)
Theorem opposite_arc_val:
  opposite X ls ls' ∧
  arc_val (bool_alg w) f (ls,c) ∧ arc_val (bool_alg w') f' (ls',c') ⇒
  ∃x. x ∈ arc_vars g (ls,c) ∧ x ∈ X ∧ (w x ⇎ w' x)
Proof
  rw[opposite_def,bool_alg_lit_alg,arc_val_lit_alg,EVERY_MEM,arc_vars_def,
    MEM_MAP]>>
  res_tac>>
  qexists_tac`var_lit l`>>
  Cases_on`l`>>
  Cases_on`l'`>>
  gvs[satisfies_lit_def]>>
  metis_tac[var_lit_def]
QED

Theorem node_val_Or:
  node_val (bool_alg w) f (Or arcs) ⇔ EXISTS (arc_val (bool_alg w) f) arcs
Proof
  simp[node_val_def,alg_sum_bool_alg,EXISTS_MAP,SF ETA_ss]
QED

Theorem part_ok_Or:
  ∀arcs.
  arcs ≠ [] ∧
  (∀a. MEM a arcs ⇒
    part_ok X holds (λw. arc_val (bool_alg w) (sat w ns) a)
      (arc_vars (vars ns) a) (J a) (n a) ∧
    arc_vars (vars ns) a ∩ X = V) ∧
  all_opposite X arcs ⇒
  deterministic_node X ns (Or arcs) ∧
  node_vars (vars ns) (Or arcs) ∩ X = V ∧
  part_ok X holds
    (λw. node_val (bool_alg w) (sat w ns) (Or arcs))
    (node_vars (vars ns) (Or arcs))
    (BIGINTER (set (MAP J arcs))) (SUM (MAP n arcs))
Proof
  simp[node_val_Or,deterministic_node_def,node_vars_def]>>
  Induct>>
  simp[]>>
  gen_tac>>
  strip_tac>>
  rename1`all_opposite X (a::arcs)`>>
  `∃ls c. a = (ls,c)` by metis_tac[PAIR]>>
  gvs[all_opposite_def]>>
  Cases_on`arcs = []`
  >- (
    gvs[all_disjoint_CONS]>>
    fs[SF ETA_ss])>>
  gvs[SF DNF_ss]>>
  rpt conj_tac
  >- (
    simp[all_disjoint_CONS,MEM_MAP,PULL_EXISTS,FORALL_PROD]>>
    gvs[EVERY_MEM,FORALL_PROD]>>
    qx_genl_tac [`ls'`,`c'`]>>
    strip_tac>>
    first_x_assum drule>>
    simp[DISJOINT_ALT,IN_models,PULL_EXISTS,INTER_fun,agree_on_def]>>
    rw[]>>
    CCONTR_TAC>>
    gvs[]>>
    drule_all opposite_arc_val>>
    metis_tac[])
  >- (
    fs[EXTENSION]>>
    metis_tac[])>>
  ho_match_mp_tac part_ok_DISJ>>
  simp[]>>
  rpt gen_tac>>
  simp[EXISTS_MEM,EXISTS_PROD]>>
  strip_tac>>
  gvs[EVERY_MEM,FORALL_PROD]>>
  qpat_x_assum`∀ls' c'. _ ⇒ opposite _ _ _` drule>>
  strip_tac>>
  drule_all opposite_arc_val>>
  simp[GSYM CONJ_ASSOC]
QED

(* A variable that a part may not mention *)
Theorem part_ok_add_var:
  part_ok X holds P V J n ⇒
  part_ok X holds P (x INSERT V) J (if x ∈ X ∧ x ∉ V then 2 * n else n)
Proof
  strip_tac>>
  Cases_on`x ∈ V`
  >- fs[ABSORPTION_RWT]>>
  `part_ok X holds (λw. P w ∧ T) (V ∪ {x}) (J ∪ {})
    (n * if x ∈ X then 2 else 1)` by (
    ho_match_mp_tac part_ok_CONJ>>
    simp[part_ok_free])>>
  pop_assum mp_tac>>
  `V ∪ {x} = x INSERT V` by (rw[EXTENSION]>>metis_tac[])>>
  Cases_on`x ∈ X`>>
  simp[SF ETA_ss]
QED

(***
  Hidden variables: with the literals of the variables outside X read as
  true, a decomposable circuit is true exactly when the assignment to X
  extends to a model
 ***)

Definition shown_sat_def:
  shown_sat X w ns r ⇔
  eval (lit_alg (λl. var_lit l ∈ X ⇒ satisfies_lit w l)) ns r
End

(* The condition P on the variables V can be met without changing w on X or
  outside V *)
Definition extends_def:
  extends X w P V ⇔
  depends_on P V ∧
  ∃w'. (∀x. x ∈ X ∨ x ∉ V ⇒ (w' x ⇔ w x)) ∧ P w'
End

Theorem extends_lit:
  (var_lit l ∈ X ⇒ satisfies_lit w l) ⇒
  extends X w (λw. satisfies_lit w l) {var_lit l}
Proof
  rw[extends_def,depends_on_lit]>>
  Cases_on`satisfies_lit w l`
  >- metis_tac[]>>
  qexists_tac`λx. if x = var_lit l then ¬w x else w x`>>
  Cases_on`l`>>
  gvs[satisfies_lit_def]>>
  metis_tac[]
QED

Theorem extends_SUBSET:
  extends X w P V ∧ V ⊆ V' ⇒ extends X w P V'
Proof
  rw[extends_def]
  >- metis_tac[depends_on_SUBSET]>>
  metis_tac[SUBSET_DEF]
QED

Theorem extends_CONJ:
  extends X w P V ∧ extends X w Q V' ∧ DISJOINT V V' ⇒
  extends X w (λw. P w ∧ Q w) (V ∪ V')
Proof
  rw[extends_def]
  >- (
    ho_match_mp_tac depends_on_CONJ>>
    metis_tac[depends_on_SUBSET,SUBSET_UNION])>>
  rename1`P w1`>>
  rename1`Q w2`>>
  qexists_tac`λx. if x ∈ V then w1 x else w2 x`>>
  rw[]>>
  simp[]
  >- (
    qpat_x_assum`depends_on P _`
      (qspecl_then [`w1`,`λx. if x ∈ V then w1 x else w2 x`] mp_tac o
        SRULE [depends_on_def,agree_on_def])>>
    simp[])>>
  qpat_x_assum`depends_on Q _`
    (qspecl_then [`w2`,`λx. if x ∈ V then w1 x else w2 x`] mp_tac o
      SRULE [depends_on_def,agree_on_def])>>
  fs[DISJOINT_DEF,EXTENSION]>>
  metis_tac[]
QED

Theorem extends_EVERY:
  ∀xs.
  (∀x. MEM x xs ⇒ extends X w (λw. P w x) (V x)) ∧
  all_disjoint (MAP V xs) ⇒
  extends X w (λw. EVERY (P w) xs) (BIGUNION (set (MAP V xs)))
Proof
  Induct>>
  rw[all_disjoint_CONS]
  >- (
    simp[extends_def,depends_on_T]>>
    metis_tac[])>>
  ho_match_mp_tac extends_CONJ>>
  simp[]>>
  gvs[EVERY_MEM]
QED

Theorem extends_And:
  decomposable_node ns (And cs us fs) ∧
  (∀c. MEM c cs ⇒ extends X w (λw. sat w ns c) (vars ns c)) ∧
  (∀l. MEM l us ∧ var_lit l ∈ X ⇒ satisfies_lit w l) ⇒
  extends X w (λw. node_val (bool_alg w) (sat w ns) (And cs us fs))
    (node_vars (vars ns) (And cs us fs))
Proof
  rw[decomposable_node_def,all_disjoint_APPEND,sat_node]>>
  irule extends_SUBSET>>
  qexists_tac`BIGUNION (set (MAP (vars ns) cs)) ∪
    BIGUNION (set (MAP (λl. {var_lit l}) us))`>>
  conj_tac
  >- (
    simp[node_vars_def,BIGUNION_singletons]>>
    simp[SUBSET_DEF])>>
  ho_match_mp_tac extends_CONJ>>
  rpt conj_tac
  >- (
    ho_match_mp_tac extends_EVERY>>
    simp[])
  >- (
    ho_match_mp_tac extends_EVERY>>
    rw[]>>
    irule extends_lit>>
    metis_tac[])>>
  simp[]>>
  metis_tac[]
QED

Theorem extends_mono:
  extends X w P V ∧ (∀w. P w ⇒ Q w) ∧ depends_on Q V' ∧ V ⊆ V' ⇒
  extends X w Q V'
Proof
  rw[extends_def]>>
  metis_tac[SUBSET_DEF]
QED

Theorem shown_sat_extends:
  ∀ns r.
  decomposable ns r ∧ shown_sat X w ns r ⇒
  extends X w (λw. sat w ns r) (vars ns r)
Proof
  Induct
  >- simp[shown_sat_def,eval_def,lit_alg_def]>>
  simp[FORALL_PROD]>>
  qx_genl_tac [`i`,`nd`,`r`]>>
  Cases_on`i ≠ r`
  >- gvs[decomposable_def,every_node_def,shown_sat_def,eval_def,vars_def,
      sat_CONS]>>
  qspecl_then [`(i,nd)::ns`,`r`] mp_tac depends_on_sat>>
  gvs[decomposable_def,every_node_def,shown_sat_def,eval_def,vars_def,
    sat_CONS,SF ETA_ss]>>
  rw[]>>
  Cases_on`nd`
  >- (
    irule extends_And>>
    gvs[node_val_lit_alg,EVERY_MEM])>>
  gvs[node_val_lit_alg,EXISTS_MEM,EXISTS_PROD]>>
  rename1`MEM (ls,c) arcs`>>
  `extends X w (λw. node_val (bool_alg w) (sat w ns) (And [c] ls []))
    (node_vars (vars ns) (And [c] ls []))` by (
    irule extends_And>>
    gvs[decomposable_arcs,EVERY_MEM,MEM_MAP,PULL_EXISTS]>>
    first_x_assum irule>>
    simp[]>>
    first_x_assum drule>>
    simp[])>>
  `∀w. node_val (bool_alg w) (sat w ns) (And [c] ls []) ⇒
    node_val (bool_alg w) (sat w ns) (Or arcs)` by (
    simp[node_val_Or,EXISTS_MEM,GSYM arc_And]>>
    metis_tac[])>>
  `node_vars (vars ns) (And [c] ls []) ⊆ node_vars (vars ns) (Or arcs)` by (
    simp[GSYM arc_And]>>
    simp[node_vars_def,SUBSET_DEF,MEM_MAP,PULL_EXISTS]>>
    metis_tac[])>>
  drule_at (Pos last) extends_mono>>
  disch_then ho_match_mp_tac>>
  first_assum (irule_at Any)>>
  simp[]
QED
