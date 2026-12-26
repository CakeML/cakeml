(*
  Counting statement syntax, semantics, parser, counter
*)
Theory count_stmt
Ancestors
  mlint mlsexp result_monad combinatorics pb_misc
Libs
  preamble

(*
  Counting statements describe a multiset of mappings
    finite maps 'd |-> 'r
  They have a DAG-like structure, indexed by 'a.
*)

Datatype:
  node =
    Cube (('d # 'r) list)
  | And ('a list)
  | Or ('a list)
  | Distinct ('d list) ('r list)
End

Type stmt[pp] = ``:('a # ('a, 'd, 'r) node) list``;

(* General helpers *)
Definition BAG_CROSS_def:
  BAG_CROSS b1 b2 = λ(x,y). (b1 x):num * b2 y
End

Definition BAG_MAP2_def:
  BAG_MAP2 f b1 b2 =
    BAG_IMAGE (UNCURRY f) (BAG_CROSS b1 b2)
End

(* The multiset of finite maps described at node n *)
Definition fassgs_def:
  (fassgs [] n = {||}) ∧
  (fassgs (x::xs) n =
    let (n',nd) = x in
    if n = n'
    then
      case nd of
        Cube ys => {| alist_to_fmap ys |}
      | And ns =>
          FOLDR (BAG_MAP2 FUNION) {| FEMPTY |} (MAP (fassgs xs) ns)
      | Or ns =>
          FOLDR $⊎ {||} (MAP (fassgs xs) ns)
      | Distinct us ts =>
          BAG_OF_SET {f | FDOM f = set us ∧ INJ (FAPPLY f) (set us) (set ts)}
    else
      fassgs xs n)
End

(* Additionally, we are given a top-level domain and range dr
  'd |-> 'r set which restricts the maps. *)
Definition fassgs_dom_def:
  fassgs_dom dr = {f | fmap_rel $IN f dr}
End

(* Given a root node, this is the full semantics. *)
Definition stmt_sem_def:
  stmt_sem dr xs r =
    BAG_FILTER (fassgs_dom dr) (fassgs xs r)
End

Definition flookup_default_def:
  flookup_default d f k =
    case FLOOKUP f k of NONE => d
    | SOME v => v
End

(* The count of assignments *)
Definition count_fassgs_def:
  (count_fassgs [] = FEMPTY) ∧
  (count_fassgs (x::xs) =
    let cs = count_fassgs xs in
    let (n,nd) = x in
    let c =
      case nd of
        Cube ys => 1
      | And ns =>
        let ls = MAP (flookup_default 0 cs) ns in
          PROD ls
      | Or ns =>
        let ls = MAP (flookup_default 0 cs) ns in
          SUM ls
      | Distinct us ts =>
          CARD (set ts) arrange CARD (set us)
    in
      cs |+ (n,c))
End

Theorem count_fassgs_FDOM:
  ∀xs.
  FDOM (count_fassgs xs) =
    set (MAP FST xs)
Proof
  Induct>>rw[count_fassgs_def]>>
  pairarg_tac>>rw[]
QED

Theorem flookup_default_FEMPTY[simp]:
  flookup_default d FEMPTY k = d
Proof
  rw[flookup_default_def]
QED

Theorem flookup_default_FUPDATE:
  flookup_default d (f |+ (n,v)) k =
    if n = k then v
    else flookup_default d f k
Proof
  rw[flookup_default_def,FLOOKUP_UPDATE]
QED

Theorem BAG_CARD_BAG_IMAGE:
  FINITE_BAG b ⇒ BAG_CARD (BAG_IMAGE f b) = BAG_CARD b
Proof
  Induct_on ‘b’ using STRONG_FINITE_BAG_INDUCT >>
  simp[BAG_CARD_THM]
QED

Theorem SET_OF_BAG_BAG_CROSS:
  SET_OF_BAG (BAG_CROSS b1 b2) =
    SET_OF_BAG b1 × SET_OF_BAG b2
Proof
  simp[BAG_CROSS_def,SET_OF_BAG,BAG_IN,EXTENSION,BAG_INN,FORALL_PROD]>>
  rw[]>>
  Cases_on`b1 p_1`>>rw[]>>
  Cases_on`b2 p_2`>>rw[ADD1]
QED

Theorem FINITE_BAG_BAG_CROSS:
  FINITE_BAG b1 ∧ FINITE_BAG b2 ⇒
  FINITE_BAG (BAG_CROSS b1 b2)
Proof
  metis_tac[FINITE_SET_OF_BAG, FINITE_CROSS,SET_OF_BAG_BAG_CROSS]
QED

Theorem FINITE_BAG_BAG_MAP2:
  FINITE_BAG b1 ∧ FINITE_BAG b2 ⇒
  FINITE_BAG (BAG_MAP2 f b1 b2)
Proof
  rw[BAG_MAP2_def]>>
  metis_tac[BAG_IMAGE_FINITE,FINITE_BAG_BAG_CROSS]
QED

Theorem BAG_CROSS_EMPTY[simp]:
  BAG_CROSS {||} b = {||} ∧ BAG_CROSS b {||} = {||}
Proof
  simp[BAG_CROSS_def,EMPTY_BAG,FUN_EQ_THM,FORALL_PROD]
QED

Theorem BAG_CROSS_BAG_INSERT_L:
  BAG_CROSS (BAG_INSERT e b1) b2 = BAG_CROSS {|e|} b2 ⊎ BAG_CROSS b1 b2
Proof
  rw[BAG_CROSS_def,BAG_INSERT,BAG_UNION,EMPTY_BAG,FUN_EQ_THM,FORALL_PROD]>>
  rw[]
QED

Theorem BAG_CROSS_SING_BAG_INSERT:
  BAG_CROSS {|e|} (BAG_INSERT y b) = BAG_INSERT (e,y) (BAG_CROSS {|e|} b)
Proof
  rw[BAG_CROSS_def,BAG_INSERT,EMPTY_BAG,FUN_EQ_THM,FORALL_PROD]>>
  rw[]>>
  fs[]
QED

Theorem BAG_CARD_BAG_CROSS_SING:
  FINITE_BAG b ⇒ BAG_CARD (BAG_CROSS {|e|} b) = BAG_CARD b
Proof
  Induct_on ‘b’ using STRONG_FINITE_BAG_INDUCT>>
  simp[BAG_CROSS_SING_BAG_INSERT,BAG_CARD_THM,FINITE_BAG_BAG_CROSS]
QED

Theorem BAG_CARD_BAG_CROSS:
  FINITE_BAG b1 ∧ FINITE_BAG b2 ⇒
  BAG_CARD (BAG_CROSS b1 b2) = BAG_CARD b1 * BAG_CARD b2
Proof
  strip_tac>>
  Induct_on ‘b1’ using STRONG_FINITE_BAG_INDUCT>>
  rw[]>>
  simp[Once BAG_CROSS_BAG_INSERT_L,BAG_CARD_THM,FINITE_BAG_BAG_CROSS,
       BAG_CARD_BAG_CROSS_SING,RIGHT_ADD_DISTRIB]
QED

Theorem BAG_CARD_BAG_MAP2:
  FINITE_BAG b1 ∧ FINITE_BAG b2 ⇒
  BAG_CARD (BAG_MAP2 f b1 b2) =
  BAG_CARD b1 * BAG_CARD b2
Proof
  rw[BAG_MAP2_def]>>
  DEP_REWRITE_TAC[BAG_CARD_BAG_IMAGE]>>
  simp[BAG_CARD_BAG_CROSS,FINITE_BAG_BAG_CROSS]
QED

Theorem BAG_IN_BAG_CROSS:
  BAG_IN (x,y) (BAG_CROSS b1 b2) ⇔ BAG_IN x b1 ∧ BAG_IN y b2
Proof
  once_rewrite_tac[GSYM IN_SET_OF_BAG]>>
  rewrite_tac[SET_OF_BAG_BAG_CROSS,IN_CROSS,FST,SND]
QED

Theorem BAG_IN_BAG_MAP2:
  BAG_IN x (BAG_MAP2 f b1 b2) ⇒ ∃y z. x = f y z ∧ BAG_IN y b1 ∧ BAG_IN z b2
Proof
  rw[BAG_MAP2_def]>>
  drule BAG_IN_BAG_IMAGE_IMP>>
  rw[]>>
  PairCases_on ‘y’>>
  gs[BAG_IN_BAG_CROSS]>>
  metis_tac[]
QED

Theorem BAG_OF_SET_CROSS:
  BAG_OF_SET (A × B) = BAG_CROSS (BAG_OF_SET A) (BAG_OF_SET B)
Proof
  simp[BAG_OF_SET,BAG_CROSS_def,FUN_EQ_THM,FORALL_PROD]>>
  rw[]>>gvs[]
QED

Theorem BAG_IMAGE_PAIR_MAP_BAG_CROSS_SING:
  FINITE_BAG b ⇒
  BAG_IMAGE (f ## g) (BAG_CROSS {|e|} b) = BAG_CROSS {|f e|} (BAG_IMAGE g b)
Proof
  Induct_on ‘b’ using STRONG_FINITE_BAG_INDUCT>>
  simp[BAG_CROSS_SING_BAG_INSERT,FINITE_BAG_BAG_CROSS]
QED

Theorem BAG_IMAGE_PAIR_MAP_BAG_CROSS:
  FINITE_BAG b1 ∧ FINITE_BAG b2 ⇒
  BAG_IMAGE (f ## g) (BAG_CROSS b1 b2) =
  BAG_CROSS (BAG_IMAGE f b1) (BAG_IMAGE g b2)
Proof
  strip_tac>>
  Induct_on ‘b1’ using STRONG_FINITE_BAG_INDUCT>>
  rw[]>>
  simp[Once BAG_CROSS_BAG_INSERT_L]>>
  DEP_REWRITE_TAC[BAG_IMAGE_FINITE_UNION]>>
  gs[FINITE_BAG_BAG_CROSS,BAG_IMAGE_PAIR_MAP_BAG_CROSS_SING]>>
  CONV_TAC (RHS_CONV (REWR_CONV BAG_CROSS_BAG_INSERT_L))>>
  REFL_TAC
QED

Theorem FINITE_BAG_FOLDR:
  ∀es.
  FINITE_BAG d ∧ EVERY P es ∧
  (∀h e. FINITE_BAG h ∧ P e ⇒
    FINITE_BAG (f e h)) ⇒
  FINITE_BAG (FOLDR f d es)
Proof
  Induct>>rw[]>>
  fs[]
QED

Theorem FINITE_FDOM_FRANGE:
  ∀s. FINITE s ⇒ FINITE t ⇒
  FINITE {f | FDOM f = s ∧ FRANGE f ⊆ t}
Proof
  Induct_on`FINITE`>>rw[]
  >- (
    irule SUBSET_FINITE>>
    qexists_tac`{FEMPTY}`>>
    simp[SUBSET_DEF,FDOM_EQ_EMPTY])>>
  irule SUBSET_FINITE>>
  qexists_tac`IMAGE (λ(v,g). g |+ (e,v)) (t × {f | FDOM f = s ∧ FRANGE f ⊆ t})`>>
  simp[SUBSET_DEF,EXISTS_PROD]>>
  rw[]>>
  qexistsl_tac[`x ' e`,`x \\ e`]>>
  rw[]
  >- simp[FUPDATE_ELIM]
  >- gvs[IN_FRANGE,PULL_EXISTS]
  >- (rw[EXTENSION]>>metis_tac[])>>
  metis_tac[FRANGE_DOMSUB_SUBSET,SUBSET_DEF]
QED

Theorem FINITE_FDOM_INJ:
  FINITE s ∧ FINITE t ⇒
  FINITE {f | FDOM f = s ∧ INJ (FAPPLY f) s t}
Proof
  rw[]>>
  irule SUBSET_FINITE>>
  qexists_tac`{f | FDOM f = s ∧ FRANGE f ⊆ t}`>>
  simp[FINITE_FDOM_FRANGE,SUBSET_DEF,INJ_DEF,IN_FRANGE,PULL_EXISTS]
QED

Theorem FUNION_EQ_DISJOINT:
  FDOM a ⊆ s ∧ FDOM a' ⊆ s ∧ FDOM b ⊆ t ∧ FDOM b' ⊆ t ∧ DISJOINT s t ∧
  FUNION a b = FUNION a' b' ⇒
  a = a' ∧ b = b'
Proof
  rw[fmap_eq_flookup]>>
  first_x_assum (qspec_then ‘x’ mp_tac)>>
  gvs[FLOOKUP_FUNION,SUBSET_DEF,IN_DISJOINT,FLOOKUP_DEF]>>
  rw[]>>
  metis_tac[]
QED

Theorem arrange_SUC:
  n arrange SUC k = (n - k) * (n arrange k)
Proof
  Cases_on`n = 0`
  >- simp[arrange_0_n]>>
  simp[arrange_formula,FACT,ADD1]>>
  ‘(k + 1) * binomial n (k + 1) = (n - k) * binomial n k’
    by simp[binomial_right_eqn]>>
  metis_tac[MULT_ASSOC,MULT_COMM]
QED

Theorem CARD_dep_pairs:
  ∀A. FINITE A ⇒
  (∀a. a ∈ A ⇒ FINITE (B a) ∧ CARD (B a) = c) ⇒
  FINITE {(a,b) | a ∈ A ∧ b ∈ B a} ∧
  CARD {(a,b) | a ∈ A ∧ b ∈ B a} = c * CARD A
Proof
  Induct_on`FINITE`>>rw[]>>
  ‘{(a,b) | (a = e ∨ a ∈ A) ∧ b ∈ B a} =
     IMAGE (λb. (e,b)) (B e) ∪ {(a,b) | a ∈ A ∧ b ∈ B a}’
    by (simp[EXTENSION,FORALL_PROD]>>metis_tac[])>>
  ‘FINITE {(a,b) | a ∈ A ∧ b ∈ B a} ∧
   CARD {(a,b) | a ∈ A ∧ b ∈ B a} = c * CARD A’ by metis_tac[]>>
  simp[CARD_UNION_DISJOINT,CARD_IMAGE_INJ,IN_DISJOINT,FORALL_PROD,MULT_SUC]
QED

Theorem CARD_FDOM_INJ:
  ∀s. FINITE s ⇒ FINITE t ⇒
  CARD {f | FDOM f = s ∧ INJ (FAPPLY f) s t} = CARD t arrange CARD s
Proof
  Induct_on`FINITE`>>rw[]
  >- (
    ‘{f | FDOM f = ∅} = {FEMPTY}’ by simp[EXTENSION,FDOM_EQ_EMPTY]>>
    simp[arrange_n_0])>>
  qabbrev_tac‘A = {f | FDOM f = s ∧ INJ (FAPPLY f) s t}’>>
  ‘{f | FDOM f = e INSERT s ∧ INJ (FAPPLY f) (e INSERT s) t} =
   IMAGE (λ(g,v). g |+ (e,v)) {(g,v) | g ∈ A ∧ v ∈ t DIFF FRANGE g}’
    by (
      qpat_x_assum ‘FINITE t ⇒ _’ kall_tac>>
      simp[Once EXTENSION,EXISTS_PROD,Abbr`A`]>>
      rw[EQ_IMP_THM]
      >- (
        qexistsl_tac[`x \\ e`,`x ' e`]>>
        rw[]
        >- simp[FUPDATE_ELIM]
        >- simp[DELETE_INSERT,DELETE_NON_ELEMENT_RWT]
        >- (gvs[INJ_DEF,DOMSUB_FAPPLY_THM]>>rw[]>>metis_tac[])
        >- fs[INJ_DEF]>>
        gvs[INJ_DEF,IN_FRANGE,DOMSUB_FAPPLY_THM]>>
        rw[]>>
        metis_tac[])
      >- simp[]>>
      gvs[INJ_DEF,FAPPLY_FUPDATE_THM,IN_FRANGE]>>
      rw[]>>
      metis_tac[])>>
  ‘FINITE {(g,v) | g ∈ A ∧ v ∈ t DIFF FRANGE g} ∧
   CARD {(g,v) | g ∈ A ∧ v ∈ t DIFF FRANGE g} = (CARD t - CARD s) * CARD A’
    by (
      ho_match_mp_tac (SIMP_RULE bool_ss [AND_IMP_INTRO] CARD_dep_pairs)>>
      simp[Abbr`A`,FINITE_FDOM_INJ]>>
      rw[]>>
      ‘t ∩ FRANGE g = FRANGE g’
        by (fs[INJ_DEF,EXTENSION,IN_FRANGE]>>metis_tac[])>>
      ‘FRANGE g = IMAGE (FAPPLY g) (FDOM g)’
        by (simp[EXTENSION,IN_FRANGE]>>metis_tac[])>>
      fs[INJ_DEF,CARD_IMAGE_INJ])>>
  qpat_x_assum ‘_ = IMAGE _ _’ SUBST1_TAC>>
  DEP_REWRITE_TAC[CARD_IMAGE_INJ]>>
  simp[arrange_SUC,FORALL_PROD]>>
  rpt gen_tac>>strip_tac>>
  ‘p_2 = p_2' ∧ p_1 \\ e = p_1' \\ e’
    by metis_tac[FAPPLY_FUPDATE,DOMSUB_FUPDATE]>>
  gvs[Abbr`A`,DOMSUB_NOT_IN_DOM]
QED

Theorem FINITE_BAG_fassgs:
  ∀xs h.
  FINITE_BAG (fassgs xs h)
Proof
  Induct>>rw[fassgs_def]>>
  pairarg_tac>>fs[]>>
  rw[]>>
  Cases_on`nd`
  >~[`Cube ys`]
  >- simp[]
  >~[`And ns`]
  >- (
    simp[]>> irule FINITE_BAG_FOLDR>>
    simp[]>>
    qexists_tac`FINITE_BAG`>>
    simp[EVERY_MAP,FINITE_BAG_BAG_MAP2])
  >~[`Or ns`]
  >- (
    simp[]>> irule FINITE_BAG_FOLDR>>
    simp[]>>
    qexists_tac`FINITE_BAG`>>
    simp[EVERY_MAP])
  >~[`Distinct us ts`]
  >- simp[FINITE_FDOM_INJ]
QED

Theorem count_fassgs_correct:
  ∀xs r.
  flookup_default 0 (count_fassgs xs) r =
    BAG_CARD (fassgs xs r)
Proof
  Induct>>rw[fassgs_def,count_fassgs_def]>>
  pairarg_tac>>fs[]>>
  rw[flookup_default_FUPDATE]>>
  Cases_on`nd`
  >~[`Cube ys`]
  >- simp[BAG_CARD_THM]
  >~[`And ns`]
  >- (
    simp[]>>
    Induct_on`ns`>>
    simp[BAG_CARD_THM]>>
    rw[]>>
    DEP_REWRITE_TAC[BAG_CARD_BAG_MAP2]>>
    simp[FINITE_BAG_fassgs]>>
    irule FINITE_BAG_FOLDR>>simp[]>>
    qexists_tac`FINITE_BAG`>>
    rw[EVERY_MEM,MEM_MAP]>>
    metis_tac[FINITE_BAG_BAG_MAP2,FINITE_BAG_fassgs])
  >~[`Or ns`]
  >- (
    simp[]>>
    Induct_on`ns`>>
    simp[BAG_CARD_THM]>>
    rw[]>>
    DEP_REWRITE_TAC[BAG_CARD_UNION]>>
    simp[FINITE_BAG_fassgs]>>
    irule FINITE_BAG_FOLDR>>simp[]>>
    qexists_tac`FINITE_BAG`>>
    rw[EVERY_MEM,MEM_MAP]>>
    metis_tac[FINITE_BAG_fassgs])
  >~[`Distinct us ts`]
  >- simp[BAG_CARD_BAG_OF_SET,FINITE_FDOM_INJ,CARD_FDOM_INJ]
QED

(* This computes and checks that the scopes are well-defined *)
Definition scope_fassgs_def:
  (scope_fassgs [] = SOME FEMPTY) ∧
  (scope_fassgs (x::xs) =
    case scope_fassgs xs of NONE => NONE
    | SOME cs =>
    let (n,nd) = x in
    case nd of
      Cube ys =>
        SOME (cs |+ (n, set (MAP FST ys)))
    | And ns =>
      if EVERY (λc. c ∈ FDOM cs) ns
      then
        let ds = MAP (λc. cs ' c) ns in
        if (∀i j. i < j ∧ j < LENGTH ds ⇒ DISJOINT (EL i ds) (EL j ds))
        then
          SOME (cs |+ (n, BIGUNION (set ds)))
        else NONE
      else NONE
    | Or ns =>
      if EVERY (λc. c ∈ FDOM cs) ns
      then
        let ds = MAP (λc. cs ' c) ns in
          case ds of
            [] => NONE
          | d::ds' =>
            if d ≠ {} ∧ EVERY ($= d) ds'
            then SOME (cs |+ (n,d))
            else NONE
      else NONE
    | Distinct us ts => SOME (cs |+ (n,set us))
  )
End

(* Node-local conditions: no variable is named twice, and
  every value given to a variable is in its range *)
Definition wf_node_def:
  wf_node (dr:'d |-> 'r set) (nd:('a,'d,'r) node) ⇔
    case nd of
      Cube ys =>
        ALL_DISTINCT (MAP FST ys) ∧
        ∀u t. MEM (u,t) ys ⇒ u ∈ FDOM dr ∧ t ∈ dr ' u
    | Distinct us ts =>
        ALL_DISTINCT us ∧
        ∀u t. MEM u us ∧ MEM t ts ⇒ u ∈ FDOM dr ∧ t ∈ dr ' u
    | _ => T
End

Definition wf_fassgs_def:
  wf_fassgs dr (xs:('a,'d,'r) stmt) r ⇔
    EVERY (wf_node dr o SND) xs ∧
    ALL_DISTINCT (MAP FST xs) ∧
    ∃cs. scope_fassgs xs = SOME cs ∧ r ∈ FDOM cs ∧ cs ' r = FDOM dr
End

Theorem scope_fassgs_cons:
  scope_fassgs ((n,nd)::xs) = SOME cs ⇒
  ∃cs'. scope_fassgs xs = SOME cs' ∧ ∀m. m ≠ n ⇒ cs ' m = cs' ' m
Proof
  simp[Once scope_fassgs_def,AllCaseEqs()]>>
  rw[]>>
  simp[FAPPLY_FUPDATE_THM]
QED

(* Set-based version of the semantics.
  Instead of just returning a multiset of fassgs,
    we return each fassg with a path: a finite map from
    each Or node passed through to the position of the
    child taken there *)

Definition insert_path_def:
  insert_path n i (f,s) = (f, s |+ (n,i))
End

Definition SET_MAP2_def:
  SET_MAP2 f b1 b2 =
    IMAGE (UNCURRY f) (b1 × b2)
End

Theorem BAG_IMAGE_SET_MAP2:
  FINITE A ∧ FINITE B ∧
  (∀a b a' b'.
    a ∈ A ∧ b ∈ B ∧ a' ∈ A ∧ b' ∈ B ∧ g a b = g a' b' ⇒ a = a' ∧ b = b') ∧
  (∀a b. h (g a b) = k (f1 a) (f2 b)) ⇒
  BAG_IMAGE h (BAG_OF_SET (SET_MAP2 g A B)) =
  BAG_MAP2 k (BAG_IMAGE f1 (BAG_OF_SET A)) (BAG_IMAGE f2 (BAG_OF_SET B))
Proof
  rw[SET_MAP2_def,BAG_MAP2_def]>>
  DEP_REWRITE_TAC[BAG_OF_SET_IMAGE_INJ]>>
  conj_tac
  >- (simp[FORALL_PROD]>>metis_tac[])>>
  DEP_REWRITE_TAC[GSYM BAG_IMAGE_COMPOSE]>>
  ‘h ∘ UNCURRY g = UNCURRY k ∘ (f1 ## f2)’
    by simp[FUN_EQ_THM,FORALL_PROD]>>
  pop_assum SUBST1_TAC>>
  simp[BAG_IMAGE_COMPOSE,BAG_OF_SET_CROSS,BAG_IMAGE_PAIR_MAP_BAG_CROSS,
       FINITE_BAG_BAG_CROSS]
QED

Definition path_fassgs_def:
  (path_fassgs [] n = {}) ∧
  (path_fassgs (x::xs) n =
    let (n',nd) = x in
    if n = n'
    then
      case nd of
        Cube ys => { (alist_to_fmap ys, FEMPTY) }
      | And ns =>
        let fls = MAP (path_fassgs xs) ns in
          FOLDR (SET_MAP2 (λ(f1,s1) (f2,s2). (FUNION f1 f2, FUNION s1 s2)))
            { (FEMPTY, FEMPTY) } fls
      | Or ns =>
        let fls = MAPi (λi c. IMAGE (insert_path n i) (path_fassgs xs c)) ns in
          BIGUNION (set fls)
      | Distinct us ts =>
        {(f, FEMPTY) | FDOM f = set us ∧ INJ (FAPPLY f) (set us) (set ts)}
    else
      path_fassgs xs n)
End

Theorem FINITE_path_fassgs:
  ∀xs h.
    FINITE (path_fassgs xs h)
Proof
  Induct>>rw[path_fassgs_def]>>
  pairarg_tac>>fs[]>>
  rw[]>>
  Cases_on`nd`
  >~[`Cube ys`]
  >- simp[]
  >~[`And ns`]
  >- (
    simp[]>>
    Induct_on`ns`>>rw[SET_MAP2_def])
  >~[`Or ns`]
  >- (
    rw[MEM_MAPi]>>
    metis_tac[IMAGE_FINITE])
  >~[`Distinct us ts`]
  >- (
    simp[]>>
    ‘{(f,FEMPTY:'a |-> num) | FDOM f = set us ∧ INJ (FAPPLY f) (set us) (set ts)} =
     IMAGE (λf. (f,FEMPTY))
       {f | FDOM f = set us ∧ INJ (FAPPLY f) (set us) (set ts)}’
      by simp[EXTENSION]>>
    simp[FINITE_FDOM_INJ])
QED

Theorem FDOM_SND_path_fassgs:
  ∀xs h f p.
    (f,p) ∈ path_fassgs xs h ⇒
    FDOM p ⊆ set (MAP FST xs)
Proof
  Induct>>rw[path_fassgs_def]>>
  pairarg_tac>>gvs[]>>
  reverse (Cases_on‘h' = n'’)>>gvs[]
  >- metis_tac[SUBSET_INSERT_RIGHT]>>
  Cases_on`nd`
  >~[`Cube ys`]
  >- gvs[]
  >~[`And ns`]
  >- (
    gvs[]>>
    ‘FDOM p ⊆ set (MAP FST xs)’ suffices_by metis_tac[SUBSET_INSERT_RIGHT]>>
    qpat_x_assum ‘_ ∈ FOLDR _ _ _’ mp_tac>>
    qid_spec_tac‘f’>>qid_spec_tac‘p’>>
    Induct_on‘ns’>>
    rw[SET_MAP2_def,EXISTS_PROD]>>
    simp[FDOM_FUNION,UNION_SUBSET]>>
    metis_tac[])
  >~[`Or ns`]
  >- (
    gvs[MEM_MAPi]>>
    rename1 ‘insert_path _ _ x’>>
    PairCases_on ‘x’>>
    gvs[insert_path_def]>>
    metis_tac[SUBSET_INSERT_RIGHT])
  >~[`Distinct us ts`]
  >- gvs[]
QED

Theorem FOLDR_SET_MAP2_paths:
  ∀ns f p.
    (∀c f p. MEM c ns ∧ (f,p) ∈ ps c ⇒
      FDOM f = D c ∧ ∀k. k ∈ FDOM p ⇒ E k ≠ ∅ ∧ E k ⊆ D c) ∧
    (f,p) ∈ FOLDR (SET_MAP2 (λ(f1,s1) (f2,s2). (f1 ⊌ f2,s1 ⊌ s2)))
              {(FEMPTY,FEMPTY)} (MAP ps ns) ⇒
    FDOM f = BIGUNION (set (MAP D ns)) ∧
    ∀k. k ∈ FDOM p ⇒ E k ≠ ∅ ∧ E k ⊆ BIGUNION (set (MAP D ns))
Proof
  Induct
  >- rw[]>>
  rpt gen_tac>>strip_tac>>
  gvs[SET_MAP2_def,EXISTS_PROD]>>
  last_x_assum (qspecl_then [‘p_1'’,‘p_2'’] mp_tac)>>
  impl_tac
  >- metis_tac[]>>
  first_x_assum (qspecl_then [‘h’,‘p_1’,‘p_2’] mp_tac)>>
  rw[FDOM_FUNION]>>
  res_tac>>
  gvs[SUBSET_DEF]
QED

Theorem path_fassgs_dom:
  ∀xs cs n f p.
    scope_fassgs xs = SOME cs ∧ ALL_DISTINCT (MAP FST xs) ∧
    (f,p) ∈ path_fassgs xs n ⇒
    FDOM f = cs ' n ∧
    ∀k. k ∈ FDOM p ⇒ cs ' k ≠ ∅ ∧ cs ' k ⊆ cs ' n
Proof
  Induct>>
  simp[path_fassgs_def,FORALL_PROD]>>
  rpt gen_tac>>strip_tac>>
  drule scope_fassgs_cons>>strip_tac>>
  reverse (Cases_on ‘n = p_1’)>>gvs[]
  >- (
    drule FDOM_SND_path_fassgs>>strip_tac>>
    qpat_x_assum ‘∀a b c. _ ⇒ _’ drule>>strip_tac>>
    rw[]>>
    ‘k ≠ p_1’ by (gvs[SUBSET_DEF]>>metis_tac[])>>
    gs[])>>
  qpat_x_assum ‘scope_fassgs (_::_) = _’ mp_tac>>
  simp[Once scope_fassgs_def]>>
  Cases_on ‘p_2’
  >~[`Cube ys`]
  >- (strip_tac>>gvs[])
  >~[`And ns`]
  >- (
    strip_tac>>gvs[AllCaseEqs()]>>
    irule FOLDR_SET_MAP2_paths>>
    qexists_tac ‘path_fassgs xs’>>
    rw[]>>
    drule FDOM_SND_path_fassgs>>
    qpat_x_assum ‘∀a b c. _ ⇒ _’ drule>>
    rw[FAPPLY_FUPDATE_THM]>>
    gvs[SUBSET_DEF]>>
    metis_tac[])
  >~[`Or ns`]
  >- (
    strip_tac>>gvs[AllCaseEqs(),MEM_MAPi]>>
    rename1 ‘insert_path _ _ x’>>
    PairCases_on ‘x’>>
    gvs[insert_path_def]>>
    ‘cs' ' (EL i ns) = d’
      by (
        ‘MEM (cs' ' (EL i ns)) (d::ds')’
          by metis_tac[MEM_MAP,EL_MEM]>>
        gvs[EVERY_MEM])>>
    drule FDOM_SND_path_fassgs>>
    qpat_x_assum ‘∀a b c. _ ⇒ _’ drule>>
    rw[FAPPLY_FUPDATE_THM]>>
    gvs[SUBSET_DEF]>>
    metis_tac[])
  >~[`Distinct us ts`]
  >- (strip_tac>>gvs[])
QED

Theorem FST_insert_path:
  FST o (insert_path n i) = FST
Proof
  rw[FUN_EQ_THM,oneline insert_path_def]>>
  TOP_CASE_TAC>>rw[]
QED

Theorem BAG_IMAGE_FST_or_paths:
  ∀ns k.
    (∀c. FINITE (ps c)) ∧
    (∀c f p. (f,p) ∈ ps c ⇒ n ∉ FDOM p) ⇒
    BAG_IMAGE FST (BAG_OF_SET
      (BIGUNION (set (MAPi (λi c. IMAGE (insert_path n (i + k)) (ps c)) ns)))) =
    FOLDR $⊎ {||} (MAP (λc. BAG_IMAGE FST (BAG_OF_SET (ps c))) ns)
Proof
  Induct>>rw[MAPi_def]>>
  ‘(λi c. IMAGE (insert_path n (i + k)) (ps c)) ∘ SUC =
   (λi c. IMAGE (insert_path n (i + SUC k)) (ps c))’
    by simp[FUN_EQ_THM,ADD_CLAUSES]>>
  pop_assum SUBST1_TAC>>
  DEP_REWRITE_TAC[BAG_OF_SET_DISJOINT_UNION]>>
  conj_tac
  >- (
    simp[IN_DISJOINT,MEM_MAPi,PULL_EXISTS,FORALL_PROD,insert_path_def]>>
    rpt strip_tac>>
    CCONTR_TAC>>gvs[]>>
    qpat_x_assum ‘_⟨n ↦ _⟩ = _’ (mp_tac o Q.AP_TERM ‘λf. FLOOKUP f n’)>>
    simp[FLOOKUP_UPDATE])>>
  DEP_REWRITE_TAC[BAG_IMAGE_FINITE_UNION]>>
  conj_tac
  >- simp[FINITE_BIGUNION_EQ,MEM_MAPi,PULL_EXISTS]>>
  DEP_REWRITE_TAC[BAG_OF_SET_IMAGE_INJ]>>
  conj_tac
  >- (
    simp[FORALL_PROD,insert_path_def]>>
    metis_tac[DOMSUB_FUPDATE,DOMSUB_NOT_IN_DOM])>>
  DEP_REWRITE_TAC[GSYM BAG_IMAGE_COMPOSE]>>
  simp[FST_insert_path]>>
  first_x_assum irule>>
  metis_tac[]
QED

Theorem BAG_IMAGE_FST_and_paths:
  ∀ns.
    (∀c. FINITE (ps c)) ∧
    (∀c f p. MEM c ns ∧ (f,p) ∈ ps c ⇒
      FDOM f = D c ∧ ∀k. k ∈ FDOM p ⇒ E k ≠ ∅ ∧ E k ⊆ D c) ∧
    (∀i j. i < j ∧ j < LENGTH ns ⇒ DISJOINT (D (EL i ns)) (D (EL j ns))) ⇒
    BAG_IMAGE FST (BAG_OF_SET
      (FOLDR (SET_MAP2 (λ(f1,s1) (f2,s2). (f1 ⊌ f2,s1 ⊌ s2)))
        {(FEMPTY,FEMPTY)} (MAP ps ns))) =
    FOLDR (BAG_MAP2 FUNION) {|FEMPTY|}
      (MAP (λc. BAG_IMAGE FST (BAG_OF_SET (ps c))) ns)
Proof
  Induct
  >- simp[BAG_OF_SET_INSERT]>>
  rpt strip_tac>>
  simp[]>>
  qabbrev_tac ‘R = FOLDR (SET_MAP2 (λ(f1,s1) (f2,s2). (f1 ⊌ f2,s1 ⊌ s2)))
                     {(FEMPTY,FEMPTY)} (MAP ps ns)’>>
  ‘FINITE R’ by (
    qunabbrev_tac ‘R’>>
    qpat_x_assum ‘∀c. FINITE _’ mp_tac>>
    rpt (pop_assum kall_tac)>>
    strip_tac>>
    Induct_on ‘ns’>>
    simp[SET_MAP2_def])>>
  ‘DISJOINT (D h) (BIGUNION (set (MAP D ns)))’ by (
    simp[DISJOINT_BIGUNION,MEM_MAP,PULL_EXISTS,MEM_EL]>>
    rw[]>>
    first_x_assum (qspecl_then [‘0’,‘SUC n’] mp_tac)>>
    simp[])>>
  ‘BAG_IMAGE FST (BAG_OF_SET R) =
   FOLDR (BAG_MAP2 FUNION) {|FEMPTY|}
     (MAP (λc. BAG_IMAGE FST (BAG_OF_SET (ps c))) ns)’ by (
    first_x_assum irule>>
    rpt conj_tac
    >- metis_tac[MEM]
    >- simp[]>>
    rw[]>>
    qpat_x_assum ‘∀i j. _’ (qspecl_then [‘SUC i’,‘SUC j’] mp_tac)>>
    simp[])>>
  pop_assum (SUBST1_TAC o SYM)>>
  irule BAG_IMAGE_SET_MAP2>>
  simp[FORALL_PROD]>>
  qx_genl_tac [‘f1’,‘p1’,‘g1’,‘q1’,‘f2’,‘p2’,‘g2’,‘q2’]>>
  strip_tac>>
  ‘∀f p. (f,p) ∈ R ⇒
     FDOM f = BIGUNION (set (MAP D ns)) ∧
     ∀k. k ∈ FDOM p ⇒ E k ≠ ∅ ∧ E k ⊆ BIGUNION (set (MAP D ns))’ by (
    rpt gen_tac>>strip_tac>>
    irule FOLDR_SET_MAP2_paths>>
    qexists_tac ‘ps’>>
    gvs[Abbr‘R’]>>
    metis_tac[MEM])>>
  ‘∀f p. (f,p) ∈ ps h ⇒
     FDOM f = D h ∧ ∀k. k ∈ FDOM p ⇒ E k ≠ ∅ ∧ E k ⊆ D h’
    by metis_tac[MEM]>>
  ‘f1 = f2 ∧ g1 = g2’ by (
    irule FUNION_EQ_DISJOINT>>
    conj_tac
    >- metis_tac[]>>
    qexistsl_tac [‘D h’,‘BIGUNION (set (MAP D ns))’]>>
    metis_tac[SUBSET_REFL])>>
  ‘p1 = p2 ∧ q1 = q2’ by (
    irule FUNION_EQ_DISJOINT>>
    conj_tac
    >- metis_tac[]>>
    qabbrev_tac ‘U = BIGUNION (set (MAP D ns))’>>
    qexistsl_tac [‘{k | E k ≠ ∅ ∧ E k ⊆ D h}’,‘{k | E k ≠ ∅ ∧ E k ⊆ U}’]>>
    conj_tac
    >- (
      qpat_x_assum ‘DISJOINT _ U’ mp_tac>>
      simp[IN_DISJOINT,SUBSET_DEF,GSYM MEMBER_NOT_EMPTY]>>
      metis_tac[])>>
    rpt conj_tac>>
    simp[Once SUBSET_DEF]>>
    metis_tac[])>>
  simp[]
QED

Theorem path_fassgs_fassgs:
  ∀xs n cs.
  ALL_DISTINCT (MAP FST xs) ∧ scope_fassgs xs = SOME cs ⇒
  BAG_IMAGE FST (BAG_OF_SET (path_fassgs xs n)) = fassgs xs n
Proof
  Induct>>rw[fassgs_def,path_fassgs_def]>>
  pairarg_tac>>gvs[]>>
  drule scope_fassgs_cons>>strip_tac>>
  gvs[]>>
  rw[]>>
  Cases_on`nd`
  >~[`Cube ys`]
  >- simp[BAG_OF_SET_INSERT]
  >~[`And ns`]
  >- (
    simp[]>>
    ‘MAP (fassgs xs) ns =
     MAP (λc. BAG_IMAGE FST (BAG_OF_SET (path_fassgs xs c))) ns’
      by gs[MAP_EQ_f]>>
    pop_assum SUBST1_TAC>>
    irule BAG_IMAGE_FST_and_paths>>
    qpat_x_assum ‘scope_fassgs (_::_) = _’ mp_tac>>
    simp[Once scope_fassgs_def,AllCaseEqs()]>>
    strip_tac>>
    simp[FINITE_path_fassgs]>>
    qexistsl_tac [‘λc. cs' ' c’,‘λk. cs' ' k’]>>
    simp[]>>
    conj_tac
    >- metis_tac[path_fassgs_dom]>>
    rw[]>>
    qpat_x_assum ‘∀i j. _’ (qspecl_then [‘i’,‘j’] mp_tac)>>
    simp[EL_MAP])
  >~[`Or ns`]
  >- (
    simp[]>>
    ‘MAP (fassgs xs) ns =
     MAP (λc. BAG_IMAGE FST (BAG_OF_SET (path_fassgs xs c))) ns’
      by gs[MAP_EQ_f]>>
    pop_assum SUBST1_TAC>>
    irule (BAG_IMAGE_FST_or_paths |> Q.SPECL [‘ns’,‘0’] |> SIMP_RULE bool_ss [ADD_0])>>
    simp[FINITE_path_fassgs]>>
    rw[]>>
    drule FDOM_SND_path_fassgs>>
    gvs[SUBSET_DEF]>>
    metis_tac[])
  >~[`Distinct us ts`]
  >- (
    simp[]>>
    DEP_REWRITE_TAC[GSYM BAG_OF_SET_IMAGE_INJ]>>
    conj_tac
    >- simp[PULL_EXISTS]>>
    AP_TERM_TAC>>
    simp[EXTENSION,PULL_EXISTS])
QED

(* Top-down version of the semantics.
  A run fixes the active nodes A, the assignment f, and the position p of
  the child taken at each active Or node *)

(* The child c is taken at a node *)
Definition takes_def:
  takes p (n,nd) c ⇔
    case nd of
      And ns => MEM c ns
    | Or ns => ∃j. j < LENGTH ns ∧ FLOOKUP p n = SOME j ∧ EL j ns = c
    | _ => F
End

(* What an active node requires *)
Definition node_holds_def:
  node_holds f p (n,nd) ⇔
    case nd of
      Cube ys => alist_to_fmap ys ⊑ f
    | And ns => T
    | Or ns => ∃j. j < LENGTH ns ∧ FLOOKUP p n = SOME j
    | Distinct us ts =>
        (∀u. MEM u us ⇒ ∃t. MEM t ts ∧ FLOOKUP f u = SOME t) ∧
        ∀u v t.
          MEM u us ∧ MEM v us ∧ FLOOKUP f u = SOME t ∧ FLOOKUP f v = SOME t ⇒
          u = v
End

Definition or_nodes_def:
  or_nodes xs = {n | ∃ns. MEM (n,Or ns) xs}
End

(* The active nodes are the root r and the children taken at active nodes,
  and no others *)
Definition run_def:
  run xs r A f p ⇔
    A ⊆ set (MAP FST xs) ∧
    FDOM p = or_nodes xs ∩ A ∧
    (∀n nd. MEM (n,nd) xs ∧ n ∈ A ⇒ node_holds f p (n,nd)) ∧
    r ∈ A ∧
    (∀n nd c. MEM (n,nd) xs ∧ n ∈ A ∧ takes p (n,nd) c ⇒ c ∈ A) ∧
    ∀c. c ∈ A ∧ c ≠ r ⇒ ∃n nd. MEM (n,nd) xs ∧ n ∈ A ∧ takes p (n,nd) c
End

Theorem scope_fassgs_FDOM:
  ∀xs cs. scope_fassgs xs = SOME cs ⇒ FDOM cs = set (MAP FST xs)
Proof
  Induct>>
  simp[scope_fassgs_def,FORALL_PROD,AllCaseEqs()]>>
  rw[]>>
  gvs[AllCaseEqs()]
QED

(* Children come after their parents *)
Theorem scope_fassgs_takes:
  ∀ys zs cs.
    scope_fassgs (ys ++ (n,nd)::zs) = SOME cs ∧ takes p (n,nd) c ⇒
    MEM c (MAP FST zs)
Proof
  Induct
  >- (
    simp[Once scope_fassgs_def,takes_def,AllCaseEqs()]>>
    rw[]>>
    drule scope_fassgs_FDOM>>
    gvs[AllCaseEqs(),EVERY_MEM]>>
    metis_tac[EL_MEM])>>
  simp[FORALL_PROD]>>
  rw[]>>
  drule scope_fassgs_cons>>
  metis_tac[]
QED

Theorem takes_MEM:
  scope_fassgs xs = SOME cs ∧ MEM (n,nd) xs ∧ takes p (n,nd) c ⇒
  MEM c (MAP FST xs)
Proof
  rpt strip_tac>>
  ‘∃ys zs. xs = ys ++ (n,nd)::zs’ by metis_tac[MEM_SPLIT]>>
  ‘MEM c (MAP FST zs)’ by metis_tac[scope_fassgs_takes]>>
  simp[]
QED

(* A node c is only taken at nodes before it *)
Theorem takes_before:
  scope_fassgs (ys ++ (c,nd')::zs) = SOME cs ∧
  ALL_DISTINCT (MAP FST (ys ++ (c,nd')::zs)) ∧
  MEM (n,nd) (ys ++ (c,nd')::zs) ∧ takes p (n,nd) c ⇒
  MEM (n,nd) ys
Proof
  strip_tac>>
  CCONTR_TAC>>
  ‘MEM (n,nd) ((c,nd')::zs)’ by gvs[]>>
  pop_assum mp_tac>>
  simp_tac bool_ss [Once MEM_SPLIT]>>
  rpt strip_tac>>
  ‘scope_fassgs ((ys ++ l1) ++ (n,nd)::l2) = SOME cs’
    by metis_tac[APPEND_ASSOC]>>
  ‘MEM c (MAP FST l2)’ by metis_tac[scope_fassgs_takes]>>
  Cases_on ‘l1’>>
  gvs[ALL_DISTINCT_APPEND]
QED

Theorem node_holds_SUBMAP:
  node_holds f' p' x ∧ f' ⊑ f ∧ p' ⊑ p ⇒ node_holds f p x
Proof
  PairCases_on ‘x’>>
  Cases_on ‘x1’>>
  rw[node_holds_def]>>
  metis_tac[FLOOKUP_SUBMAP,SOME_11,SUBMAP_TRANS]
QED

Theorem takes_SUBMAP:
  takes p' x c ∧ p' ⊑ p ⇒ takes p x c
Proof
  PairCases_on ‘x’>>
  Cases_on ‘x1’>>
  rw[takes_def]>>
  metis_tac[FLOOKUP_SUBMAP]
QED

(* The converse of takes_SUBMAP for the active nodes of a run *)
Theorem run_takes_SUBMAP:
  run xs r A f' p' ∧ p' ⊑ p ∧ MEM (n,nd) xs ∧ n ∈ A ⇒
  (takes p (n,nd) c ⇔ takes p' (n,nd) c)
Proof
  rw[run_def]>>
  Cases_on ‘nd’>>
  simp[takes_def]>>
  rename1 ‘Or ns’>>
  ‘n ∈ FDOM p'’ by (simp[or_nodes_def]>>metis_tac[])>>
  ‘FLOOKUP p n = FLOOKUP p' n’ by gvs[SUBMAP_DEF,FLOOKUP_DEF]>>
  simp[]
QED

Theorem run_cons:
  run xs r A f p ∧ ¬MEM n (MAP FST xs) ⇒ run ((n,nd)::xs) r A f p
Proof
  strip_tac>>
  ‘n ∉ A’ by (gvs[run_def,SUBSET_DEF]>>metis_tac[])>>
  gvs[run_def]>>
  conj_tac
  >- (
    simp[EXTENSION,or_nodes_def]>>
    metis_tac[])>>
  metis_tac[]
QED

(* A run at a node, from runs R at the children taken there *)
Theorem run_node:
  ¬MEM n (MAP FST xs) ∧ node_holds f p (n,nd) ∧
  (∀c A' f' p'. R c A' f' p' ⇒
    takes p (n,nd) c ∧ run xs c A' f' p' ∧ f' ⊑ f ∧ p' ⊑ p) ∧
  (∀c. takes p (n,nd) c ⇒ ∃A' f' p'. R c A' f' p') ∧
  (∀k. k ∈ FDOM p ⇔
    k = n ∧ (∃ns. nd = Or ns) ∨ ∃c A' f' p'. R c A' f' p' ∧ k ∈ FDOM p') ⇒
  run ((n,nd)::xs) n (n INSERT BIGUNION {A' | ∃c f' p'. R c A' f' p'}) f p
Proof
  strip_tac>>
  ‘∀nd. ¬MEM (n,nd) xs’ by gvs[MEM_MAP,FORALL_PROD]>>
  ‘∀c A' f' p'. R c A' f' p' ⇒ n ∉ A'’ by (
    rpt strip_tac>>
    res_tac>>
    gvs[run_def,SUBSET_DEF])>>
  simp[run_def]>>
  rpt conj_tac
  >- (
    simp[SUBSET_DEF,PULL_EXISTS]>>
    rpt strip_tac>>
    res_tac>>
    gvs[run_def,SUBSET_DEF])
  >- (
    ‘∀c A' f' p' k. R c A' f' p' ⇒
       (k ∈ FDOM p' ⇔ (∃ns. MEM (k,Or ns) xs) ∧ k ∈ A')’ by (
      rpt strip_tac>>
      res_tac>>
      gvs[run_def,or_nodes_def])>>
    simp[EXTENSION,or_nodes_def,PULL_EXISTS]>>
    metis_tac[])
  >- (
    rpt strip_tac>>
    gvs[]>>
    res_tac>>
    metis_tac[run_def,node_holds_SUBMAP])
  >- (
    rpt strip_tac>>
    gvs[]
    >- metis_tac[run_def]
    >- metis_tac[]>>
    ‘run xs c' s f' p' ∧ p' ⊑ p’ by metis_tac[]>>
    ‘takes p' (n',nd') c’ by metis_tac[run_takes_SUBMAP]>>
    metis_tac[run_def])>>
  rpt strip_tac>>
  gvs[]>>
  ‘run xs c' s f' p' ∧ p' ⊑ p ∧ takes p (n,nd) c'’ by metis_tac[]>>
  Cases_on ‘c = c'’
  >- metis_tac[]>>
  ‘∃m md. MEM (m,md) xs ∧ m ∈ s ∧ takes p' (m,md) c’ by metis_tac[run_def]>>
  metis_tac[takes_SUBMAP]
QED

(* The parts of an object of an And node, one for each child *)
Theorem FOLDR_SET_MAP2_SUBMAP:
  ∀ns f p.
    (∀c f p. MEM c ns ∧ (f,p) ∈ ps c ⇒
      FDOM f = D c ∧ ∀k. k ∈ FDOM p ⇒ D k ≠ ∅ ∧ D k ⊆ D c) ∧
    (∀i j. i < j ∧ j < LENGTH ns ⇒ DISJOINT (D (EL i ns)) (D (EL j ns))) ∧
    (f,p) ∈ FOLDR (SET_MAP2 (λ(f1,s1) (f2,s2). (f1 ⊌ f2,s1 ⊌ s2)))
              {(FEMPTY,FEMPTY)} (MAP ps ns) ⇒
    (∀c. MEM c ns ⇒ ∃f' p'. (f',p') ∈ ps c ∧ f' ⊑ f ∧ p' ⊑ p) ∧
    ∀k. k ∈ FDOM p ⇒
      ∃c f' p'. MEM c ns ∧ (f',p') ∈ ps c ∧ f' ⊑ f ∧ p' ⊑ p ∧ k ∈ FDOM p'
Proof
  Induct
  >- simp[]>>
  rpt gen_tac>>
  strip_tac>>
  gvs[SET_MAP2_def,EXISTS_PROD]>>
  rename1 ‘(f1,p1) ∈ ps h’>>
  rename1 ‘(f2,p2) ∈ FOLDR _ _ _’>>
  qabbrev_tac ‘U = BIGUNION (set (MAP D ns))’>>
  ‘FDOM f2 = U ∧ ∀k. k ∈ FDOM p2 ⇒ D k ≠ ∅ ∧ D k ⊆ U’ by (
    qunabbrev_tac ‘U’>>
    irule FOLDR_SET_MAP2_paths>>
    qexists_tac ‘ps’>>
    gvs[SET_MAP2_def]>>
    metis_tac[])>>
  ‘DISJOINT (D h) U’ by (
    simp[Abbr‘U’,DISJOINT_BIGUNION,MEM_MAP,PULL_EXISTS,MEM_EL]>>
    rw[]>>
    qpat_x_assum ‘∀i j. _’ (qspecl_then [‘0’,‘SUC n’] mp_tac)>>
    simp[])>>
  ‘FDOM f1 = D h ∧ ∀k. k ∈ FDOM p1 ⇒ D k ≠ ∅ ∧ D k ⊆ D h’ by metis_tac[]>>
  ‘f1 ⊑ f1 ⊌ f2 ∧ p1 ⊑ p1 ⊌ p2’ by simp[SUBMAP_FUNION_ID]>>
  ‘f2 ⊑ f1 ⊌ f2 ∧ p2 ⊑ p1 ⊌ p2’ by (
    conj_tac>>
    irule (cj 2 SUBMAP_FUNION_ID)
    >- simp[]>>
    gvs[IN_DISJOINT,SUBSET_DEF,GSYM MEMBER_NOT_EMPTY]>>
    metis_tac[])>>
  last_x_assum (qspecl_then [‘f2’,‘p2’] mp_tac)>>
  impl_tac
  >- (
    rpt conj_tac
    >- metis_tac[]
    >- (
      rpt strip_tac>>
      qpat_x_assum ‘∀i j. _’ (qspecl_then [‘SUC i’,‘SUC j’] mp_tac)>>
      simp[])>>
    gvs[SET_MAP2_def])>>
  strip_tac>>
  conj_tac
  >- metis_tac[SUBMAP_TRANS]>>
  simp[FDOM_FUNION]>>
  metis_tac[SUBMAP_TRANS]
QED

Theorem path_fassgs_run:
  ∀xs cs n f p.
    scope_fassgs xs = SOME cs ∧ ALL_DISTINCT (MAP FST xs) ∧
    (f,p) ∈ path_fassgs xs n ⇒
    ∃A. run xs n A f p
Proof
  Induct>>
  simp[path_fassgs_def,FORALL_PROD]>>
  qx_genl_tac [‘m’,‘nd’,‘cs’,‘n’,‘f’,‘p’]>>
  strip_tac>>
  drule scope_fassgs_cons>>
  strip_tac>>
  reverse (Cases_on ‘n = m’)>>
  gvs[]
  >- metis_tac[run_cons]>>
  Cases_on ‘nd’
  >~[`Cube ys`]
  >- (
    gvs[]>>
    irule_at Any run_node>>
    qexists_tac ‘λc A' f' p'. F’>>
    simp[takes_def,node_holds_def])
  >~[`And ns`]
  >- (
    gvs[]>>
    qpat_x_assum ‘scope_fassgs (_::_) = _’ mp_tac>>
    simp[Once scope_fassgs_def,AllCaseEqs()]>>
    strip_tac>>
    irule_at Any run_node>>
    qexists_tac ‘λc A' f' p'.
      MEM c ns ∧ (f',p') ∈ path_fassgs xs c ∧ f' ⊑ f ∧ p' ⊑ p ∧
      run xs c A' f' p'’>>
    simp[takes_def,node_holds_def]>>
    drule_at (Pos last) FOLDR_SET_MAP2_SUBMAP>>
    disch_then (qspec_then ‘λc. cs' ' c’ mp_tac)>>
    impl_tac
    >- (
      simp[]>>
      conj_tac
      >- metis_tac[path_fassgs_dom]>>
      rw[]>>
      qpat_x_assum ‘∀i j. _’ (qspecl_then [‘i’,‘j’] mp_tac)>>
      simp[EL_MAP])>>
    strip_tac>>
    conj_tac
    >- metis_tac[]>>
    rw[EQ_IMP_THM]
    >- metis_tac[]>>
    metis_tac[SUBMAP_DEF])
  >~[`Or ns`]
  >- (
    gvs[MEM_MAPi]>>
    rename1 ‘insert_path _ _ x’>>
    PairCases_on ‘x’>>
    gvs[insert_path_def]>>
    first_x_assum drule>>
    strip_tac>>
    ‘m ∉ FDOM x1’ by (
      drule FDOM_SND_path_fassgs>>
      simp[SUBSET_DEF]>>
      metis_tac[])>>
    irule_at Any run_node>>
    qexists_tac ‘λc A' f' p'. c = EL i ns ∧ A' = A ∧ f' = f ∧ p' = x1’>>
    simp[takes_def,node_holds_def,FLOOKUP_UPDATE,SUBMAP_FUPDATE_EQN]>>
    metis_tac[])
  >~[`Distinct us ts`]
  >- (
    gvs[]>>
    irule_at Any run_node>>
    qexists_tac ‘λc A' f' p'. F’>>
    simp[takes_def,node_holds_def,FLOOKUP_DEF]>>
    gvs[INJ_DEF])
QED

(* Conversely, if A is closed under taking children, then each of its nodes
  has an object inside f and p *)
Theorem closed_path_fassgs:
  ∀xs cs n.
    scope_fassgs xs = SOME cs ∧ MEM n (MAP FST xs) ∧ n ∈ A ∧
    (∀n nd. MEM (n,nd) xs ∧ n ∈ A ⇒ node_holds f p (n,nd)) ∧
    (∀n nd c. MEM (n,nd) xs ∧ n ∈ A ∧ takes p (n,nd) c ⇒ c ∈ A) ⇒
    ∃f' p'. (f',p') ∈ path_fassgs xs n ∧ f' ⊑ f ∧ p' ⊑ p
Proof
  Induct>>
  simp[path_fassgs_def,FORALL_PROD]>>
  qx_genl_tac [‘m’,‘nd’,‘cs’,‘n’]>>
  reverse (Cases_on ‘n = m’)>>
  simp[]>>
  strip_tac>>
  drule scope_fassgs_cons>>
  strip_tac>>
  gvs[]
  >- (
    last_x_assum (drule_then irule)>>
    metis_tac[])>>
  ‘∀c. takes p (m,nd) c ⇒
     ∃f' p'. (f',p') ∈ path_fassgs xs c ∧ f' ⊑ f ∧ p' ⊑ p’ by (
    rpt strip_tac>>
    ‘MEM c (MAP FST xs)’ by metis_tac[scope_fassgs_takes,APPEND]>>
    last_x_assum (drule_then irule)>>
    metis_tac[])>>
  ‘node_holds f p (m,nd)’ by metis_tac[]>>
  Cases_on ‘nd’
  >~[`Cube ys`]
  >- gvs[node_holds_def]
  >~[`And ns`]
  >- (
    qpat_x_assum ‘∀c. takes _ _ _ ⇒ _’ mp_tac>>
    simp[takes_def]>>
    rpt (pop_assum kall_tac)>>
    Induct_on ‘ns’
    >- simp[]>>
    rw[]>>
    first_assum (qspec_then ‘h’ mp_tac)>>
    impl_tac
    >- simp[]>>
    strip_tac>>
    last_x_assum mp_tac>>
    impl_tac
    >- metis_tac[]>>
    strip_tac>>
    rename1 ‘(f1,p1) ∈ path_fassgs xs h’>>
    rename1 ‘(f2,p2) ∈ FOLDR _ _ _’>>
    qexistsl_tac [‘f1 ⊌ f2’,‘p1 ⊌ p2’]>>
    simp[SET_MAP2_def,EXISTS_PROD]>>
    conj_tac
    >- metis_tac[]>>
    gvs[SUBMAP_DEF,FUNION_DEF]>>
    metis_tac[])
  >~[`Or ns`]
  >- (
    gvs[node_holds_def,takes_def]>>
    simp[MEM_MAPi,PULL_EXISTS]>>
    qexistsl_tac [‘f'’,‘p' |+ (m,j)’,‘j’,‘(f',p')’]>>
    simp[insert_path_def]>>
    gvs[SUBMAP_DEF,FLOOKUP_DEF,FAPPLY_FUPDATE_THM]>>
    metis_tac[])
  >~[`Distinct us ts`]
  >- (
    gvs[node_holds_def]>>
    qexists_tac ‘DRESTRICT f (set us)’>>
    simp[DRESTRICT_SUBMAP,FDOM_DRESTRICT]>>
    gvs[FLOOKUP_DEF,EXTENSION,INJ_DEF,DRESTRICT_DEF]>>
    metis_tac[])
QED

(* The choices determine the active nodes *)
Theorem run_SUBSET:
  scope_fassgs xs = SOME cs ∧ ALL_DISTINCT (MAP FST xs) ∧
  run xs r A f p ∧ run xs r A' f' p' ∧ p' ⊑ p ⇒
  A ⊆ A'
Proof
  strip_tac>>
  ‘A ⊆ set (MAP FST xs) ∧ r ∈ A' ∧
   (∀c. c ∈ A ∧ c ≠ r ⇒
     ∃n nd. MEM (n,nd) xs ∧ n ∈ A ∧ takes p (n,nd) c) ∧
   (∀n nd c. MEM (n,nd) xs ∧ n ∈ A' ∧ takes p' (n,nd) c ⇒ c ∈ A')’ by (
    rpt (dxrule (iffLR run_def)>>strip_tac)>>
    rpt conj_tac>>
    first_assum ACCEPT_TAC)>>
  ‘∀ys zs c. xs = ys ++ zs ∧ MEM c (MAP FST ys) ∧ c ∈ A ⇒ c ∈ A'’
    suffices_by (
      disch_then (qspecl_then [‘xs’,‘[]’] mp_tac)>>
      simp[SUBSET_DEF]>>
      metis_tac[SUBSET_DEF])>>
  Induct using SNOC_INDUCT
  >- simp[]>>
  rpt gen_tac>>
  PairCases_on ‘x’>>
  rewrite_tac[SNOC_APPEND,GSYM APPEND_ASSOC,APPEND]>>
  strip_tac>>
  Cases_on ‘MEM c (MAP FST ys)’
  >- metis_tac[]>>
  ‘c = x0’ by gvs[]>>
  Cases_on ‘c = r’
  >- metis_tac[]>>
  ‘∃n nd. MEM (n,nd) xs ∧ n ∈ A ∧ takes p (n,nd) c’ by metis_tac[]>>
  ‘MEM (n,nd) ys’ by metis_tac[takes_before]>>
  ‘MEM n (MAP FST ys)’ by (
    simp[MEM_MAP,EXISTS_PROD]>>
    metis_tac[])>>
  ‘n ∈ A'’ by metis_tac[]>>
  metis_tac[run_takes_SUBMAP]
QED

(* The two versions of the semantics agree *)
Theorem path_fassgs_iff_run:
  scope_fassgs xs = SOME cs ∧ ALL_DISTINCT (MAP FST xs) ⇒
  ((f,p) ∈ path_fassgs xs r ⇔ FDOM f = cs ' r ∧ ∃A. run xs r A f p)
Proof
  strip_tac>>
  eq_tac
  >- metis_tac[path_fassgs_dom,path_fassgs_run]>>
  strip_tac>>
  ‘∃f' p'. (f',p') ∈ path_fassgs xs r ∧ f' ⊑ f ∧ p' ⊑ p’ by (
    drule (iffLR run_def)>>
    strip_tac>>
    irule closed_path_fassgs>>
    metis_tac[SUBSET_DEF])>>
  ‘∃A'. run xs r A' f' p'’ by metis_tac[path_fassgs_run]>>
  ‘A ⊆ A'’ by metis_tac[run_SUBSET]>>
  ‘f' = f’ by metis_tac[EQ_FDOM_SUBMAP,path_fassgs_dom]>>
  ‘FDOM p = or_nodes xs ∩ A ∧ FDOM p' = or_nodes xs ∩ A'’
    by metis_tac[run_def]>>
  ‘p' = p’ by (
    simp[EQ_FDOM_SUBMAP]>>
    gvs[SUBMAP_DEF,EXTENSION,SUBSET_DEF]>>
    metis_tac[])>>
  gvs[]
QED

(* Every value an object gives a variable is in that variable's range *)
Theorem fassgs_range:
  ∀xs n f x.
    EVERY (wf_node dr o SND) xs ∧ BAG_IN f (fassgs xs n) ∧ x ∈ FDOM f ⇒
    f ' x ∈ dr ' x
Proof
  Induct>>
  simp[fassgs_def,FORALL_PROD]>>
  rpt gen_tac>>
  reverse IF_CASES_TAC
  >- metis_tac[]>>
  rw[]>>
  Cases_on ‘p_2’
  >~[`Cube ys`]
  >- (
    gvs[wf_node_def]>>
    ‘FLOOKUP (alist_to_fmap ys) x = SOME (alist_to_fmap ys ' x)’
      by simp[FLOOKUP_DEF]>>
    gs[ALOOKUP_EQ_FLOOKUP]>>
    drule ALOOKUP_MEM>>
    metis_tac[])
  >~[`And ns`]
  >- (
    gvs[wf_node_def]>>
    qpat_x_assum ‘_ ⋲ _’ mp_tac>>
    qpat_x_assum ‘x ∈ _’ mp_tac>>
    qid_spec_tac ‘f’>>
    Induct_on ‘ns’>>
    rw[]
    >- gs[FDOM_FEMPTY]>>
    drule BAG_IN_BAG_MAP2>>
    rw[]>>
    gvs[FUNION_DEF]>>
    rw[]>>
    metis_tac[])
  >~[`Or ns`]
  >- (
    gvs[wf_node_def]>>
    qpat_x_assum ‘_ ⋲ _’ mp_tac>>
    Induct_on ‘ns’>>
    rw[]>>
    metis_tac[])
  >~[`Distinct us ts`]
  >- gvs[wf_node_def,INJ_DEF]
QED

(* On a well-formed statement, every object of the root is in the
  domain and range, so the filter in stmt_sem removes nothing *)
Theorem wf_fassgs_stmt_sem:
  wf_fassgs dr xs r ⇒ stmt_sem dr xs r = fassgs xs r
Proof
  rw[wf_fassgs_def,stmt_sem_def,BAG_FILTER_DEF]>>
  simp[FUN_EQ_THM]>>
  qx_gen_tac ‘x’>>
  rw[]>>
  CCONTR_TAC>>
  ‘x ⋲ fassgs xs r’ by simp[BAG_IN,BAG_INN]>>
  qpat_x_assum ‘¬_’ mp_tac>>
  qsuff_tac ‘x ∈ fassgs_dom dr’
  >- simp[IN_DEF]>>
  simp[fassgs_dom_def,fmap_rel_def]>>
  conj_tac
  >- (
    ‘x ⋲ BAG_IMAGE FST (BAG_OF_SET (path_fassgs xs r))’
      by metis_tac[path_fassgs_fassgs]>>
    gs[BAG_IN_FINITE_BAG_IMAGE,FINITE_path_fassgs]>>
    PairCases_on ‘y’>>
    drule_all path_fassgs_dom>>
    gvs[])>>
  metis_tac[fassgs_range]
QED

(* The concrete parsed list of nodes of the form:
    (count, id, node)
  All indexed by numbers. Note that count, id are swapped internally. *)
Type cstmt[pp] = ``:(num # num # (num, num, num) node) list``;

Definition cstmt_sem_def:
  cstmt_sem (dr : num |-> num) (xs:cstmt) (r:num) =
    stmt_sem (count o_f dr) (MAP SND xs) r
End

(*
  A counting statement is one s-expression: a list of exactly four tagged
  sections, in this fixed order, all required.

(
  (version 1)
  (domain n_0 ... n_{m-1})
  (nodes (id count kind args...) ...)
  (root r)
)
*)

(* TODO: the basic sexp parsers will be lifted and shared later on upwards *)
Definition sexp_num_def:
  sexp_num e =
    case e of
      Atom s =>
      (case mlint$fromNatString s of
        SOME n => return n
      | NONE => fail («expected natural number, got: » ^ s ^ «\n»))
    | _ => fail («expected natural number atom\n»)
End

Definition sexp_nums_def:
  sexp_nums msg e =
    case e of
      Expr es => result_mmap sexp_num es
    | _ => fail msg
End

Definition sexp_pair_def:
  sexp_pair e =
    case e of
      Expr [u; t] =>
      do
        u <- sexp_num u;
        t <- sexp_num t;
        return (u,t)
      od
    | _ => fail («expected (variable value) pair\n»)
End

Definition sexp_node_kind_def:
  sexp_node_kind kind args =
    if kind = «cube» then
      do ps <- result_mmap sexp_pair args; return (Cube ps) od
    else if kind = «and» then
      do cs <- result_mmap sexp_num args; return (And cs) od
    else if kind = «or» then
      do cs <- result_mmap sexp_num args; return (Or cs) od
    else if kind = «distinct» then
      case args of
        [us; ts] =>
        do
          us <- sexp_nums («expected list of variables\n») us;
          ts <- sexp_nums («expected list of values\n») ts;
          return (Distinct us ts)
        od
      | _ => fail («expected (variables) (values) for distinct\n»)
    else fail («unsupported node kind: » ^ kind ^ «\n»)
End

(* (id count kind args...), returned as (count, id, node) *)
Definition sexp_node_def:
  sexp_node e =
    case e of
      Expr (i :: n :: Atom kind :: args) =>
      do
        i <- sexp_num i;
        n <- sexp_num n;
        nd <- sexp_node_kind kind args;
        return (n,i,nd)
      od
    | _ => fail («invalid node sexpression\n»)
End

(* The falling factorial n (n - 1) ⋯ (n - k + 1) *)
Definition falling_def:
  falling (n:num) (k:num) =
    if k = 0 then 1
    else if n = 0 then 0
    else n * falling (n - 1) (k - 1)
End

(* One more than the largest value in ts, or 0 if there are none *)
Definition vals_bound_def:
  (vals_bound [] = 0n) ∧
  (vals_bound (t::ts) = MAX (t + 1) (vals_bound ts))
End

(* The scope of a well-formed node as a strictly sorted list, and its count,
  given the domain sizes bnd and the scopes and counts m of the nodes before it *)
Definition node_scope_def:
  node_scope (bnd:num |-> num) (m:num |-> num list # num) (nd:(num,num,num) node) =
    case nd of
      Cube ys =>
        let us = MAP FST ys in
        if SORTED $< us ∧
           EVERY (λ(u,t).
             case FLOOKUP bnd u of NONE => F
             | SOME n => t < n) ys
        then SOME (us, 1)
        else NONE
    | Distinct us ts =>
        let b = vals_bound ts in
        if SORTED $< us ∧ SORTED $< ts ∧
           EVERY (λu.
             case FLOOKUP bnd u of NONE => F
             | SOME n => b ≤ n) us
        then SOME (us, falling (LENGTH ts) (LENGTH us))
        else NONE
    | And cs =>
      (case OPT_MMAP (FLOOKUP m) cs of
        NONE => NONE
      | SOME ps =>
        let s = bal (merge $<=) [] (MAP FST ps) in
        if SORTED $< s then SOME (s, PROD (MAP SND ps)) else NONE)
    | Or cs =>
      (case OPT_MMAP (FLOOKUP m) cs of
        NONE => NONE
      | SOME ps =>
        (case ps of
          [] => NONE
        | p::ps' =>
          let d = FST p in
          if d ≠ [] ∧ EVERY (λq. FST q = d) ps'
          then SOME (d, SUM (MAP SND ps))
          else NONE))
End

(* Walk the nodes in file order (children first),
  recording each node's scope and count *)
Definition check_nodes_def:
  (check_nodes bnd m [] = return m) ∧
  (check_nodes bnd m ((n,i,nd)::cs) =
    case node_scope bnd m nd of
      NONE => fail («invalid node: » ^ toString i ^ «\n»)
    | SOME (s,c) =>
      if c ≠ n then fail («wrong count for node: » ^ toString i ^ «\n»)
      else check_nodes bnd (m |+ (i,(s,c))) cs)
End

(* Checks the structure of a cstmt over the domain sizes ns, in file order:
  ids strictly increasing, every node well-formed with its stated count,
  and the root's scope is the whole domain.
  On success, returns the number of variables,
  the map from each variable to its domain size, and the root's count *)
Definition check_cstmt_def:
  check_cstmt ns (cs:cstmt) r =
    if ¬SORTED $< (MAP (FST o SND) cs)
    then fail («node ids not increasing\n»)
    else
    do
      k <<- LENGTH ns;
      us <<- COUNT_LIST k;
      bnd <<- alist_to_fmap (ZIP (us, ns));
      m <- check_nodes bnd FEMPTY cs;
      case FLOOKUP m r of
        NONE => fail («root node not found\n»)
      | SOME (s,c) =>
        if s = us then return (k, bnd, c)
        else fail («root scope is not the whole domain\n»)
    od
End

(* On success, returns (k, bnd, cstmt, r, c):
  k is the number of variables
  bnd maps each variable to its domain size
  cstmt is the nodes, in reverse file order (parents before children)
  r is the root node
  c is the root's count *)
Definition sexp_cstmt_def:
  sexp_cstmt e =
  case e of
    Expr [Expr [Atom vkw; Atom ver];
          Expr (Atom dkw :: ds);
          Expr (Atom nkw :: nds);
          Expr [Atom rkw; r]] =>
      if vkw ≠ «version» ∨ ver ≠ «1» then fail («expected (version 1)\n»)
      else if dkw ≠ «domain» then fail («expected (domain ...)\n»)
      else if nkw ≠ «nodes» then fail («expected (nodes ...)\n»)
      else if rkw ≠ «root» then fail («expected (root r)\n»)
      else
      do
        ns <- result_mmap sexp_num ds;
        (cs:cstmt) <- result_mmap sexp_node nds;
        r <- sexp_num r;
        (k,bnd,c) <- check_cstmt ns cs r;
        return (k, bnd, REVERSE cs, r, c)
      od
  | _ => fail («invalid sexpression for top-level counting statement\n»)
End

Definition parse_cstmt_def:
  parse_cstmt s =
    case fromString s of
      NONE => fail («sexp parse failure\n»)
    | SOME se => sexp_cstmt se
End

Theorem test_parse_cstmt[local]:
  parse_cstmt «((version 2) (domain 3) (nodes) (root 0))» =
    INL («expected (version 1)\n») ∧
  parse_cstmt «((version 1) (vars 3) (nodes) (root 0))» =
    INL («expected (domain ...)\n») ∧
  parse_cstmt «((version 1) (domain 3) (nodes (0 1 cube (0 x))) (root 0))» =
    INL («expected natural number, got: x\n») ∧
  parse_cstmt «((version 1) (domain 3) (nodes (0 1 xor 0)) (root 0))» =
    INL («unsupported node kind: xor\n») ∧
  parse_cstmt «((version 1) (domain 3) (nodes (0 1 distinct 0 1)) (root 0))» =
    INL («expected list of variables\n») ∧
  parse_cstmt «((version 1) (domain 3) (nodes))» =
    INL («invalid sexpression for top-level counting statement\n») ∧
  (case parse_cstmt «((version 1) (domain 3 3) (nodes (0 1 cube (0 0)) (1 1 cube (0 1)) (2 2 or 0 1) (3 3 distinct (1) (0 1 2)) (4 6 and 2 3)) (root 4))» of
    INR (k,bnd,xs,r,c) => SOME (k,c)
  | INL _ => NONE) = SOME (2,6) ∧
  parse_cstmt «((version 1) (domain 3 3) (nodes (0 1 cube (0 0)) (1 1 cube (0 1)) (2 2 or 0 1) (3 3 distinct (1) (0 1 2)) (4 5 and 2 3)) (root 4))» =
    INL («wrong count for node: 4\n») ∧
  parse_cstmt «((version 1) (domain 3 3) (nodes (0 1 cube (0 0)) (1 1 cube (0 1)) (2 2 or 0 1) (3 4 and 2 2)) (root 3))» =
    INL («invalid node: 3\n») ∧
  parse_cstmt «((version 1) (domain 3 3) (nodes (0 1 cube (0 0)) (1 1 cube (0 1)) (2 2 or 0 1)) (root 2))» =
    INL («root scope is not the whole domain\n») ∧
  parse_cstmt «((version 1) (domain 3 3) (nodes (0 1 cube (0 3))) (root 0))» =
    INL («invalid node: 0\n»)
Proof
  EVAL_TAC
QED

(* Correctness of the checker *)

Theorem SORTED_LT_ALL_DISTINCT:
  SORTED $< (l:num list) ⇒ ALL_DISTINCT l
Proof
  strip_tac>>
  irule SORTED_ALL_DISTINCT>>
  qexists_tac ‘$<’>>
  simp[relationTheory.irreflexive_def,relationTheory.transitive_def]
QED

Theorem vals_bound_le:
  vals_bound ts ≤ n ⇔ EVERY (λt. t < n) ts
Proof
  Induct_on ‘ts’>>
  rw[vals_bound_def,MAX_LE]>>
  ‘h + 1 ≤ n ⇔ h < n’ by decide_tac>>
  simp[]
QED

Theorem OPT_MMAP_FLOOKUP:
  ∀cs ps.
    OPT_MMAP (FLOOKUP m) cs = SOME ps ⇔
    EVERY (λc. c ∈ FDOM m) cs ∧ ps = MAP (λc. m ' c) cs
Proof
  Induct>>
  rw[OPT_MMAP_def,FLOOKUP_DEF]>>
  metis_tac[]
QED

Theorem PERM_bal_merge:
  PERM (bal (merge R) [] ds) (FLAT ds)
Proof
  rw[GSYM PERM_LIST_TO_BAG]>>
  ‘∀x y. LIST_TO_BAG (merge R x y) = LIST_TO_BAG x ⊎ LIST_TO_BAG y’ by (
    simp[GSYM LIST_TO_BAG_APPEND,PERM_LIST_TO_BAG]>>
    metis_tac[mergesortTheory.merge_perm,PERM_SYM])>>
  drule bal_hom>>
  disch_then (qspecl_then [‘[]’,‘ds’] SUBST1_TAC)>>
  DEP_REWRITE_TAC[bal_FOLDR]>>
  simp[ASSOC_BAG_UNION]>>
  Induct_on ‘ds’>>
  simp[LIST_TO_BAG_APPEND]
QED

(* If the merge of ds is strictly sorted, the lists in ds are duplicate-free
  and pairwise disjoint, and the merge holds exactly their elements *)
Theorem SORTED_bal_merge:
  SORTED $< (bal (merge $<=) [] (ds:num list list)) ⇒
  ALL_DISTINCT (FLAT ds) ∧
  set (bal (merge $<=) [] ds) = BIGUNION (set (MAP set ds))
Proof
  strip_tac>>
  ‘PERM (bal (merge $<=) [] ds) (FLAT ds)’ by simp[PERM_bal_merge]>>
  conj_tac
  >- metis_tac[ALL_DISTINCT_PERM,SORTED_LT_ALL_DISTINCT]>>
  drule PERM_LIST_TO_SET>>
  simp[LIST_TO_SET_FLAT]
QED

Theorem node_scope_wf_node:
  node_scope bnd m nd = SOME s ⇒
  wf_node (count o_f bnd) nd
Proof
  Cases_on ‘nd’>>
  rw[node_scope_def,wf_node_def,AllCaseEqs(),SORTED_LT_ALL_DISTINCT]>>
  gvs[EVERY_MEM,FORALL_PROD]>>
  res_tac>>
  Cases_on ‘FLOOKUP bnd u’>>
  gvs[FLOOKUP_DEF,vals_bound_le,EVERY_MEM]
QED

Theorem node_scope_scope_fassgs:
  scope_fassgs ys = SOME ((set o FST) o_f m) ∧
  node_scope bnd m nd = SOME (s,c) ⇒
  scope_fassgs ((i,nd)::ys) = SOME ((set o FST) o_f (m |+ (i,(s,c))))
Proof
  Cases_on ‘nd’
  >~[`Cube ys`]
  >- (
    rw[node_scope_def,AllCaseEqs()]>>
    simp[Once scope_fassgs_def])
  >~[`And ns`]
  >- (
    rw[node_scope_def,AllCaseEqs(),OPT_MMAP_FLOOKUP]>>
    simp[Once scope_fassgs_def]>>
    ‘MAP (λc. ((set o FST) o_f m) ' c) ns = MAP set (MAP FST (MAP (λc. m ' c) ns))’
      by gvs[MAP_MAP_o,MAP_EQ_f,EVERY_MEM,o_f_FAPPLY]>>
    drule SORTED_bal_merge>>
    rw[]>>
    gvs[miscTheory.ALL_DISTINCT_FLAT,EL_MAP,IN_DISJOINT]>>
    metis_tac[])
  >~[`Or ns`]
  >- (
    rw[node_scope_def,AllCaseEqs(),OPT_MMAP_FLOOKUP]>>
    simp[Once scope_fassgs_def]>>
    Cases_on ‘ns’>>
    gvs[EVERY_MEM,MEM_MAP,PULL_EXISTS,o_f_FAPPLY])
  >~[`Distinct us ts`]
  >- (
    rw[node_scope_def,AllCaseEqs()]>>
    simp[Once scope_fassgs_def])
QED

Theorem arrange_SUC_alt:
  ∀k. n arrange SUC k = n * ((n - 1) arrange k)
Proof
  Induct
  >- simp[arrange_SUC,arrange_n_0]>>
  once_rewrite_tac[arrange_SUC]>>
  pop_assum SUBST1_TAC>>
  ‘n - SUC k = n - 1 - k’ by decide_tac>>
  metis_tac[MULT_ASSOC,MULT_COMM]
QED

Theorem falling_arrange:
  ∀k n. falling n k = n arrange k
Proof
  Induct>>
  rw[Once falling_def]>>
  gs[arrange_n_0,arrange_0_n,arrange_SUC_alt]
QED

Theorem node_scope_count_fassgs:
  count_fassgs ys = SND o_f m ∧
  node_scope bnd m nd = SOME (s,c) ⇒
  count_fassgs ((i,nd)::ys) = SND o_f (m |+ (i,(s,c)))
Proof
  Cases_on ‘nd’>>
  rw[node_scope_def,count_fassgs_def,AllCaseEqs(),OPT_MMAP_FLOOKUP]
  >~ [‘_ arrange _’]
  >- simp[ALL_DISTINCT_CARD_LIST_TO_SET,SORTED_LT_ALL_DISTINCT,falling_arrange]>>
  rpt AP_TERM_TAC>>
  gvs[MAP_MAP_o,MAP_EQ_f,EVERY_MEM,flookup_default_def,FLOOKUP_o_f,FLOOKUP_DEF]
QED

(* The nodes ys are well-formed, and m records their scopes and counts *)
Definition nodes_inv_def:
  nodes_inv bnd ys m ⇔
    EVERY (wf_node (count o_f bnd) o SND) ys ∧
    scope_fassgs ys = SOME ((set o FST) o_f m) ∧
    count_fassgs ys = SND o_f m
End

Theorem check_nodes_wf:
  ∀cs m ys m'.
    check_nodes bnd m cs = INR m' ∧ nodes_inv bnd ys m ⇒
    nodes_inv bnd (REVERSE (MAP SND cs) ++ ys) m'
Proof
  Induct>>
  simp[check_nodes_def,FORALL_PROD,AllCaseEqs(),PULL_EXISTS]>>
  rpt strip_tac>>
  first_x_assum drule>>
  rewrite_tac[GSYM APPEND_ASSOC,APPEND]>>
  disch_then irule>>
  gs[nodes_inv_def]>>
  rpt conj_tac
  >- metis_tac[node_scope_wf_node]
  >- (
    drule_all node_scope_scope_fassgs>>
    simp[])>>
  drule_all node_scope_count_fassgs>>
  simp[]
QED

Theorem check_cstmt_wf:
  check_cstmt ns cs r = INR (k,bnd,c) ⇒
  wf_fassgs (count o_f bnd) (MAP SND (REVERSE cs)) r ∧
  FDOM bnd = count k ∧
  BAG_CARD (fassgs (MAP SND (REVERSE cs)) r) = c
Proof
  simp[check_cstmt_def,AllCaseEqs(),oneline bind_def]>>
  disch_then strip_assume_tac>>
  drule check_nodes_wf>>
  disch_then (qspec_then ‘[]’ mp_tac)>>
  simp[nodes_inv_def,scope_fassgs_def,count_fassgs_def]>>
  strip_tac>>
  gvs[wf_fassgs_def,FLOOKUP_DEF,MAP_REVERSE,EVERY_REVERSE,ALL_DISTINCT_REVERSE,
      MAP_MAP_o,SORTED_LT_ALL_DISTINCT,FDOM_alist_to_fmap,MAP_ZIP,LENGTH_COUNT_LIST,
      COUNT_LIST_COUNT,GSYM count_fassgs_correct,flookup_default_def,FLOOKUP_o_f]
QED

(* A parsed counting statement is well-formed, its domain is the variables
  0 … k-1, and its returned count is the number of objects of the root *)
Theorem parse_cstmt_wf:
  parse_cstmt s = INR (k,dr,xs,r,c) ⇒
  wf_fassgs (count o_f dr) (MAP SND xs) r ∧
  FDOM dr = count k ∧
  BAG_CARD (cstmt_sem dr xs r) = c
Proof
  rw[parse_cstmt_def,AllCaseEqs()]>>
  gvs[sexp_cstmt_def,AllCaseEqs(),oneline bind_def]>>
  PairCases_on ‘x’>>
  gvs[]>>
  drule check_cstmt_wf>>
  strip_tac>>
  gs[cstmt_sem_def,wf_fassgs_stmt_sem]
QED

