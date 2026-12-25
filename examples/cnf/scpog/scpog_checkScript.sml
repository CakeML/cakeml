(*
  Defines the proof checker for SCPOG
*)
Theory scpog_check
Libs
  preamble
Ancestors
  mlvector sptree misc cnf ccnf scpog

(* Implementation *)
Type hint = ``:num list``;
Type var = ``:num``;
Type id = ``:num``;

val _ = temp_bring_to_front_overload "insert" {Name="insert", Thy="sptree"};

(* Proof steps *)
Datatype:
  scpstep =
  | Skip
  | Root ilit
  | RupAdd bool id cclause hint
    (* bool flag indicates whether it is structural *)
  | ArbDel (id list)
  | DeclPro id var (ilit list)
  | DeclSum id var ilit ilit hint
  | DeclSko id var (ilit list)
End

(* The scpog configuration being constructed *)
Datatype:
  scpog_conf =
    <|
       Ev   : num_set;
         (* The declared extension variables *)
       root : int option;
         (* The root literal *)
       scp  : scp;
         (* The SCPOG *)
    |>
End

(* The immutable problem configuration consisting of
  data variables, a max var limit nv, and max clauses nc. *)
Datatype:
  prob_conf =
    <| D : num_set option ; nv : num ; nc: num |>
End

Definition get_data_vars_def:
  get_data_vars pc =
  case pc.D of
    NONE => count (pc.nv+1) DELETE 0
  | SOME D => domain D
End

Definition is_data_var_def:
  is_data_var pc v =
  case pc.D of
    NONE => v ≤ pc.nv
  | SOME D => lookup v D ≠ NONE
End

(* l is a data literal or an extension variable *)
Definition is_data_ext_lit_run_def:
  is_data_ext_lit_run pc Ev l ⇔
    let v = var_ilit l in
    is_data_var pc v ∨
    lookup v Ev ≠ NONE ∧ l > 0
End

Definition declare_root_def:
  declare_root sc l =
    case sc.root of
      NONE =>
        SOME (sc with root := SOME l)
    | SOME _ => NONE
End

(*
  We represent indexed formulas with a mapping
    fml : num |-> vcclause
  and the set tg of the ids of its structural clauses
*)

(* A structural RUP step may only use structural clauses as hints *)
Definition is_rup_tag_def:
  is_rup_tag is_struct fml tg is (C:cclause) ⇔
    (is_struct ⇒ EVERY (λi. i ∈ tg) is) ∧
    is_rup fml (Vector C) is
End

(* freshness wrt current configuration *)
Definition is_fresh_def:
  is_fresh pc sc v ⇔
  pc.nv < v ∧ lookup v sc.Ev = NONE
End

Definition insert_one_def:
  insert_one tag (fml:num |-> vcclause) tg i (c:cclause) =
    case FLOOKUP fml i of
      NONE =>
        SOME (fml |+ (i,Vector c), if tag then i INSERT tg else tg DELETE i)
    | SOME _ => NONE
End

(* Clauses encoding the extension variable
  v <-> l_1 ∧ l_2 ∧ ... ∧ l_n *)
Definition mk_sko_def:
  mk_sko v (ls:int list) =
  let iv = (&v):int in
  MAP (\l. [-iv;l]) ls
End

Definition mk_pro_def:
  mk_pro v (ls:int list) =
  let iv = (&v):int in
  (iv::MAP (\l. -l) ls):: mk_sko v ls
End

Definition check_pro_def:
  check_pro pc sc v ls =
    (EVERY (is_data_ext_lit_run pc sc.Ev) ls ∧
    v ≠ 0n ∧ EVERY (λi. i ≠ 0i) ls ∧
    is_fresh pc sc v)
End

Definition add_node_def[simp]:
  add_node sc v n =
  sc with <| scp := (v,n)::sc.scp; Ev := insert v () sc.Ev |>
End

Definition declare_pro_def:
  declare_pro pc sc (v:num) ls =
  if
    check_pro pc sc v ls
  then
    SOME (mk_pro v ls, add_node sc v (Pro (Vector ls)))
  else
    NONE
End

Definition mk_sum_def:
  mk_sum v ls =
  let iv = (&v):int in
  (-iv::ls):: MAP (\l. [iv;-l]) ls
End

(* At most one of the literals is an input literal, not a node *)
Definition one_input_def:
  one_input nv ls ⇔
  LENGTH (FILTER (λl. var_ilit l ≤ nv) ls) ≤ 1
End

Definition check_sum_def:
  check_sum pc sc v ls =
    (EVERY (is_data_ext_lit_run pc sc.Ev) ls ∧
    v ≠ 0n ∧ EVERY (λi. i ≠ 0i) ls ∧
    one_input pc.nv ls ∧
    is_fresh pc sc v)
End

Definition declare_sum_def:
  declare_sum pc sc (v:num) l1 l2 =
  if
    check_sum pc sc v [l1;l2]
  then
    SOME (mk_sum v [l1;l2], add_node sc v (Sum (Vector [l1;l2])))
  else
    NONE
End

Definition is_forget_lit_run_def:
  is_forget_lit_run pc l ⇔
  case pc.D of NONE => F
  | SOME D =>
    let v = var_ilit l in
    lookup v D = NONE ∧ v ≤ pc.nv
End

Definition check_sko_def:
  check_sko pc sc v ls =
    (EVERY (is_forget_lit_run pc) ls ∧
    v ≠ 0n ∧ EVERY (λi. i ≠ 0i) ls ∧
    is_fresh pc sc v)
End

Definition declare_sko_def:
  declare_sko pc sc (v:num) ls =
  if
    check_sko pc sc v ls
  then
    SOME ([(&v):int], add_node sc v (Sko (Vector ls)))
  else
    NONE
End

Definition insert_list_def:
  (insert_list tag fml tg i [] = SOME (fml,tg)) ∧
  (insert_list tag fml tg i (c::cs) =
  case insert_one tag fml tg i c of
    NONE => NONE
  | SOME (fml',tg') => insert_list tag fml' tg' (i+1) cs)
End

(* Allow arb_delete only when clauses are non-Structural *)
Definition arb_delete_def:
  (arb_delete nc tg [] fml = SOME fml) ∧
  (arb_delete nc tg (i::is) fml =
    if i ≤ nc:num then NONE
    else
    case FLOOKUP fml i of
      NONE => NONE
    | SOME c =>
      if i ∈ tg then NONE
      else arb_delete nc tg is (fml \\ i))
End

Definition check_scpstep_def:
  check_scpstep pc fml tg sc scpstep =
  case scpstep of
  | Skip => SOME (fml,tg,sc)
  | Root l =>
      OPTION_MAP (λsc'. (fml,tg,sc')) (declare_root sc l)
  | RupAdd b n C i0 =>
    if
      is_rup_tag b fml tg i0 C ∧
      EVERY (λi. ¬is_fresh pc sc (var_ilit i) ∧ i ≠ 0) C
    then
      (case insert_one b fml tg n C of
        SOME (fml',tg') => SOME (fml',tg',sc)
      | NONE => NONE)
    else NONE
  | ArbDel ls =>
    OPTION_MAP (λfml'. (fml',tg,sc)) (arb_delete pc.nc tg ls fml)
  | DeclPro n v ls =>
    (case declare_pro pc sc v ls of
      SOME (cs,sc') =>
        (case insert_list T fml tg n cs of
          SOME (fml',tg') => SOME (fml',tg',sc')
        | NONE => NONE)
    | NONE => NONE)
  | DeclSum n v l1 l2 i0 =>
    if is_rup_tag T fml tg i0 [-l1;-l2] then
      (case declare_sum pc sc v l1 l2 of
        SOME (cs,sc') =>
          (case insert_list T fml tg n cs of
            SOME (fml',tg') => SOME (fml',tg',sc')
          | NONE => NONE)
      | NONE => NONE)
    else NONE
  | DeclSko n v ls =>
    (case declare_sko pc sc v ls of
      SOME (cT,sc') =>
        (case insert_one T fml tg n cT of
          SOME (fml',tg') => SOME (fml',tg',sc')
        | NONE => NONE)
    | NONE => NONE)
End

(* Semantic proofs *)
Definition good_pc_def:
  good_pc pc ⇔ get_data_vars pc ⊆ count (pc.nv+1)
End

Theorem good_pc_not_data_var:
  good_pc pc ∧ pc.nv < v ⇒
  v ∉ get_data_vars pc
Proof
  rw[good_pc_def,SUBSET_DEF]>>
  strip_tac>>
  first_x_assum drule>>
  simp[]
QED

Definition extends_over_def:
  extends_over D f g ⇔
  ∀w.
    f w ⇒
    ∃w'.
      agree_on D w w' ∧ g w'
End

Theorem extends_over_refl[simp]:
  extends_over D X X
Proof
  rw[extends_over_def]>>
  first_x_assum (irule_at Any)>>
  simp[]
QED

Theorem extends_over_SUBSET:
  X ⊆ Y ⇒
  extends_over D X Y
Proof
  rw[extends_over_def]>>
  gvs[SUBSET_DEF,IN_DEF]>>
  qexists_tac`w`>>simp[]
QED

(* b = T is for structural only, b = F is for all *)
Definition get_fml_def:
  get_fml b fml tg =
  {toList c | ∃n. FLOOKUP fml n = SOME c ∧ (b ⇒ n ∈ tg)}
End

Theorem get_fml_F:
  get_fml F fml tg = IMAGE toList (FRANGE fml)
Proof
  rw[get_fml_def,EXTENSION,FRANGE_FLOOKUP]>>
  metis_tac[]
QED

Theorem get_fml_T:
  get_fml T fml tg = IMAGE toList (FRANGE (DRESTRICT fml tg))
Proof
  rw[get_fml_def,EXTENSION,FRANGE_FLOOKUP,FLOOKUP_DRESTRICT]>>
  metis_tac[]
QED

Theorem is_rup_tag_sound:
  is_rup_tag b fml tg is C ∧
  satisfies_cfml w (get_fml b fml tg) ⇒
  satisfies_cclause w C
Proof
  Cases_on`b`>>
  rw[is_rup_tag_def,get_fml_F,get_fml_T]>>
  `satisfies_vcclause w (Vector C)` suffices_by
    simp[satisfies_vcclause_def,toList_thm]
  >- (
    irule is_rup_sound>>
    gvs[satisfies_vcfml_eq]>>
    metis_tac[is_rup_DRESTRICT])>>
  irule is_rup_sound>>
  gvs[satisfies_vcfml_eq]>>
  metis_tac[]
QED

Theorem get_fml_insert_one:
  insert_one b fml tg n C = SOME (fml',tg') ⇒
  (get_fml b' fml' tg' =
    if b' ⇒ b then C INSERT get_fml b' fml tg
    else get_fml b' fml tg)
Proof
  strip_tac>>
  Cases_on`b`>>Cases_on`b'`>>
  gvs[insert_one_def,AllCaseEqs()]>>
  rw[get_fml_def,EXTENSION,FLOOKUP_UPDATE]>>
  eq_tac>>rw[]>>
  gvs[PULL_EXISTS,AllCaseEqs(),toList_thm]>>
  metis_tac[toList_thm,NOT_SOME_NONE]
QED

Theorem get_fml_SUBSET:
  (b ⇒ b') ⇒
  get_fml b' fml tg ⊆ get_fml b fml tg
Proof
  rw[get_fml_def,SUBSET_DEF]>>
  metis_tac[]
QED

Theorem get_fml_delete_SUBSET:
  get_fml b (fml \\ n) tg ⊆ get_fml b fml tg
Proof
  rw[get_fml_def,DOMSUB_FLOOKUP_THM,SUBSET_DEF]>>
  metis_tac[]
QED

Theorem arb_delete_subset:
  ∀ls fml. arb_delete nc tg ls fml = SOME fml' ⇒
  get_fml b fml' tg ⊆ get_fml b fml tg
Proof
  Induct>>rw[arb_delete_def]>>
  gvs[AllCaseEqs()]>>
  first_x_assum drule>>
  metis_tac[get_fml_delete_SUBSET,SUBSET_TRANS]
QED

Theorem get_fml_insert_list:
  ∀cs fml tg n.
  insert_list b fml tg n cs = SOME (fml',tg') ⇒
  (get_fml b' fml' tg' =
    if b' ⇒ b then set cs ∪ get_fml b' fml tg
    else get_fml b' fml tg)
Proof
  Induct>>rw[insert_list_def]>>
  gvs[AllCaseEqs()]>>
  first_x_assum drule>>
  drule get_fml_insert_one>>
  rw[EXTENSION]>>
  metis_tac[]
QED

Theorem get_fml_insert_list_F:
  insert_list b fml tg n cs = SOME (fml',tg') ⇒
  get_fml F fml' tg' = set cs ∪ get_fml F fml tg
Proof
  metis_tac[get_fml_insert_list]
QED

Theorem get_fml_insert_list_T:
  insert_list T fml tg n cs = SOME (fml',tg') ⇒
  get_fml T fml' tg' = set cs ∪ get_fml T fml tg
Proof
  metis_tac[get_fml_insert_list]
QED

Theorem mk_sko_sem:
  v ≠ 0 ∧ EVERY (λi. i ≠ 0) ls ⇒
  (
    satisfies_cfml w (set (mk_sko v ls)) ⇔
    (
      (w v ⇒ EVERY (satisfies_ilit w) ls)
    )
  )
Proof
  rw[satisfies_cfml_def,satisfies_fml_gen_def,mk_sko_def]>>
  gvs[MEM_MAP,SF DNF_ss,satisfies_cclause_CONS,satisfies_ilit_neg_num]>>
  eq_tac>>rw[]>>gvs[EVERY_MEM]>>
  gvs[satisfies_cclause_def,MEM_MAP]>>
  metis_tac[]
QED

Theorem mk_pro_sem:
  v ≠ 0 ∧ EVERY (λi. i ≠ 0) ls ⇒
  (
    satisfies_cfml w (set (mk_pro v ls)) ⇔
    (
      (w v ⇔ EVERY (satisfies_ilit w) ls)
    )
  )
Proof
  rw[mk_pro_def,satisfies_cfml_INSERT,mk_sko_sem]>>
  gvs[MEM_MAP,SF DNF_ss,satisfies_cclause_CONS,satisfies_ilit_num]>>
  eq_tac>>rw[]>>gvs[EVERY_MEM]
  >- (
    gvs[satisfies_cclause_def,MEM_MAP]>>
    metis_tac[satisfies_ilit_neg])
  >- (
    gvs[EXISTS_MEM,SF DNF_ss,satisfies_cclause_def,MEM_MAP,PULL_EXISTS]>>
    metis_tac[satisfies_ilit_neg])
QED

Theorem lookup_unit_cases:
  lookup n t = SOME () ∨ lookup n t = NONE
Proof
  Cases_on`lookup n t`>>rw[]
QED

Theorem is_data_var_get_data_vars:
  v ≠ 0 ⇒
  (is_data_var pc v ⇔ v ∈ get_data_vars pc)
Proof
  rw[get_data_vars_def,is_data_var_def]>>
  TOP_CASE_TAC>>gvs[domain_lookup]>>
  metis_tac[lookup_unit_cases,option_CLAUSES]
QED

Theorem is_data_ext_lit_run_bound:
  good_pc pc ∧ is_data_ext_lit_run pc Ev l ⇒
  var_ilit l < pc.nv + 1 ∨ var_ilit l ∈ domain Ev
Proof
  rw[is_data_ext_lit_run_def]
  >- (
    Cases_on`l = 0`
    >- simp[]>>
    gvs[is_data_var_get_data_vars,good_pc_def,SUBSET_DEF])>>
  Cases_on`lookup (var_ilit l) Ev`>>
  gvs[domain_lookup]
QED

Theorem agree_on_vars_clause:
  agree_on (vars_clause C) w w' ⇒
  (satisfies_cclause w C ⇔ satisfies_cclause w' C)
Proof
  rw[vars_clause_def,agree_on_def,PULL_EXISTS,satisfies_cclause_def]>>
  `∀l. MEM l C ⇒ (satisfies_ilit w l ⇔ satisfies_ilit w' l)`
    suffices_by metis_tac[]>>
  rw[]>>
  Cases_on`l = 0`
  >- simp[satisfies_ilit_def]>>
  irule satisfies_ilit_eq>>
  first_x_assum irule>>
  simp[var_ilit_def]>>
  intLib.ARITH_TAC
QED

Theorem equiv_imp_imp = METIS_PROVE [] ``(!x. (P x ⇒ (Q x ⇔ R x))) ⇒ ((!x. P x ⇒ Q x) ⇔ (!x. P x ⇒ R x))``;

Theorem equiv_imp_imp_2 = METIS_PROVE [] ``(!x. (P x ⇒ (Q x ⇔ R x))) ⇒ ((?x. P x ∧ Q x) ⇔ (?x. P x ∧ R x))``;

Theorem agree_on_vars_fml:
  agree_on (vars_fml fml) w w' ⇒
  (satisfies_cfml w fml ⇔ satisfies_cfml w' fml)
Proof
  rw[vars_fml_def,satisfies_cfml_def,satisfies_fml_gen_def]>>
  ho_match_mp_tac equiv_imp_imp>>
  rw[]>>
  match_mp_tac agree_on_vars_clause>>
  irule agree_on_SUBSET>>
  first_x_assum (irule_at Any)>>
  match_mp_tac SUBSET_BIGUNION_I>>
  simp[]
QED

Theorem mk_sum_sem:
  v ≠ 0 ∧ EVERY (λi. i ≠ 0) ls ⇒
  ((satisfies_cfml w (set (mk_sum v ls))) ⇔ (w v ⇔ EXISTS (satisfies_ilit w) ls))
Proof
  rw[satisfies_cfml_def,satisfies_fml_gen_def,mk_sum_def]>>
  gvs[MEM_MAP,SF DNF_ss,satisfies_cclause_CONS,EVERY_MEM,EXISTS_MEM,satisfies_cclause_def,
    satisfies_ilit_num,satisfies_ilit_neg_num]>>
  eq_tac>>rw[]>>
  gvs[]>>
  metis_tac[satisfies_ilit_neg]
QED

Theorem check_scpstep_extends_over:
  good_pc pc ∧
  check_scpstep pc fml tg sc scpstep = SOME (fml',tg',sc') ∧
  vars_fml (get_fml F fml tg) ⊆ count (pc.nv+1) ∪ domain sc.Ev
  ⇒
  extends_over (get_data_vars pc)
    (λw. satisfies_cfml w (get_fml F fml tg))
    (λw. satisfies_cfml w (get_fml F fml' tg'))
Proof
  Cases_on`scpstep`>>
  simp[check_scpstep_def]
  >- ( (* RupAdd *)
    strip_tac>>
    gvs[AllCaseEqs()]>>
    drule is_rup_tag_sound>>
    drule get_fml_insert_one>>
    gvs[extends_over_def]>>
    disch_then kall_tac>>
    strip_tac>>
    rw[]>>
    qexists_tac`w`>>gvs[satisfies_cfml_INSERT]>>
    first_x_assum irule>>
    irule_at Any satisfies_cfml_SUBSET>>
    first_x_assum (irule_at Any)>>
    metis_tac[get_fml_SUBSET])
  >- ( (* ArbDel *)
    rw[]>>
    match_mp_tac extends_over_SUBSET>>
    simp[SUBSET_DEF]>>
    rw[]>>irule_at Any satisfies_cfml_SUBSET>>
    first_x_assum (irule_at Any)>>
    metis_tac[arb_delete_subset])
  >- ( (* DeclPro *)
    strip_tac>>
    gvs[declare_pro_def,AllCaseEqs(),check_pro_def,is_fresh_def]>>
    rename1`mk_pro v ls`>>
    drule_all good_pc_not_data_var>>
    strip_tac>>
    drule get_fml_insert_list_F>>
    simp[]>>
    disch_then kall_tac>>
    drule_at Any mk_pro_sem>>
    rw[extends_over_def]>>
    qexists_tac`λx.
      if x = v then EVERY (satisfies_ilit w) ls else w x`>>
    rw[satisfies_cfml_UNION]
    >- (
      rw[agree_on_def]>>
      IF_CASES_TAC>>gvs[])
    >- (
      match_mp_tac EVERY_CONG>>rw[]>>
      irule satisfies_ilit_eq>>
      rw[]>>
      gvs[EVERY_MEM]>>
      rename1`MEM l ls`>>
      `l ≠ 0` by (strip_tac>>gvs[])>>
      first_x_assum drule>>
      rw[is_data_ext_lit_run_def,is_data_var_get_data_vars])
    >- (
      DEP_ONCE_REWRITE_TAC[agree_on_vars_fml |> GSYM]>>
      rw[agree_on_def]>>
      IF_CASES_TAC>>gvs[SUBSET_DEF]>>
      first_x_assum drule>>gvs[domain_lookup]))
  >- ( (* DeclSum *)
    strip_tac>>
    gvs[declare_sum_def,AllCaseEqs()]>>
    rename1`mk_sum v [l1;l2]`>>
    qmatch_asmsub_abbrev_tac`mk_sum v ls`>>
    gvs[check_sum_def,is_fresh_def]>>
    drule_all good_pc_not_data_var>>
    strip_tac>>
    `v ≠ 0` by gvs[]>>
    drule get_fml_insert_list_F>>
    simp[]>>
    disch_then kall_tac>>rw[]>>
    drule_all mk_sum_sem>>
    rw[extends_over_def]>>
    qexists_tac`λx.
      if x = v then EXISTS (satisfies_ilit w) ls else w x`>>
    rw[satisfies_cfml_UNION]
    >- (
      rw[agree_on_def]>>
      IF_CASES_TAC>>gvs[])
    >- (
      match_mp_tac EXISTS_CONG>>rw[]>>
      irule satisfies_ilit_eq>>
      rw[]>>
      gvs[EVERY_MEM]>>
      first_x_assum drule>>
      rw[is_data_ext_lit_run_def,is_data_var_get_data_vars])
    >- (
      DEP_ONCE_REWRITE_TAC[agree_on_vars_fml |> GSYM]>>
      rw[agree_on_def]>>
      IF_CASES_TAC>>gvs[SUBSET_DEF]>>
      first_x_assum drule>>gvs[domain_lookup]))
  >- ( (* DeclSko *)
    strip_tac>>
    gvs[declare_sko_def,AllCaseEqs(),check_sko_def,is_fresh_def]>>
    rename1`insert_one _ _ _ _ [&v] = _`>>
    drule_all good_pc_not_data_var>>
    strip_tac>>
    drule get_fml_insert_one>>
    simp[]>> rw[]>>
    rw[extends_over_def]>>
    qexists_tac`λx. x = v ∨ w x`>>
    rw[satisfies_cfml_INSERT]
    >- (
      rw[agree_on_def]>>
      metis_tac[])
    >- simp[satisfies_cclause_def,satisfies_ilit_num]
    >- (
      DEP_ONCE_REWRITE_TAC[agree_on_vars_fml |> GSYM]>>
      rw[agree_on_def]>>
      gvs[SUBSET_DEF]>>
      `x ≠ v` by (
        first_x_assum drule>>gvs[domain_lookup]>>
        rw[]>>gvs[]>>
        metis_tac[option_CLAUSES])>>
      simp[]))
QED

Definition check_scpsteps_def:
  (check_scpsteps pc fml tg sc [] = SOME (fml,tg,sc)) ∧
  (check_scpsteps pc fml tg sc (x::xs) =
    case check_scpstep pc fml tg sc x of NONE => NONE
    | SOME (fml',tg',sc') =>
      check_scpsteps pc fml' tg' sc' xs)
End

(* The circuit declared by a list of steps: the literal of its first Root
  step, and its nodes, the most recently declared first *)
Definition circuit_of_def:
  (circuit_of [] = (NONE, [])) ∧
  (circuit_of (step::steps) =
    let (r,ns) = circuit_of steps in
    case step of
      Root l => (SOME l, ns)
    | DeclPro n v ls => (r, ns ++ [(v,Pro (Vector ls))])
    | DeclSum n v l1 l2 i0 => (r, ns ++ [(v,Sum (Vector [l1;l2]))])
    | DeclSko n v ls => (r, ns ++ [(v,Sko (Vector ls))])
    | _ => (r, ns))
End

Theorem check_scpsteps_circuit_of_gen:
  ∀xs fml tg sc.
  check_scpsteps pc fml tg sc xs = SOME (fml',tg',sc') ⇒
  (IS_SOME sc.root ⇒ FST (circuit_of xs) = NONE) ∧
  sc'.scp = SND (circuit_of xs) ++ sc.scp ∧
  sc'.root =
    case FST (circuit_of xs) of NONE => sc.root | SOME r => SOME r
Proof
  Induct>>simp[check_scpsteps_def,circuit_of_def]>>
  rpt gen_tac>>
  pairarg_tac>>simp[]>>
  strip_tac>>gvs[AllCaseEqs()]>>
  first_x_assum drule>>
  simp[]>>
  Cases_on`h`>>
  gvs[check_scpstep_def,AllCaseEqs(),declare_root_def,declare_pro_def,
    declare_sum_def,declare_sko_def]>>
  strip_tac>>gvs[]
QED

Theorem agree_on_trans:
  agree_on D w w' ∧ agree_on D w' w'' ⇒
  agree_on D w w''
Proof
  rw[agree_on_def]
QED

Theorem extends_over_trans:
  extends_over D x y ∧ extends_over D y z ⇒
  extends_over D x z
Proof
  rw[extends_over_def]>>
  metis_tac[agree_on_trans]
QED

Theorem vars_fml_mk_pro:
  v ≠ 0 ∧ EVERY (λi. i ≠ 0) ls ⇒
  vars_fml (set (mk_pro v ls)) =
  v INSERT IMAGE var_ilit (set ls)
Proof
  rw[mk_pro_def,mk_sko_def,vars_fml_def]>>
  simp[LIST_TO_SET_MAP,IMAGE_IMAGE,o_DEF]>>
  rw[EXTENSION,vars_clause_def,PULL_EXISTS,var_ilit_def,MEM_MAP]>>
  eq_tac>>rw[]>>
  gvs[EVERY_MEM]>>
  metis_tac[]
QED

Theorem vars_fml_mk_sum:
  v ≠ 0 ∧ EVERY (λi. i ≠ 0) ls ⇒
  vars_fml (set (mk_sum v ls)) =
  v INSERT IMAGE var_ilit (set ls)
Proof
  rw[mk_sum_def,vars_fml_def]>>
  simp[LIST_TO_SET_MAP,IMAGE_IMAGE,o_DEF]>>
  rw[EXTENSION,vars_clause_def,PULL_EXISTS,var_ilit_def]>>
  eq_tac>>rw[]>>
  gvs[EVERY_MEM]>>
  metis_tac[]
QED

Theorem vars_fml_mk_sko:
  v ≠ 0 ∧ EVERY (λi. i ≠ 0) ls ⇒
  vars_fml (set (mk_sko v ls)) ⊆
  v INSERT IMAGE var_ilit (set ls)
Proof
  rw[mk_sko_def,vars_fml_def]>>
  simp[LIST_TO_SET_MAP,IMAGE_IMAGE,o_DEF]>>
  rw[SUBSET_DEF,vars_clause_def,PULL_EXISTS,var_ilit_def]>>
  metis_tac[]
QED

Theorem check_scpstep_vars_fml:
  good_pc pc ∧
  check_scpstep pc fml tg sc scpstep = SOME (fml',tg',sc') ∧
  vars_fml (get_fml F fml tg) ⊆ count (pc.nv+1) ∪ domain sc.Ev ⇒
  vars_fml (get_fml F fml' tg') ⊆ count (pc.nv+1) ∪ domain sc'.Ev
Proof
  Cases_on`scpstep`>>
  simp[check_scpstep_def]>>rw[]>>gvs[AllCaseEqs()]
  >-
    gvs[declare_root_def,AllCaseEqs()]
  >- (
    drule get_fml_insert_one>>rw[]>>
    gvs[vars_clause_def,var_ilit_def,SUBSET_DEF,EVERY_MEM,PULL_EXISTS]>>
    rw[]>>
    first_x_assum drule>>
    simp[is_fresh_def,domain_lookup]>>
    rename1`lookup xn sc.Ev`>>
    Cases_on`lookup xn sc.Ev`>>rw[])
  >- (
    irule SUBSET_TRANS>>
    first_x_assum (irule_at Any)>>
    metis_tac[arb_delete_subset,vars_fml_SUBSET])
  >- (
    gvs[declare_pro_def,check_pro_def,AllCaseEqs()]>>
    drule_all vars_fml_mk_pro>>
    drule get_fml_insert_list_F>>
    rw[]>>gvs[]
    >- (
      gvs[EVERY_MEM,SUBSET_DEF,PULL_EXISTS]>>
      metis_tac[is_data_ext_lit_run_bound])
    >- (
      gvs[SUBSET_DEF]>>
      metis_tac[]) )
  >- (
    gvs[declare_sum_def,check_sum_def]>>
    rename1`mk_sum v [l1;l2]`>>
    qmatch_asmsub_abbrev_tac`mk_sum v ls`>>
    drule vars_fml_mk_sum>>
    disch_then (qspec_then`ls` mp_tac)>>
    impl_tac >- rw[Abbr`ls`]>>
    drule get_fml_insert_list_F>>
    rw[]
    >- (
      gvs[EVERY_MEM,SUBSET_DEF,PULL_EXISTS]>>
      rw[Abbr`ls`]>>
      metis_tac[is_data_ext_lit_run_bound])
    >- (
      gvs[SUBSET_DEF]>>
      metis_tac[]) )
  >- (
    gvs[declare_sko_def,check_sko_def,AllCaseEqs()]>>
    drule get_fml_insert_one>>
    rw[]
    >-
      simp[vars_clause_def,var_ilit_def,SUBSET_DEF]
    >- (
      gvs[SUBSET_DEF]>>
      metis_tac[]))
QED

Theorem check_scpsteps_extends_over:
  ∀xs fml tg sc.
  good_pc pc ∧
  check_scpsteps pc fml tg sc xs = SOME (fml',tg',sc') ∧
  vars_fml (get_fml F fml tg) ⊆ count (pc.nv+1) ∪ domain sc.Ev
  ⇒
  extends_over (get_data_vars pc)
    (λw. satisfies_cfml w (get_fml F fml tg))
    (λw. satisfies_cfml w (get_fml F fml' tg'))
Proof
  Induct>>simp[check_scpsteps_def]>>
  rpt gen_tac>>
  strip_tac>>
  gvs[AllCaseEqs()]>>
  first_x_assum drule>>
  impl_tac >-
    metis_tac[check_scpstep_vars_fml]>>
  drule_all check_scpstep_extends_over>>
  rw[]>>
  metis_tac[extends_over_trans]
QED

Definition init_sc_def:
  init_sc =
    <| Ev := LN ;
       root := NONE;
       scp := [] |>
End

Theorem check_scpsteps_circuit_of:
  check_scpsteps pc fml tg init_sc xs = SOME (fml',tg',sc') ⇒
  circuit_of xs = (sc'.root, sc'.scp)
Proof
  strip_tac>>
  drule check_scpsteps_circuit_of_gen>>
  namedCases_on`circuit_of xs` ["r ns"]>>
  Cases_on`r`>>
  simp[init_sc_def]
QED

Definition wf_scpn_def:
  wf_scpn (v,scpn) =
  (v ≠ 0n ∧
  case scpn of
    Pro (Vector ls) =>
      EVERY (λi. i ≠ 0) ls
  | Sum (Vector ls) =>
      EVERY (λi. i ≠ 0) ls ∧ LENGTH ls = 2
  | Sko (Vector ls) =>
      EVERY (λi. i ≠ 0) ls
  )
End

Definition one_input_sum_def:
  one_input_sum nv (v,scpn) =
  case scpn of
    Sum (Vector ls) => one_input nv ls
  | _ => T
End

(* Invariant maintained by the configuration *)
Definition conf_inv_def:
  conf_inv pc sc ⇔
  count (pc.nv + 1) ∩ domain sc.Ev = {} ∧
  dir_scp (get_data_vars pc)
    (count (pc.nv+1) DELETE 0 DIFF get_data_vars pc)
    (domain sc.Ev) sc.scp ∧
  EVERY wf_scpn sc.scp ∧
  EVERY (one_input_sum pc.nv) sc.scp ∧
  ALL_DISTINCT (MAP FST sc.scp) ∧ domain sc.Ev = set (MAP FST sc.scp) ∧
  (∀r. deterministic_scp F r sc.scp)
End

Theorem is_data_ext_lit_run_sem:
  domain (Ev:num_set) = set (MAP FST scp) ∧
  is_data_ext_lit_run pc Ev i ∧ i ≠ 0 ⇒
  is_data_ext_lit (get_data_vars pc) scp i
Proof
  strip_tac>>
  `lookup (var_ilit i) Ev ≠ NONE ⇔ MEM (var_ilit i) (MAP FST scp)` by (
    qpat_x_assum`domain _ = _` (simp o single o GSYM)>>
    Cases_on`lookup (var_ilit i) Ev`>>
    simp[domain_lookup])>>
  gvs[is_data_ext_lit_run_def,is_data_ext_lit_def,is_data_var_get_data_vars]
QED

Theorem INTER_INSERT:
  A ∩ (x INSERT B) =
  if x ∈ A then x INSERT (A ∩ B) else A ∩ B
Proof
  rw[EXTENSION]>>metis_tac[]
QED

Theorem all_disjoint_2:
  all_disjoint [X;Y] ⇔
  DISJOINT X Y
Proof
  rw[all_disjoint_def]>>
  `∀i. i < 2 ⇔ i = 0n ∨ i = 1` by
    intLib.ARITH_TAC>>
  rw[SF DNF_ss]>>
  metis_tac[DISJOINT_SYM]
QED

Definition mk_enc_one_def:
  mk_enc_one (v,scpn) =
  case scpn of
    Pro (Vector ls) =>
      mk_pro v ls
  | Sum (Vector ls) => mk_sum v ls
  | Sko (Vector ls) => [[(&v):int]]
End

Theorem EVERY_mk_enc_one_sat_scp:
  D ∩ E = {} ⇒
  ∀ns r.
  EVERY (λn. satisfies_cfml w (set (mk_enc_one n))) ns ∧
  EVERY wf_scpn ns ∧
  is_data_ext_lit D ns r ∧
  dir_scp D Y E ns
  ⇒
  (sat_scp F r ns w ⇔ satisfies_ilit w r)
Proof
  strip_tac>>
  Induct>>rw[sat_scp_def]>>
  Cases_on`h`>>
  gvs[dir_scp_def]>>
  reverse (rw[sat_scp_def])
  >- gvs[is_data_ext_lit_def]>>
  rename1`match_lit rr`>>
  `rr > 0` by (
    gvs[dir_scp_def,is_data_ext_lit_def,EXTENSION]>>
    metis_tac[])>>
  `rr ≠ 0` by intLib.ARITH_TAC>>
  gvs[match_lit_def,AllCasePreds(),mk_enc_one_def,wf_scpn_def]>>
  gvs[mk_pro_sem,mk_sum_sem,satisfies_cfml_INSERT,satisfies_cclause_def,
    satisfies_ilit_match_lit,match_lit_def]>>
  gvs[EVERY_MEM,EXISTS_MEM]>>
  metis_tac[]
QED

Theorem dir_scp_vars_fml_mk_enc_one:
  ∀ns.
  dir_scp D Y E ns ∧
  EVERY wf_scpn ns ∧
  MEM n ns ⇒
  vars_fml (set (mk_enc_one n)) ⊆ D ∪ Y ∪ set (MAP FST ns)
Proof
  Induct>-rw[]>>
  reverse (Cases>>gvs[dir_scp_def]>>rw[]>>gvs[])
  >-
    (gvs[SUBSET_DEF]>>metis_tac[])>>
  gvs[AllCasePreds(),mk_enc_one_def,wf_scpn_def]
  >~ [`vars_clause [_]`]
  >- gvs[vars_clause_def,var_ilit_def,vars_fml_def,SUBSET_DEF]>>
  gvs[vars_fml_mk_pro,vars_fml_mk_sum,is_data_ext_lit_def,EVERY_MEM,SUBSET_DEF,
    MEM_MAP]>>
  metis_tac[ALOOKUP_MEM,FST]
QED

Theorem is_data_ext_lit_imp:
  D ∩ E = {} ∧
  is_data_ext_lit D ns e ∧
  dir_scp D Y E ns ⇒
  (
    (var_ilit e ∉ E ∧ (sat_scp b e ns w ⇔ satisfies_ilit w e)) ∨
    e > 0 ∧ ∃y. MEM y ns ∧ &FST y = e
  )
Proof
  rw[is_data_ext_lit_def]
  >- (
    DEP_REWRITE_TAC[sat_scp_ALOOKUP_NONE]>>
    rw[]>>
    drule dir_scp_MAP_FST>>
    gvs[ALOOKUP_NONE,SUBSET_DEF,MEM_MAP,PULL_EXISTS,EXTENSION]>>
    metis_tac[])>>
  DISJ2_TAC>>simp[]>>
  gvs[MEM_MAP]>>
  `&FST y = e` by metis_tac[var_ilit_int]>>
  metis_tac[]
QED

Theorem sat_scp_mk_enc_one:
  D ∩ E = {} ∧ Y ∩ E = {} ⇒
  ∀ns.
  dir_scp D Y E ns ∧
  EVERY wf_scpn ns ∧
  ALL_DISTINCT (MAP FST ns) ⇒
  ∃w'.
    agree_on (UNIV DIFF E) w w' ∧
    EVERY (λn.
      satisfies_cfml w' (set (mk_enc_one n)) ∧
      (sat_scp F (&(FST n)) ns w ⇔ satisfies_ilit w' (&(FST n)))
    ) ns
Proof
  strip_tac>>
  Induct
  >- (
    rw[sat_scp_def]>>
    metis_tac[agree_on_refl])>>
  Cases>>rw[]>>
  gvs[dir_scp_def]>>
  rename1`agree_on _ w w'`>>
  rename1`wf_scpn (q,r)`>>
  `&q > 0i` by (
      gvs[wf_scpn_def]>>
      intLib.ARITH_TAC)>>
  qexists_tac`λx. if x = q then sat_scp F (&q) ((q,r)::ns) w else w' x`>>
  rw[]
  >- (gvs[agree_on_def] >> rw[])
  >- (
    simp[sat_scp_def,mk_enc_one_def]>>
    namedCases_on`r` ["ls","ls","ls"]>>
    Cases_on`ls`>>gvs[wf_scpn_def]
    >- ( (* Pro *)
      gvs[mk_pro_sem,sat_scp_def,match_lit_def,EVERY_MEM]>>
      ho_match_mp_tac equiv_imp_imp>>
      rw[]>>
      first_x_assum drule>>
      rw[]>>
      drule_all is_data_ext_lit_imp>>
      disch_then (qspecl_then [`w`,`F`] assume_tac)>>gvs[]
      >- (
        match_mp_tac satisfies_ilit_eq>>
        gvs[agree_on_def]>>rw[]>>
        metis_tac[])>>
      last_x_assum drule>>rw[]>>
      match_mp_tac satisfies_ilit_eq>>
      rw[]>>
      gvs[MEM_MAP])
    >- ( (* Sum *)
      gvs[mk_sum_sem,sat_scp_def,match_lit_def,EXISTS_MEM,EVERY_MEM]>>
      ho_match_mp_tac equiv_imp_imp_2>>
      rw[]>>
      first_x_assum drule>>
      rw[]>>
      drule_all is_data_ext_lit_imp>>
      disch_then (qspecl_then [`w`,`F`] assume_tac)>>gvs[]
      >- (
        match_mp_tac satisfies_ilit_eq>>
        gvs[agree_on_def]>>rw[]>>
        metis_tac[])>>
      last_x_assum drule>>rw[]>>
      match_mp_tac satisfies_ilit_eq>>
      rw[]>>gvs[MEM_MAP])
    >- ( (* Sko *)
      simp[satisfies_cfml_def,satisfies_fml_gen_def,satisfies_cclause_def,satisfies_ilit_num,
        match_lit_def]))
  >- gvs[wf_scpn_def,satisfies_ilit_num]
  >- (
    gvs[EVERY_MEM]>>rw[]>>
    last_x_assum drule>>rw[]
    >- (
      qpat_x_assum`satisfies_cfml _ _` mp_tac>>
      match_mp_tac EQ_IMPLIES>>
      match_mp_tac agree_on_vars_fml>>
      rw[agree_on_def]>>rw[]>>
      drule dir_scp_vars_fml_mk_enc_one>>
      simp[EVERY_MEM]>>
      disch_then drule>>
      rw[SUBSET_DEF]>>gvs[EXTENSION]>>
      metis_tac[])
    >- (
      simp[Once sat_scp_def]>>
      `q ≠ FST n` by
        (gvs[MEM_MAP]>>metis_tac[])>>
      simp[]>>
      irule satisfies_ilit_eq>>
      simp[]))
QED

Theorem is_data_ext_lit_run_pos_or_data:
  get_data_vars pc ∩ domain Ev = {} ∧
  is_data_ext_lit_run pc Ev x ∧ x ≠ 0 ⇒
  x > 0 ∨ lookup (var_ilit x) Ev = NONE
Proof
  strip_tac>>
  CCONTR_TAC>>
  gvs[is_data_ext_lit_run_def,is_data_var_get_data_vars,EXTENSION]>>
  first_x_assum (qspec_then`var_ilit x` mp_tac)>>
  Cases_on`lookup (var_ilit x) Ev`>>
  gvs[domain_lookup]
QED

Theorem check_scpstep_conf_inv:
  good_pc pc ∧
  check_scpstep pc fml tg sc scpstep = SOME (fml',tg',sc') ∧
  conf_inv pc sc ∧
  (∀w. EVERY (λn. satisfies_cfml w (set (mk_enc_one n))) sc.scp ⇒
    satisfies_cfml w (get_fml T fml tg)) ⇒
  conf_inv pc sc' ∧
  (∀w. EVERY (λn. satisfies_cfml w (set (mk_enc_one n))) sc'.scp ⇒
    satisfies_cfml w (get_fml T fml' tg'))
Proof
  strip_tac>>
  `get_data_vars pc ∩ domain sc.Ev = {}` by (
    gvs[good_pc_def,conf_inv_def,EXTENSION,SUBSET_DEF]>>
    metis_tac[])>>
  `(∀n. lookup n sc.Ev = NONE ⇒ ALOOKUP sc.scp n = NONE)` by  (
      gvs[conf_inv_def,ALOOKUP_NONE,EXTENSION]>>
      metis_tac[domain_lookup,option_CLAUSES])>>
  namedCases_on`scpstep`
    ["","r","b i C hs","is","i v ls","i v l1 l2 hs","i v ls"]>>
  gvs[check_scpstep_def,AllCaseEqs()]
  >-
    gvs[declare_root_def,conf_inv_def,AllCaseEqs()]
  >- (
    rw[]>>first_x_assum drule>>
    drule is_rup_tag_sound>>
    drule get_fml_insert_one>>
    simp[]>>rw[satisfies_cfml_INSERT])
  >- (
    rw[]>>first_x_assum drule>>
    rw[]>>irule_at Any satisfies_cfml_SUBSET>>
    pop_assum (irule_at Any)>>
    metis_tac[get_fml_SUBSET,arb_delete_subset])
  >- ( (* DeclPro *)
    gvs[declare_pro_def,check_pro_def,conf_inv_def,is_fresh_def,wf_scpn_def,one_input_sum_def,
      AllCaseEqs()]>>
    `EVERY (λx. x > 0 ∨ lookup (var_ilit x) sc.Ev = NONE) ls` by (
      gvs[EVERY_MEM]>>
      metis_tac[is_data_ext_lit_run_pos_or_data])>>
    rw[]
    >-
      gvs[INTER_INSERT]
    >- (
      gvs[dir_scp_def,EVERY_MEM]>>
      rw[]>>
      irule is_data_ext_lit_run_sem>>
      metis_tac[])
    >- (
      gvs[domain_lookup,EXTENSION]>>
      metis_tac[option_CLAUSES])
    >- simp[deterministic_scp_def]
    >- (
      drule get_fml_insert_list_T>>
      disch_then (fn th => DEP_REWRITE_TAC[th])>>
      gvs[mk_enc_one_def,satisfies_cfml_UNION]))
  >- ( (* DeclSum *)
    gvs[declare_sum_def,check_sum_def,conf_inv_def,is_fresh_def,INTER_INSERT,wf_scpn_def,
      one_input_sum_def]>>
    `EVERY (λx. x > 0 ∨ lookup (var_ilit x) sc.Ev = NONE) [l1;l2]` by (
      rw[]>>
      metis_tac[is_data_ext_lit_run_pos_or_data])>>
    rw[]
    >- (
      gvs[dir_scp_def,EVERY_MEM]>>
      rw[]>>
      irule is_data_ext_lit_run_sem>>
      metis_tac[])
    >- (
      gvs[domain_lookup,EXTENSION]>>
      metis_tac[option_CLAUSES])
    >- (
      pop_assum kall_tac>>
      simp[deterministic_scp_def]>>
      rw[all_disjoint_2,DISJOINT_DEF,EXTENSION]>>
      rename1`w ∉ _`>>
      drule is_rup_tag_sound>>strip_tac>>
      drule_at Any sat_scp_mk_enc_one>>
      disch_then (drule_at (Pos last))>>
      disch_then (drule_at (Pos last))>>
      disch_then (drule_at (Pos last))>>
      impl_tac >-
        (gvs[EXTENSION]>>metis_tac[])>>
      disch_then (qspecl_then[`w`] assume_tac)>>gvs[]>>
      rename1`agree_on _ w w'`>>
      CCONTR_TAC>>gvs[IN_DEF]>>
      imp_res_tac is_data_ext_lit_run_sem>>
      `satisfies_ilit w' l1` by (
        drule_all is_data_ext_lit_imp>>
        disch_then (qspecl_then [`w`,`F`] assume_tac)>>gvs[]
        >- (
          pop_assum mp_tac>>
          match_mp_tac EQ_IMPLIES>>
          match_mp_tac satisfies_ilit_eq>>
          gvs[agree_on_def])>>
        gvs[EVERY_MEM,MEM_MAP])>>
      `satisfies_ilit w' l2` by (
        qpat_x_assum`_ _ _ l1` kall_tac>>
        drule_all is_data_ext_lit_imp>>
        disch_then (qspecl_then [`w`,`F`] assume_tac)>>gvs[]
        >- (
          pop_assum mp_tac>>
          match_mp_tac EQ_IMPLIES>>
          match_mp_tac satisfies_ilit_eq>>
          gvs[agree_on_def])>>
        gvs[EVERY_MEM,MEM_MAP])>>
      gvs[satisfies_cclause_def,satisfies_ilit_neg,SF DNF_ss]>>
      first_x_assum(qspec_then`w'` mp_tac)>>
      impl_tac >- (
        first_x_assum irule>>
        metis_tac[EVERY_CONJ])>>
      simp[])
    >- (
      drule get_fml_insert_list_T>>
      disch_then (fn th => DEP_REWRITE_TAC[th])>>
      gvs[mk_enc_one_def,satisfies_cfml_UNION]))
  >- ( (* DeclSko *)
    gvs[declare_sko_def,check_sko_def,conf_inv_def,is_fresh_def,wf_scpn_def,one_input_sum_def,
      AllCaseEqs()]>>
    `EVERY (λx. x > 0 ∨ lookup (var_ilit x) sc.Ev = NONE) ls` by (
      gvs[EVERY_MEM]>>rw[]>>last_x_assum drule>>
      gvs[is_forget_lit_run_def,EXTENSION]>>
      rw[AllCasePreds()]>>last_x_assum drule>>rw[]>>
      `var_ilit x < pc.nv + 1` by fs[]>>
      DISJ2_TAC>>
      metis_tac[option_CLAUSES,domain_lookup])>>
    rw[]
    >-
      gvs[INTER_INSERT]
    >- (
      gvs[dir_scp_def,EVERY_MEM]>>
      rpt strip_tac>>
      rename1`MEM l ls`>>
      `l ≠ 0` by (strip_tac>>gvs[])>>
      qpat_x_assum`∀e. _ ⇒ is_forget_lit_run _ _` drule>>
      strip_tac>>
      gvs[is_forget_lit_run_def,AllCasePreds(),get_data_vars_def,
        domain_lookup])
    >- (
      gvs[domain_lookup,EXTENSION]>>
      metis_tac[option_CLAUSES])
    >- simp[deterministic_scp_def]
    >- (
      drule get_fml_insert_one>>
      disch_then (fn th => DEP_REWRITE_TAC[th])>>
      gvs[mk_enc_one_def,satisfies_cfml_INSERT]))
QED

Theorem check_scpsteps_conf_inv:
  ∀xs fml tg sc.
  good_pc pc ∧
  check_scpsteps pc fml tg sc xs = SOME (fml',tg',sc') ∧
  conf_inv pc sc ∧
  (∀w. EVERY (λn. satisfies_cfml w (set (mk_enc_one n))) sc.scp ⇒
    satisfies_cfml w (get_fml T fml tg)) ⇒
  conf_inv pc sc' ∧
  (∀w. EVERY (λn. satisfies_cfml w (set (mk_enc_one n))) sc'.scp ⇒
    satisfies_cfml w (get_fml T fml' tg'))
Proof
  Induct>>rw[check_scpsteps_def] >>gvs[AllCaseEqs()]>>
  metis_tac[check_scpstep_conf_inv]
QED

Theorem check_scpsteps_init_conf_inv:
  good_pc pc ∧
  check_scpsteps pc fml {} init_sc xs = SOME (fml',tg',sc') ⇒
  conf_inv pc sc' ∧
  (∀w. EVERY (λn. satisfies_cfml w (set (mk_enc_one n))) sc'.scp ⇒
    satisfies_cfml w (get_fml T fml' tg'))
Proof
  strip_tac>>
  drule check_scpsteps_conf_inv>>
  disch_then drule>>
  impl_tac >-
    simp[conf_inv_def,init_sc_def,dir_scp_def,deterministic_scp_def,
      get_fml_def,satisfies_cfml_def,satisfies_fml_gen_def]>>
  simp[]
QED

Definition get_input_fml_def:
  get_input_fml nc fml =
    {toList c | ∃n. 1 ≤ n ∧ n ≤ nc:num ∧ FLOOKUP fml n = SOME c}
End

Definition wf_clause_def:
  wf_clause (C:cclause) ⇔ ¬ MEM 0 C
End

Definition final_conditions_def:
  final_conditions fml r nc scp ⇔
    Vector [r] ∈ FRANGE fml ∧
    ∀C w.
      C ∈ get_input_fml nc fml ∧
      ¬satisfies_cclause w C ⇒
      ¬sat_scp T r scp w
End

Theorem get_input_fml_insert_one:
  insert_one b fml tg n C = SOME (fml',tg') ⇒
  get_input_fml nc fml ⊆ get_input_fml nc fml'
Proof
  rw[insert_one_def,AllCaseEqs(),get_input_fml_def,SUBSET_DEF]>>
  rename1`FLOOKUP fml m = SOME c`>>
  simp[]>>
  qexists_tac`m`>>
  rw[FLOOKUP_UPDATE]>>gvs[]
QED

Theorem get_input_fml_insert_list:
  ∀cs n fml tg.
  insert_list b fml tg n cs = SOME (fml',tg') ⇒
  get_input_fml nc fml ⊆ get_input_fml nc fml'
Proof
  Induct>>rw[insert_list_def]>>
  gvs[AllCaseEqs()]>>
  drule get_input_fml_insert_one>>
  metis_tac[SUBSET_TRANS]
QED

Theorem get_input_fml_arb_delete:
  ∀ls fml.
  arb_delete nc tg ls fml = SOME fml' ⇒
  get_input_fml nc fml ⊆ get_input_fml nc fml'
Proof
  Induct>>rw[arb_delete_def]>>
  gvs[AllCaseEqs()]>>
  irule SUBSET_TRANS>>
  first_x_assum drule>>
  disch_then (irule_at Any)>>
  simp[get_input_fml_def,SUBSET_DEF,DOMSUB_FLOOKUP_THM]>>
  metis_tac[]
QED

Theorem get_fml_T_arb_delete:
  ∀ls fml.
  arb_delete nc tg ls fml = SOME fml' ⇒
  get_fml T fml' tg = get_fml T fml tg
Proof
  Induct>>rw[arb_delete_def]>>
  gvs[AllCaseEqs()]>>
  first_x_assum drule>>
  rw[get_fml_def,EXTENSION,DOMSUB_FLOOKUP_THM]>>
  metis_tac[]
QED

(*
  The input clauses are never deleted.
*)
Theorem check_scpstep_preserved_1:
  check_scpstep pc fml tg sc scpstep = SOME (fml',tg',sc') ⇒
  get_input_fml pc.nc fml ⊆ get_input_fml pc.nc fml'
Proof
  strip_tac>>
  Cases_on`scpstep`>>
  gvs[check_scpstep_def,AllCaseEqs()]>>rw[]>>
  metis_tac[get_input_fml_insert_one,get_input_fml_arb_delete,get_input_fml_insert_list]
QED

Theorem check_scpsteps_preserved_1:
  ∀xs fml tg sc.
  check_scpsteps pc fml tg sc xs = SOME (fml',tg',sc') ⇒
  get_input_fml pc.nc fml ⊆ get_input_fml pc.nc fml'
Proof
  Induct>>rw[check_scpsteps_def] >>gvs[AllCaseEqs()]>>
  metis_tac[check_scpstep_preserved_1,SUBSET_TRANS]
QED

Theorem check_scpstep_preserved_2:
  check_scpstep pc fml tg sc scpstep = SOME (fml',tg',sc') ∧
  EVERY (λn. set (mk_enc_one n) ⊆ get_fml T fml tg) sc.scp ⇒
  EVERY (λn. set (mk_enc_one n) ⊆ get_fml T fml' tg') sc'.scp
Proof
  strip_tac>>
  Cases_on`scpstep`>>
  gvs[check_scpstep_def,AllCaseEqs(),EVERY_MEM]>>rw[]
  >-
    gvs[declare_root_def,AllCaseEqs()]
  >- (
    drule get_fml_insert_one>>
    rw[]>>
    first_x_assum drule>>
    simp[SUBSET_DEF] )
  >-
    metis_tac[get_fml_T_arb_delete]
  >~ [`declare_sko`]
  >- (
    drule get_fml_insert_one>>
    rw[]>>
    gvs[declare_sko_def,AllCaseEqs(),mk_enc_one_def]>>
    first_x_assum drule>>
    simp[SUBSET_DEF])>>
  drule get_fml_insert_list_T>>
  rw[]>>
  gvs[declare_pro_def,declare_sum_def,AllCaseEqs(),mk_enc_one_def]>>
  metis_tac[SUBSET_UNION,SUBSET_TRANS]
QED

Theorem check_scpsteps_preserved_2:
  ∀xs fml tg sc.
  check_scpsteps pc fml tg sc xs = SOME (fml',tg',sc') ∧
  EVERY (λn. set (mk_enc_one n) ⊆ get_fml T fml tg) sc.scp ⇒
  EVERY (λn. set (mk_enc_one n) ⊆ get_fml T fml' tg') sc'.scp
Proof
  Induct>>rw[check_scpsteps_def] >>gvs[AllCaseEqs()]>>
  metis_tac[check_scpstep_preserved_2,SUBSET_TRANS]
QED

Theorem final_conditions_extends_over:
  D ∩ E = {} ∧ Y ∩ E = {} ∧
  dir_scp D Y E ns ∧
  EVERY wf_scpn ns ∧ r ≠ 0 ∧
  is_data_ext_lit D ns r ∧
  ALL_DISTINCT (MAP FST ns) ∧
  EVERY (λn. set (mk_enc_one n) ⊆ get_fml T fml tg) ns ∧
  final_conditions fml r nc ns ⇒
  extends_over D (λw. satisfies_cfml w (get_fml F fml tg))
    (sat_scp F r ns) ∧
  extends_over D (sat_scp T r ns)
    (λw. satisfies_cfml w (get_input_fml nc fml))
Proof
  rw[final_conditions_def,AllCasePreds()]>>
  simp[]>>
  rw[extends_over_def]
  >- (
    qexists_tac`w`>>simp[]>>
    DEP_REWRITE_TAC[GEN_ALL EVERY_mk_enc_one_sat_scp]>>
    first_x_assum (irule_at Any)>>
    first_x_assum (irule_at Any)>>
    first_x_assum (irule_at Any)>>
    simp[]>>
    CONJ_TAC >- (
      gvs[satisfies_cfml_def,satisfies_fml_gen_def,EVERY_MEM,SUBSET_DEF]>>rw[]>>
      last_x_assum drule_all>>
      rw[]>>first_x_assum irule>>
      gvs[get_fml_def]>>
      metis_tac[])>>
    gvs[satisfies_cfml_def,satisfies_fml_gen_def,get_fml_F,PULL_EXISTS]>>
    first_x_assum drule>>
    simp[satisfies_cclause_def,toList_thm])
  >- (
    qexists_tac`w`>>simp[]>>
    gvs[satisfies_cfml_def,satisfies_fml_gen_def]>>
    metis_tac[])
QED

Theorem get_fml_build_cfml_F[simp]:
  get_fml F (build_cfml k (MAP Vector fmlls)) tg = set fmlls
Proof
  rw[get_fml_F,range_build_cfml,EXTENSION,MEM_MAP,PULL_EXISTS,toList_thm]
QED

Theorem get_fml_T_EMPTY[simp]:
  get_fml T fml {} = {}
Proof
  rw[get_fml_def,EXTENSION]
QED

Theorem get_input_fml_build_cfml[simp]:
  get_input_fml (LENGTH fmlls) (build_cfml 1 (MAP Vector fmlls)) = set fmlls
Proof
  rw[get_input_fml_def,build_cfml_def,lookup_build_fml,EXTENSION]>>
  eq_tac>>rw[MEM_EL]
  >- (qexists_tac`n-1`>>simp[EL_MAP,toList_thm])>>
  qexists_tac`Vector (EL n fmlls)`>>
  simp[toList_thm]>>
  qexists_tac`n+1`>>simp[EL_MAP]
QED

(*** One Boolean evaluation of a circuit, from a truth value for each literal.
  It shows that a circuit implies a clause, and that it is decomposable. ***)

(* A product or Skolem node is true if some argument is, a sum if Q holds of
  its arguments. A literal that is not a node has the value given by f.

  With Q = EVERY this follows falsity: if f only holds of false literals,
  eval_scp only holds of false nodes.
  With Q = EXISTS it follows occurrence: if f holds of the literals of a
  variable, eval_scp holds of the nodes above it. *)
Definition eval_scp_def:
  (eval_scp Q f (r:int) [] = f r) ∧
  (eval_scp Q f r ((v,n)::ns) =
    if v = var_ilit r then
      case n of
        Pro (Vector ls) => EXISTS (λi. eval_scp Q f i ns) ls
      | Sum (Vector ls) => Q (λi. eval_scp Q f i ns) ls
      | Sko (Vector ls) => EXISTS (λi. eval_scp Q f i ns) ls
    else
      eval_scp Q f r ns)
End

(* Some product or Skolem node has two argument positions that are true *)
Definition overlap_scp_def:
  (overlap_scp Q f [] = F) ∧
  (overlap_scp Q f ((v,n)::ns) =
    ((case n of
        Pro (Vector ls) => 1 < LENGTH (FILTER (λi. eval_scp Q f i ns) ls)
      | Sum (Vector ls) => F
      | Sko (Vector ls) => 1 < LENGTH (FILTER (λi. eval_scp Q f i ns) ls)) ∨
    overlap_scp Q f ns))
End

Theorem eval_scp_ALOOKUP_NONE:
  ∀ns.
  ALOOKUP ns (var_ilit r) = NONE ⇒
  (eval_scp Q f r ns ⇔ f r)
Proof
  Induct>-rw[eval_scp_def]>>
  Cases>>
  rw[eval_scp_def]
QED

(* If f only holds of literals that w falsifies, then so does eval_scp *)
Theorem eval_scp_EVERY_not_sat_scp:
  D ∩ E = {} ∧ Y ∩ E = {} ∧
  (∀l. f l ⇒ ¬satisfies_ilit w l) ⇒
  ∀ns r.
  dir_scp D Y E ns ∧
  (var_ilit r ∈ E ⇒ r > 0) ∧
  eval_scp EVERY f r ns ⇒
  ¬sat_scp T r ns w
Proof
  strip_tac>>
  Induct
  >- rw[eval_scp_def,sat_scp_def]>>
  Cases>>
  rename1`(v,n)::ns`>>
  rw[eval_scp_def,sat_scp_def,dir_scp_def]>>
  gvs[match_lit_def]>>
  namedCases_on`n` ["ls","ls","ls"]>>
  Cases_on`ls`>>
  gvs[EVERY_MEM,EXISTS_MEM,is_data_ext_lit_def,EXTENSION]>>
  metis_tac[]
QED

Theorem eval_scp_EXISTS_vars_scp:
  ∀ns r.
  eval_scp EXISTS (λl. var_ilit l = x) r ns ⇔
  x ∈ vars_scp T r ns
Proof
  Induct
  >- (rw[eval_scp_def,vars_scp_def]>>metis_tac[])>>
  Cases>>
  rw[eval_scp_def,vars_scp_def]>>
  ntac 2 TOP_CASE_TAC>>
  rw[EXISTS_MEM,PULL_EXISTS]>>
  metis_tac[]
QED

(* Only the variables in D and Y have to be tested *)
Theorem overlap_scp_decomposable_scp:
  ∀ns r.
  (∀x. x ∈ D ∪ Y ⇒ ¬overlap_scp EXISTS (λl. var_ilit l = x) ns) ∧
  dir_scp D Y E ns ⇒
  decomposable_scp T r ns
Proof
  Induct
  >- rw[decomposable_scp_def]>>
  Cases>>
  rename1`(v,n)::ns`>>
  rw[]>>
  `∀r. decomposable_scp T r ns` by (
    rw[]>>
    first_x_assum irule>>
    gvs[dir_scp_def,overlap_scp_def]>>
    metis_tac[])>>
  rw[decomposable_scp_def]>>
  `∀ls. EVERY (λl. var_ilit l ∈ D ∪ Y ∨ MEM (var_ilit l) (MAP FST ns)) ls ∧
    (∀x. x ∈ D ∪ Y ⇒
      LENGTH (FILTER (λi. x ∈ vars_scp T i ns) ls) ≤ 1) ⇒
    all_disjoint (MAP (λi. vars_scp T i ns) ls)` by (
    rw[]>>
    irule all_disjoint_FILTER>>
    rw[]>>
    Cases_on`x ∈ D ∪ Y`
    >- gvs[]>>
    `FILTER (λi. x ∈ vars_scp T i ns) ls = []` by (
      rw[FILTER_EQ_NIL,EVERY_MEM]>>
      rename1`MEM i ls`>>
      `vars_scp T i ns ⊆ D ∪ Y` by (
        irule vars_scp_SUBSET>>
        fs[dir_scp_def,EVERY_MEM]>>
        metis_tac[])>>
      metis_tac[SUBSET_DEF])>>
    simp[])>>
  ntac 2 TOP_CASE_TAC>>
  gvs[dir_scp_def,overlap_scp_def,eval_scp_EXISTS_vars_scp,NOT_LESS]>>
  first_x_assum irule>>
  gvs[EVERY_MEM,is_data_ext_lit_def]>>
  metis_tac[]
QED

Theorem eval_scp_EXISTS_F:
  ∀ns r. ¬eval_scp EXISTS (λl. F) r ns
Proof
  Induct
  >- rw[eval_scp_def]>>
  Cases>>
  rw[eval_scp_def]>>
  ntac 2 TOP_CASE_TAC>>
  rw[]
QED

Theorem overlap_scp_EXISTS_F:
  ∀ns. ¬overlap_scp EXISTS (λl. F) ns
Proof
  Induct
  >- rw[overlap_scp_def]>>
  Cases>>
  rw[overlap_scp_def,eval_scp_EXISTS_F]>>
  ntac 2 TOP_CASE_TAC>>
  rw[]
QED

(* The circuit is decomposable, and implies every input clause: assuming that
  the input literals of a clause are false makes the root false *)
Definition check_inputs_scp_def:
  check_inputs_scp r pc scp fml =
  if
    (∀x. 1 ≤ x ∧ x ≤ pc.nv ⇒
      ¬overlap_scp EXISTS (λl. var_ilit l = x) scp) ∧
    (∀C. C ∈ get_input_fml pc.nc fml ⇒
      eval_scp EVERY (λl. MEM l C ∧ var_ilit l ≤ pc.nv) r scp)
  then
    SOME (INR r)
  else NONE
End

Definition check_final_def:
  check_final pc sc fml =
  case sc.root of
    NONE => NONE
  | SOME r =>
    if r = 0
    then
      if Vector [] ∈ FRANGE fml
      then SOME (INL())
      else NONE
    else
      if is_data_ext_lit_run pc sc.Ev r ∧
         Vector [r] ∈ FRANGE fml
      then
        check_inputs_scp r pc sc.scp fml
      else
        NONE
End

Theorem eval_scp_EXISTS_0:
  ∀ns r.
  EVERY wf_scpn ns ∧ r ≠ 0 ⇒
  ¬eval_scp EXISTS (λl. l = 0) r ns
Proof
  Induct
  >- rw[eval_scp_def]>>
  Cases>>
  rw[eval_scp_def]>>
  ntac 2 TOP_CASE_TAC>>
  gvs[wf_scpn_def,EVERY_MEM,EXISTS_MEM]>>
  metis_tac[]
QED

(* No argument is 0, so the check does not have to test the variable 0 *)
Theorem overlap_scp_EXISTS_0:
  ∀ns.
  EVERY wf_scpn ns ⇒
  ¬overlap_scp EXISTS (λl. l = 0) ns
Proof
  Induct
  >- rw[overlap_scp_def]>>
  Cases>>
  rw[overlap_scp_def]>>
  ntac 2 TOP_CASE_TAC>>
  gvs[wf_scpn_def]>>
  rename1`FILTER _ ls`>>
  `FILTER (λi. eval_scp EXISTS (λl. l = 0) i ns) ls = []` by (
    simp[FILTER_EQ_NIL]>>
    qpat_x_assum`EVERY _ ls` mp_tac>>
    match_mp_tac EVERY_MONOTONIC>>
    rw[]>>
    irule eval_scp_EXISTS_0>>
    simp[])>>
  fs[]
QED

(* Guarantees preservation of all models
  + only data variables in the circuit
  + syntactic well-formedness
  + decomposability
  + deterministic *)
Theorem scpog_soundness:
  good_pc pc ∧ pc.nc = LENGTH fmlls ∧
  EVERY (λC. vars_clause C ⊆ count (pc.nv + 1)) fmlls ∧
  check_scpsteps pc (build_cfml 1 (MAP Vector fmlls)) {} init_sc xs =
    SOME (fml',tg',sc') ∧
  check_final pc sc' fml' = SOME (INR r) ⇒
  models (get_data_vars pc) (sat_scp F r sc'.scp) =
    models (get_data_vars pc) {w | satisfies_cfml w (set fmlls)} ∧
  vars_scp F r sc'.scp ⊆ get_data_vars pc ∧
  wf_scp pc.nv (get_data_vars pc) r sc'.scp ∧
  decomposable_scp F r sc'.scp ∧
  deterministic_scp F r sc'.scp
Proof
  strip_tac>>
  gvs[check_final_def,AllCaseEqs()]>>
  drule check_scpsteps_extends_over>>
  disch_then drule>>
  simp[init_sc_def]>>
  impl_tac >- (
    simp[SUBSET_DEF,vars_fml_def,PULL_EXISTS]>>
    gvs[EVERY_MEM,SUBSET_DEF]>>
    metis_tac[])>>
  strip_tac>>
  drule_all check_scpsteps_init_conf_inv>>
  strip_tac>>
  gvs[check_inputs_scp_def]>>
  `decomposable_scp T r sc'.scp` by (
    gvs[conf_inv_def]>>
    irule overlap_scp_decomposable_scp>>
    first_assum (irule_at Any)>>
    rpt strip_tac>>
    Cases_on`x = 0`
    >- gvs[overlap_scp_EXISTS_0]>>
    `x ≤ pc.nv` by (
      CCONTR_TAC>>
      gvs[NOT_LESS_EQUAL]>>
      metis_tac[good_pc_not_data_var])>>
    `1 ≤ x` by simp[]>>
    metis_tac[])>>
  gvs[conf_inv_def]>>
  reverse(rw[wf_scp_def,DISJOINT_DEF])
  >- metis_tac[decomposable_scp_T_to_F]
  >- metis_tac[is_data_ext_lit_run_sem]
  >- metis_tac[vars_scp_F_SUBSET,is_data_ext_lit_run_sem]>>
  drule_all is_data_ext_lit_run_sem>>
  rw[]>>
  drule_at Any final_conditions_extends_over>>
  gvs[]>>
  disch_then (drule_at Any)>>
  disch_then (qspecl_then [`tg'`,`pc.nc`,`fml'`] mp_tac)>>
  impl_tac >- (
    CONJ_ASM1_TAC >- (
      gvs[good_pc_def,SUBSET_DEF,EXTENSION]>>
      metis_tac[] )>>
    CONJ_ASM1_TAC >- (
      gvs[good_pc_def,SUBSET_DEF,EXTENSION]>>
      metis_tac[])>>
    CONJ_TAC >- (
      irule check_scpsteps_preserved_2>>
      first_x_assum (irule_at Any)>>
      simp[init_sc_def])>>
    rw[final_conditions_def]>>
    irule eval_scp_EVERY_not_sat_scp>>
    qpat_assum`dir_scp _ _ _ _` (irule_at Any)>>
    first_x_assum (drule_then (irule_at Any))>>
    gvs[is_data_ext_lit_def,satisfies_cclause_def,EXTENSION]>>
    metis_tac[])>>
  rw[]>>
  gvs[extends_over_def]>>
  rw[EXTENSION,models_def]>>eq_tac>>rw[]
  >- (
    drule_at Any agree_on_sat_scp_F_to_T>>
    simp[]>>
    disch_then (drule_at Any)>>
    disch_then(qspec_then `w` mp_tac)>>
    impl_tac >- (
      gvs[IN_DEF,EXTENSION,good_pc_def,SUBSET_DEF]>>
      metis_tac[])>>
    rw[]>>
    first_x_assum drule>>rw[]>>
    `satisfies_cfml w'' (set fmlls)` by (
      irule satisfies_cfml_SUBSET>>
      pop_assum (irule_at Any)>>
      drule check_scpsteps_preserved_1>>
      simp[])>>
    gvs[]>>
    pop_assum (irule_at Any)>>
    rw[]>>
    gvs[agree_on_def,IN_DEF]>>
    metis_tac[])
  >- (
    first_x_assum drule>>rw[]>>
    first_x_assum drule>>rw[]>>
    simp[IN_DEF]>>
    pop_assum (irule_at Any)>>
    gvs[agree_on_def,IN_DEF]>>
    metis_tac[])
QED

Theorem scpog_soundness_special:
  good_pc pc ∧
  EVERY (λC. vars_clause C ⊆ count (pc.nv + 1)) fmlls ∧
  check_scpsteps pc (build_cfml kc (MAP Vector fmlls)) {} init_sc xs =
    SOME (fml',tg',sc') ∧
  check_final pc sc' fml' = SOME (INL ()) ⇒
  {w | satisfies_cfml w (set fmlls)} = {}
Proof
  strip_tac>>
  drule check_scpsteps_extends_over>>
  disch_then drule>>
  simp[init_sc_def]>>
  impl_tac >- (
    simp[SUBSET_DEF,vars_fml_def,PULL_EXISTS]>>
    gvs[EVERY_MEM,SUBSET_DEF]>>
    metis_tac[])>>
  strip_tac>>
  rw[EXTENSION]>>
  CCONTR_TAC>>gvs[]>>
  gvs[extends_over_def]>>
  first_x_assum drule>>
  strip_tac>>
  gvs[check_final_def,satisfies_cfml_def,satisfies_fml_gen_def,AllCaseEqs(),check_inputs_scp_def,get_fml_F,PULL_EXISTS]>>
  first_x_assum drule>>
  simp[satisfies_cclause_def,toList_thm]
QED
