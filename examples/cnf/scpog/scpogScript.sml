(*
  Defines the proof checker for SCPOG
*)
Theory scpog
Libs
  preamble
Ancestors
  mlstring mllist mlvector sptree mergesort misc cnf ccnf scpog_cnf mlint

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
    NONE => count (pc.nv+1)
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

Definition declare_pro_def:
  declare_pro pc sc (v:num) ls =
  if
    check_pro pc sc v ls
  then
    SOME (mk_pro v ls,
      (sc with
        <| scp := (v,Pro ls)::sc.scp;
           Ev := insert v () sc.Ev|>))
  else
    NONE
End

Definition mk_sum_def:
  mk_sum v ls =
  let iv = (&v):int in
  (-iv::ls):: MAP (\l. [iv;-l]) ls
End

Definition check_sum_def:
  check_sum pc sc v ls =
    (EVERY (is_data_ext_lit_run pc sc.Ev) ls ∧
    v ≠ 0n ∧ EVERY (λi. i ≠ 0i) ls ∧
    is_fresh pc sc v)
End

Definition declare_sum_def:
  declare_sum pc sc (v:num) l1 l2 =
  if
    check_sum pc sc v [l1;l2]
  then
    SOME (mk_sum v [l1;l2] ,
      (sc with
        <| scp := (v,Sum [l1;l2])::sc.scp;
           Ev := insert v () sc.Ev|>))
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
    SOME ([(&v):int],
      (sc with
        <| scp := (v,Sko ls)::sc.scp;
           Ev := insert v () sc.Ev|>))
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
  is_data_var pc v ⇔
  v ∈ get_data_vars pc
Proof
  rw[get_data_vars_def,is_data_var_def]>>
  TOP_CASE_TAC>>gvs[domain_lookup]>>
  metis_tac[lookup_unit_cases,option_CLAUSES]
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
    | DeclPro n v ls => (r, ns ++ [(v,Pro ls)])
    | DeclSum n v l1 l2 i0 => (r, ns ++ [(v,Sum [l1;l2])])
    | DeclSko n v ls => (r, ns ++ [(v,Sko ls)])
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
      gvs[EVERY_MEM,is_data_ext_lit_run_def,SUBSET_DEF,PULL_EXISTS,good_pc_def,is_data_var_get_data_vars]>>
      rw[]>>first_x_assum drule>>
      gvs[domain_lookup]>>
      metis_tac[lookup_unit_cases,option_CLAUSES])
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
      gvs[EVERY_MEM,is_data_ext_lit_run_def,SUBSET_DEF,PULL_EXISTS,good_pc_def,is_data_var_get_data_vars]>>
      rw[Abbr`ls`]>>
      gvs[domain_lookup]>>
      metis_tac[lookup_unit_cases,option_CLAUSES])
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

Definition wf_scp_def:
  wf_scp (v,scpn) =
  (v ≠ 0n ∧
  case scpn of
    Pro ls =>
      EVERY (λi. i ≠ 0) ls
  | Sum ls =>
      EVERY (λi. i ≠ 0) ls ∧ LENGTH ls = 2
  | Sko ls =>
      EVERY (λi. i ≠ 0) ls
  )
End

(* Invariant maintained by the configuration *)
Definition conf_inv_def:
  conf_inv pc sc ⇔
  count (pc.nv + 1) ∩ domain sc.Ev = {} ∧
  dir_scp (get_data_vars pc)
    (count (pc.nv+1) DELETE 0 DIFF get_data_vars pc)
    (domain sc.Ev) sc.scp ∧
  EVERY wf_scp sc.scp ∧
  ALL_DISTINCT (MAP FST sc.scp) ∧ domain sc.Ev = set (MAP FST sc.scp) ∧
  (∀r. deterministic_scp F r sc.scp)
End

Theorem is_data_ext_lit_run_sem:
  domain (Ev:num_set) = set (MAP FST scp) ∧
  is_data_ext_lit_run pc Ev i ⇒
  is_data_ext_lit (get_data_vars pc) scp i
Proof
  rw[is_data_ext_lit_run_def,is_data_ext_lit_def,is_data_var_get_data_vars] >>
  gvs[domain_lookup,MEM_MAP,EXTENSION]>>
  metis_tac[lookup_unit_cases,option_CLAUSES]
QED

Theorem INTER_INSERT:
  A ∩ (x INSERT B) =
  if x ∈ A then x INSERT (A ∩ B) else A ∩ B
Proof
  rw[EXTENSION]>>metis_tac[]
QED

Theorem vars_scp_ALOOKUP_NONE:
  ∀ns.
  ALOOKUP ns (var_ilit n) = NONE ⇒
  vars_scp b n ns = {var_ilit n}
Proof
  Induct>-rw[vars_scp_def]>>
  Cases>>
  rw[vars_scp_def]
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
    Pro ls =>
      mk_pro v ls
  | Sum ls => mk_sum v ls
  | Sko ls => [[(&v):int]]
End

Theorem EVERY_mk_enc_one_sat_scp:
  D ∩ E = {} ⇒
  ∀ns r.
  EVERY (λn. satisfies_cfml w (set (mk_enc_one n))) ns ∧
  EVERY wf_scp ns ∧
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
  gvs[match_lit_def,AllCasePreds(),mk_enc_one_def,wf_scp_def]>>
  gvs[mk_pro_sem,mk_sum_sem,satisfies_cfml_INSERT,satisfies_cclause_def,
    satisfies_ilit_match_lit,match_lit_def]>>
  gvs[EVERY_MEM,EXISTS_MEM]>>
  metis_tac[]
QED

Theorem dir_scp_vars_fml_mk_enc_one:
  ∀ns.
  dir_scp D Y E ns ∧
  EVERY wf_scp ns ∧
  MEM n ns ⇒
  vars_fml (set (mk_enc_one n)) ⊆ D ∪ Y ∪ set (MAP FST ns)
Proof
  Induct>-rw[]>>
  reverse (Cases>>gvs[dir_scp_def]>>rw[]>>gvs[])
  >-
    (gvs[SUBSET_DEF]>>metis_tac[])>>
  gvs[AllCasePreds(),mk_enc_one_def,wf_scp_def]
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
  EVERY wf_scp ns ∧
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
  rename1`wf_scp (q,r)`>>
  `&q > 0i` by (
      gvs[wf_scp_def]>>
      intLib.ARITH_TAC)>>
  qexists_tac`λx. if x = q then sat_scp F (&q) ((q,r)::ns) w else w' x`>>
  rw[]
  >- (gvs[agree_on_def] >> rw[])
  >- (
    simp[sat_scp_def,mk_enc_one_def]>>
    Cases_on`r`>>gvs[wf_scp_def]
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
  >- gvs[wf_scp_def,satisfies_ilit_num]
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
  is_data_ext_lit_run pc Ev x ⇒
  x > 0 ∨ lookup (var_ilit x) Ev = NONE
Proof
  rw[is_data_ext_lit_run_def,is_data_var_get_data_vars]>>
  CCONTR_TAC>>gvs[EXTENSION,domain_lookup]>>
  metis_tac[lookup_unit_cases,option_CLAUSES]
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
    gvs[declare_pro_def,check_pro_def,conf_inv_def,is_fresh_def,wf_scp_def,AllCaseEqs()]>>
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
    gvs[declare_sum_def,check_sum_def,conf_inv_def,is_fresh_def,INTER_INSERT,wf_scp_def]>>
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
    gvs[declare_sko_def,check_sko_def,conf_inv_def,is_fresh_def,wf_scp_def,AllCaseEqs()]>>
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
      gvs[dir_scp_def,EVERY_MEM,is_forget_lit_run_def,is_data_var_get_data_vars]>>
      rw[]>>last_x_assum drule>>
      rw[AllCasePreds()]>>
      simp[domain_lookup]>>
      gvs[GSYM is_data_var_get_data_vars,is_data_var_def]>>
      strip_tac>>gvs[])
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

Definition get_input_fml_def:
  get_input_fml nc fml =
    {toList c | ∃n. n ≤ nc:num ∧ FLOOKUP fml n = SOME c}
End

(* Specialized type for SCPOG nodes with fast evaluation
  The mlstring is used as a bit-vector (but it stores word8s) *)
Datatype:
  scpnv =
  | Prov (num list) (int # mlstring)
  | Sumv (num + int) (num + int)
  | Skov (int # mlstring)
End

Definition sat_vec_def:
  sat_vec (off,bs) w =
  ∀i. off ≤ i ∧
    Num (i-off) < strlen bs ∧
    strsub bs (Num (i-off)) ≠ #"\^@" ⇒
    satisfies_ilit w i
End

(* Phase 1: use vectors in representation *)
Definition sat_scpv_def:
  (sat_scpv (r:num) [] w = F) ∧
  (sat_scpv (r:num) ((v,n)::ns) w =
    if v = r then
      case n of
        Prov ls bs =>
          sat_vec bs w ∧
          EVERY (λi. sat_scpv i ns w) ls
      | Sumv ll rr =>
          (case ll of INL i => sat_scpv i ns w | INR l => satisfies_ilit w l)
          ∨
          (case rr of INL i => sat_scpv i ns w | INR l => satisfies_ilit w l)
      | Skov bs => sat_vec bs w
    else
      sat_scpv r ns w)
End

Definition prepend_def:
  prepend n x xs = if n = 0:num then xs else prepend (n-1) x (x::xs)
End

Definition to_flat_def:
  to_flat n l acc =
    case l of
    | [] => REVERSE acc
    | ((m,x)::xs) => to_flat (m+1) xs (SOME x :: prepend (m-n) NONE acc)
End

Theorem prepend_eq[local]:
  ∀n x xs. prepend n x xs = REPLICATE n x ++ xs
Proof
  Induct \\ rewrite_tac [GSYM SNOC_REPLICATE, SNOC_APPEND]
  \\ fs [ADD1] \\ once_rewrite_tac [prepend_def] \\ fs []
QED

Theorem to_flat_lemma[local]:
  ∀xs xs0 n.
    SORTED $< (MAP FST (xs0 ++ xs)) ∧ EVERY (λm. m < n) (MAP FST xs0) ∧
    (xs ≠ [] ⇒ n ≤ FST (HD xs)) ⇒
    ∃k. to_flat n xs (REVERSE $ GENLIST (ALOOKUP (xs0 ++ xs)) n) =
        GENLIST (ALOOKUP (xs0 ++ xs)) k ∧
        EVERY (λn. n < k) (MAP FST (xs0 ++ xs))
Proof
  Induct \\ fs []
  \\ once_rewrite_tac [to_flat_def] \\ fs [prepend_eq]
  >- (rw [] \\ qexists_tac ‘n’ \\ fs [])
  \\ rw [] \\ PairCases_on ‘h’ \\ gvs []
  \\ last_x_assum $ qspecl_then [‘xs0 ++ [(h0,h1)]’,‘h0+1’] mp_tac
  \\ impl_tac >-
   (asm_rewrite_tac [GSYM APPEND_ASSOC,APPEND,MAP_APPEND,MAP,FST,EVERY_APPEND]
    \\ fs [] \\ gvs [EVERY_MEM]
    \\ rw [] \\ res_tac \\ fs []
    \\ Cases_on ‘xs’ \\ fs []
    \\ fs [SORTED_APPEND_GEN]
    \\ gvs [less_sorted_eq])
  \\ qsuff_tac ‘(SOME h1:: (REPLICATE (h0 − n) NONE ++
                  REVERSE (GENLIST (ALOOKUP (xs0 ++ [(h0,h1)] ++ xs)) n))) =
      REVERSE (GENLIST (ALOOKUP (xs0 ++ [(h0,h1)] ++ xs)) (h0 + 1))’
  >- (strip_tac \\ fs [] \\ strip_tac \\ qexists_tac ‘k’ \\ fs [])
  \\ simp [GSYM ADD1,GENLIST,ALOOKUP_APPEND,AllCaseEqs(),
           ALOOKUP_NONE]
  \\ conj_tac
  >- (CCONTR_TAC \\ fs [EVERY_MEM] \\ res_tac \\ gvs [])
  \\ gvs [LESS_EQ_EXISTS]
  \\ once_rewrite_tac [ADD_COMM]
  \\ rewrite_tac [GENLIST_APPEND] \\ fs []
  \\ once_rewrite_tac [GSYM SWAP_REVERSE] \\ fs []
  \\ rewrite_tac [REPLICATE_GENLIST,GENLIST_FUN_EQ]
  \\ fs [ALOOKUP_NONE]
  \\ fs [SORTED_APPEND_GEN]
  \\ gvs [less_sorted_eq]
  \\ CCONTR_TAC \\ gvs [EVERY_MEM] \\ res_tac \\ fs []
QED

(* Tools to deal with sortedness *)

(* Makes a list strict and returns it in reverse *)
Definition mk_strict_aux_def:
  (mk_strict_aux x [] acc = x::acc) ∧
  (mk_strict_aux x (y::ys) acc =
    if x = y then
      mk_strict_aux x ys acc
    else mk_strict_aux y ys (x::acc))
End

Definition mk_strict_def:
  mk_strict ls =
  case ls of
    [] => []
  | (x::xs) => mk_strict_aux x xs []
End

Theorem mk_strict_aux_SORTED:
  ∀ls x acc.
  SORTED R (x::ls) ∧
  SORTED (\x y. R y x ∧ x ≠ y) (x::acc) ⇒
  SORTED (\x y. R y x ∧ x ≠ y) (mk_strict_aux x ls acc)
Proof
  Induct>>rw[mk_strict_aux_def]>>
  first_x_assum irule>>gvs[]
QED

Theorem mk_strict_SORTED:
  SORTED R ls ⇒
  SORTED (\x y. R y x ∧ x ≠ y) (mk_strict ls)
Proof
  Cases_on`ls`>>
  rw[mk_strict_def]>>
  irule mk_strict_aux_SORTED>>
  gvs[]
QED

Theorem mk_strict_aux_MEM:
  ∀ls y acc.
  MEM x (mk_strict_aux y ls acc) ⇔
  x = y ∨ MEM x ls ∨ MEM x acc
Proof
  Induct>>rw[mk_strict_aux_def]>>
  metis_tac[]
QED

Theorem mk_strict_MEM:
  MEM x (mk_strict ls) ⇔ MEM x ls
Proof
  Cases_on`ls`>>
  rw[mk_strict_def,mk_strict_aux_MEM]
QED

Definition mk_strict_sorted_def:
  mk_strict_sorted ls =
  mk_strict (sort (\x:int y. x ≥ y) ls)
End

Theorem mk_strict_sorted_SORTED:
  SORTED $< (mk_strict_sorted ls)
Proof
  rw[mk_strict_sorted_def]>>
  irule SORTED_weaken>>
  irule_at Any mk_strict_SORTED>>
  simp[]>>
  qexists_tac`(λx y. x ≥ y)`>>
  rw[]
  >- (
    irule sort_SORTED >>
    simp[total_def,transitive_def]>>
    intLib.ARITH_TAC)>>
  intLib.ARITH_TAC
QED

Theorem mk_strict_sorted_MEM:
  MEM x (mk_strict_sorted ls) ⇔ MEM x ls
Proof
  rw[mk_strict_sorted_def]>>
  simp[mk_strict_MEM]>>
  metis_tac[sort_MEM,MEM]
QED

Definition opt_chr_def:
  (opt_chr opt =
  case opt of NONE => CHR 0 | (SOME ()) => CHR 1)
End

(* Turn a list of literals into the lit string format *)
Definition opt_hd_def:
  opt_hd xs = case xs of [] => 0 | (x::xs) => x
End

Definition to_flat_chr_def:
  to_flat_chr n l acc =
    case l of
    | [] => REVERSE acc
    | (m::xs) =>
      to_flat_chr (m+1) xs (CHR 1 :: prepend (m-n) (CHR 0) acc)
End

Theorem MAP_opt_chr_prepend:
  ∀n def acc.
  MAP f (prepend n def acc) =
  prepend n (f def) (MAP f acc)
Proof
  ho_match_mp_tac prepend_ind>>
  rw[]>>
  simp[Once prepend_def]>>
  simp[Once prepend_def,SimpRHS]>>
  rw[]
QED

Theorem to_flat_chr_thm:
  ∀n l acc' acc.
  acc' = MAP opt_chr acc ⇒
  MAP opt_chr (to_flat n (MAP (λi. (i,())) l) acc) =
  to_flat_chr n l acc'
Proof
  ho_match_mp_tac to_flat_chr_ind>>rw[]>>
  simp[Once to_flat_def, Once to_flat_chr_def]>>
  Cases_on`l`>>rw[MAP_REVERSE]>>
  first_x_assum (fn th => DEP_REWRITE_TAC[th])>>
  simp[MAP_opt_chr_prepend,opt_chr_def]
QED

Theorem to_flat_chr_thm':
  MAP opt_chr (to_flat n (MAP (λi. (i,())) l) []) =
  to_flat_chr n l []
Proof
  irule to_flat_chr_thm>>
  simp[]
QED

Definition to_lit_string_def:
  to_lit_string ls =
  let xs = mk_strict_sorted ls in
  let h = opt_hd xs in
  let ys = MAP (λi. (Num (i - h))) xs in
  let (yss:char list) = to_flat_chr 0 ys [] in
  (h,strlit yss)
End

(* Split literals into two parts:
  The data literals (INR) and the extension variables (INL) *)
Definition split_lit_def:
  split_lit pc l =
    let v = var_ilit l in
    if is_data_var pc v
    then INR l
    else INL v
End

Definition split_lits_def:
  (split_lits pc [] accl accr = (accl,accr)) ∧
  (split_lits pc (l::ls) accl accr =
    case split_lit pc l of
      INL v => split_lits pc ls (v::accl) accr
    | INR l =>  split_lits pc ls accl (l::accr))
End

Definition scpn_to_scpnv_def:
  (scpn_to_scpnv pc (Pro ls) =
    let (lss,bss) = split_lits pc ls [] [] in
    Prov lss (to_lit_string bss)) ∧
  (scpn_to_scpnv pc (Sum ls) =
    case ls of [x;y] =>
      Sumv (split_lit pc x) (split_lit pc y)
    | _ => Sumv (INR 1) (INR 1)) ∧
  (scpn_to_scpnv pc (Sko ls) =
    Skov (to_lit_string ls))
End

Theorem EVERY_split_lits:
  ∀l accl accr.
  EVERY (is_data_ext_lit (get_data_vars pc) ns) l ∧
  split_lits pc l accl accr = (resl, resr) ⇒
  (EVERY P l ∧  EVERY P (MAP (\n. &n) accl) ∧ EVERY P accr ⇔
    EVERY P (MAP (\n. &n) resl) ∧ EVERY P resr)
Proof
  Induct>>rw[split_lits_def]>>
  gvs[split_lit_def,AllCaseEqs()]>>
  first_x_assum (drule_at Any)>>rw[]
  >- (
    gvs[is_data_ext_lit_def,is_data_var_get_data_vars]>>
    metis_tac[])>>
  metis_tac[]
QED

Theorem split_lits_props:
  ∀l accl accr.
  EVERY (is_data_ext_lit (get_data_vars pc) ns) l ∧
  EVERY (is_data_var pc o var_ilit) accr ∧
  EVERY (λv. MEM v (MAP FST ns) ∧ v > 0) accl ∧
  split_lits pc l accl accr = (resl, resr) ⇒
  EVERY (is_data_var pc o var_ilit) resr ∧
  EVERY (λv. MEM v (MAP FST ns) ∧ v > 0) resl
Proof
  Induct>>rw[split_lits_def]>>
  gvs[AllCaseEqs(),split_lit_def,is_data_ext_lit_def,is_data_var_get_data_vars]>>
  first_x_assum (drule_at Any)>>rw[]>>
  gvs[is_data_var_get_data_vars,var_ilit_def]>>
  `Num (ABS h) > 0` by intLib.ARITH_TAC>>
  gvs[]
QED

Theorem EVERY_opt_hd_mk_strict_sorted:
  EVERY (λi. opt_hd (mk_strict_sorted ls) ≤ i) (mk_strict_sorted ls)
Proof
  rw[opt_hd_def]>>
  TOP_CASE_TAC>>rw[]>>
  `SORTED $< (mk_strict_sorted ls)` by metis_tac[mk_strict_sorted_SORTED]>>
  pop_assum mp_tac>>
  simp[]>>
  DEP_REWRITE_TAC[SORTED_EQ]>>
  simp[transitive_def]>>rw[]
  >-
    intLib.ARITH_TAC>>
  gvs[EVERY_MEM]
QED

Theorem sat_vec_to_lit_string:
  sat_vec (to_lit_string bss) w ⇔
  EVERY (satisfies_ilit w) bss
Proof
  rw[to_lit_string_def,sat_vec_def,GSYM to_flat_chr_thm',MAP_MAP_o,o_DEF]>>
  qmatch_goalsub_abbrev_tac`opt_hd xss`>>
  ‘SORTED $< xss’ by metis_tac[mk_strict_sorted_SORTED]>>
  `EVERY (λi. opt_hd xss ≤ i) xss` by metis_tac[EVERY_opt_hd_mk_strict_sorted]>>
  ‘SORTED $< (MAP FST ([] ++ MAP (λi. (Num (i − opt_hd xss),())) xss))’ by (
    simp[sorted_map,inv_image_def,MEM_MAP,PULL_EXISTS]>>
    match_mp_tac SORTED_weaken>>
    first_x_assum (irule_at Any)>>
    gvs[EVERY_MEM]>>
    rw[]>>
    res_tac>>simp[]>>
    intLib.ARITH_TAC)>>
  drule to_flat_lemma>>
  disch_then $ qspec_then ‘0’ mp_tac \\ fs [] >>
  rw[] >> simp[]>>
  eq_tac>>rw[EVERY_MEM]
  >- (
    gvs[Once (GSYM mk_strict_sorted_MEM)]>>
    gvs[EVERY_MEM]>>
    first_x_assum (irule_at Any)>>
    first_assum drule>>
    strip_tac>>
    DEP_REWRITE_TAC[EL_MAP,EL_GENLIST]>>simp[]>>
    first_x_assum (irule_at Any)>>simp[MEM_MAP,PULL_EXISTS]>>
    first_assum (irule_at Any)>>simp[]>>
    simp[opt_chr_def]>>
    TOP_CASE_TAC>>simp[]>>
    gvs[ALOOKUP_NONE,MEM_MAP,PULL_FORALL])>>
  gvs[EL_MAP,opt_chr_def,AllCaseEqs()]>>
  first_assum (irule_at Any)>>simp[]>>
  gvs[GSYM IS_SOME_EQ_NOT_NONE,IS_SOME_EXISTS]>>
  drule ALOOKUP_MEM>>
  rw[MEM_MAP]>>
  gvs[EVERY_MEM]>>
  first_assum drule>>
  strip_tac>>
  rename1`MEM ii xss`>>
  qsuff_tac`ii = i`
  >-
    metis_tac[mk_strict_sorted_MEM]>>
  intLib.ARITH_TAC
QED

Theorem var_ilit_pos:
  x > 0 ⇒
  var_ilit x > 0
Proof
  rw[var_ilit_def]>>
  intLib.ARITH_TAC
QED

Definition map_scpnv_def:
  map_scpnv pc ns = MAP (λi,n. (i,scpn_to_scpnv pc n)) ns
End

Theorem scpn_to_scpnv_sound:
  ∀ns r.
  dir_scp (get_data_vars pc) Y E ns ∧
  Y ∩ set (MAP FST ns) = {} ∧
  (get_data_vars pc) ∩ set (MAP FST ns) = {} ∧
  EVERY wf_scp ns ∧
  r ∈ set (MAP FST ns) ∧ r > 0 ⇒
  (sat_scp T (&r) ns w ⇔
  sat_scpv r (map_scpnv pc ns) w)
Proof
  simp[map_scpnv_def]>>
  Induct
  >- rw[]>>
  rpt gen_tac>>
  Cases_on`h`>>
  rename1`(i,x)`>>
  reverse (Cases_on`r = i`>>rw[])>>
  gvs[dir_scp_def,sat_scp_def,sat_scpv_def,INTER_INSERT,AllCaseEqs()]>>
  `&i > 0` by intLib.ARITH_TAC>>
  simp[match_lit_def]>>
  Cases_on`x`>>gvs[scpn_to_scpnv_def]
  >- (
    pairarg_tac>>simp[]>>
    drule_all EVERY_split_lits>>
    simp[]>>
    disch_then kall_tac>>
    drule split_lits_props>>
    disch_then (drule_at Any)>>
    simp[]>>rw[]>>
    ho_match_mp_tac (METIS_PROVE [] ``(P ⇔ B) ∧ (Q ⇔ A) ⇒ (P ∧ Q ⇔ A ∧ B)``)>>
    rw[]
    >- (
      simp[sat_vec_to_lit_string]>>
      match_mp_tac EVERY_CONG>>rw[]>>
      simp[Once EQ_SYM_EQ]>>
      match_mp_tac sat_scp_ALOOKUP_NONE>>
      gvs[EVERY_MEM,ALOOKUP_NONE]>>
      first_x_assum drule>>
      gvs[is_data_var_get_data_vars,EXTENSION]>>
      metis_tac[MEM_MAP])
    >- (
      gvs[EVERY_MEM,MEM_MAP,PULL_EXISTS]>>
      ho_match_mp_tac equiv_imp_imp>>
      rw[]>>
      metis_tac[]))
  >- (
    gvs[wf_scp_def]>>
    TOP_CASE_TAC>>gvs[]>>
    TOP_CASE_TAC>>gvs[]>>
    TOP_CASE_TAC>>TOP_CASE_TAC>>
    last_x_assum (fn th => DEP_REWRITE_TAC[GSYM th])>>
    gvs[split_lit_def,is_data_ext_lit_def,is_data_var_get_data_vars,EXTENSION,MEM_MAP]>>
    DEP_REWRITE_TAC[GSYM (sat_scp_ALOOKUP_NONE |> Q.GEN`sko` |> Q.SPEC`T`)]>>
    simp[ALOOKUP_NONE]>>
    metis_tac[var_ilit_pos,MEM_MAP,var_ilit_int])
  >- (
    simp[sat_vec_to_lit_string]>>
    match_mp_tac EVERY_CONG>>rw[]>>
    simp[Once EQ_SYM_EQ]>>
    match_mp_tac sat_scp_ALOOKUP_NONE>>
    gvs[EVERY_MEM,ALOOKUP_NONE]>>
    first_x_assum drule>>
    gvs[is_data_var_get_data_vars,EXTENSION]>>
    metis_tac[MEM_MAP])
QED

(* dir_scpv is directed *)
Definition dir_scpv_def:
  (dir_scpv [] = T) ∧
  (dir_scpv ((v,n)::ns) =
    (dir_scpv ns ∧
    case n of
      Prov ls bs =>
        EVERY (λl. MEM l (MAP FST ns)) ls
    | Sumv ll rr =>
        (case ll of INL l => MEM l (MAP FST ns) | INR _ => T) ∧
        (case rr of INL l => MEM l (MAP FST ns) | INR _ => T)
    | Skov bs => T))
End

Theorem dir_scp_dir_scpv:
  ∀ns.
  dir_scp (get_data_vars pc) Y E ns ⇒
  dir_scpv (map_scpnv pc ns)
Proof
  simp[map_scpnv_def]>>
  Induct>>rw[dir_scpv_def,dir_scp_def]>>
  pairarg_tac>>gvs[dir_scpv_def,dir_scp_def,AllCasePreds()]>>
  gvs[scpn_to_scpnv_def]
  >- (
    pairarg_tac>>gvs[]>>
    drule split_lits_props>>
    disch_then (drule_at Any)>>
    simp[MEM_MAP,PULL_EXISTS,EXISTS_PROD]>>
    rw[EVERY_MEM]>>
    metis_tac[])
  >- (
    rpt TOP_CASE_TAC>>gvs[]>>
    gvs[split_lit_def,is_data_ext_lit_def,is_data_var_get_data_vars,MEM_MAP,PULL_EXISTS]>>
    simp[EXISTS_PROD]>>
    metis_tac[PAIR,FST,SND])
QED

Definition vec_lookup_def:
  vec_lookup opt_vec n =
    if n < length opt_vec then sub opt_vec n else NONE
End

Definition alist_to_vec_def:
  alist_to_vec ls =
    Vector (to_flat 0 (sort (λx y. FST x ≤ FST y) ls) [])
End

Theorem ALL_DISTINCT_ALOOKUP_PERM:
  ALL_DISTINCT (MAP FST ls) ∧
  PERM ls ls' ⇒
  ALOOKUP ls = ALOOKUP ls'
Proof
  rw[]>>
  match_mp_tac ALOOKUP_ALL_DISTINCT_PERM_same>>
  gvs[PERM_MAP]>>
  rw[EXTENSION,PERM_MEM_EQ]
QED

Theorem vec_lookup_alist_to_vec:
  ALL_DISTINCT (MAP FST ls) ⇒
  vec_lookup (alist_to_vec ls) n = ALOOKUP ls n
Proof
  rw[]>>
  fs [alist_to_vec_def,vec_lookup_def,length_def,sub_def]
  \\ ‘SORTED $<= (MAP FST ([] ++ sort (λx y. FST x ≤ FST y) ls))’ by
    (simp[sorted_map,inv_image_def]>>
    irule sort_SORTED >>
    simp[total_def,transitive_def])
  \\ `PERM ls (sort (λx y. FST x ≤ FST y) ls)` by metis_tac[sort_PERM]
  \\ ‘SORTED $< (MAP FST ([] ++ sort (λx y. FST x ≤ FST y) ls))’ by
    (drule_at Any ALL_DISTINCT_SORTED_WEAKEN>>
    disch_then irule>>
    simp[]>>
    metis_tac[ALL_DISTINCT_PERM,PERM_MAP])
  \\ drule to_flat_lemma
  \\ disch_then $ qspec_then ‘0’ mp_tac \\ fs []
  \\ rw[] \\ gvs[]
  >-
    metis_tac[ALL_DISTINCT_ALOOKUP_PERM]
  >>
    gvs[EVERY_MAP,EVERY_MEM,sort_MEM,ALOOKUP_NONE,MEM_MAP]>>
    rw[]>>CCONTR_TAC>>gvs[]
QED

(* Phase 2: use vector lookup in representation *)
Definition vec_sat_scpv_def:
  (vec_sat_scpv iter (r:num) ov w =
    if iter = 0n then F
    else
      let iter = iter-1 in
      case vec_lookup ov r of
        NONE => F
      | SOME n =>
        case n of
          Prov ls bs =>
            sat_vec bs w ∧
            EVERY (λi. vec_sat_scpv iter i ov w) ls
        | Sumv ll rr =>
            (case ll of INL i => vec_sat_scpv iter i ov w | INR l => satisfies_ilit w l)
            ∨
            (case rr of INL i => vec_sat_scpv iter i ov w | INR l => satisfies_ilit w l)
      | Skov bs => sat_vec bs w)
End

Theorem vec_sat_scpv_eq_gen:
  ∀ns r fuel.
  (∀i. MEM i (MAP FST ns) ⇒ vec_lookup ov i = ALOOKUP ns i) ∧
  ALL_DISTINCT (MAP FST ns) ∧
  dir_scpv ns ∧
  MEM r (MAP FST ns) ∧
  LENGTH ns ≤ fuel ⇒
  vec_sat_scpv fuel r ov w =
  sat_scpv r ns w
Proof
  Induct>>rw[]>>
  simp[Once vec_sat_scpv_def,sat_scpv_def,dir_scpv_def]>>
  Cases_on`h`>>rw[sat_scpv_def]>>gvs[dir_scpv_def]
  >- (
    TOP_CASE_TAC>>gvs[]
    >- (
      ho_match_mp_tac (METIS_PROVE [] ``(P ⇔ A) ∧ (Q ⇔ B) ⇒ (P ∧ Q ⇔ A ∧ B)``)>>
      rw[EVERY_MEM]>>
      ho_match_mp_tac equiv_imp_imp>>rw[]>>
      first_x_assum irule>>
      rw[]
      >- metis_tac[]>>
      gvs[EVERY_MEM])
    >- (
      rename1`Sumv ll rr`>>
      Cases_on`ll`>>Cases_on`rr`>>gvs[]>>
      qpat_x_assum `∀r. _` (fn th => DEP_REWRITE_TAC[th])>>
      rw[]>>
      metis_tac[]))>>
  last_x_assum (qspecl_then [`r`,`fuel`] mp_tac)>>
  impl_tac >- (
    rw[]>>
    metis_tac[])>>
  disch_then sym_sub_tac>>
  simp[Once vec_sat_scpv_def,SimpRHS]
QED

Theorem vec_sat_scpv_eq:
  ALL_DISTINCT (MAP FST ns) ∧
  dir_scpv ns ∧
  MEM r (MAP FST ns) ∧
  LENGTH ns ≤ fuel ⇒
  vec_sat_scpv fuel r (alist_to_vec ns) w
    = sat_scpv r ns w
Proof
  rw[]>>
  irule vec_sat_scpv_eq_gen>>
  gvs[vec_lookup_alist_to_vec]
QED

Definition wf_clause_def:
  wf_clause (C:cclause) ⇔ ¬ MEM 0 C
End

(* Phase 3: underapproximation *)

(* A literal i NOT being assigned causes sat_vec to return F *)
Definition falsify_lit_def:
  falsify_lit (off,bs) i ⇔
  off ≤ i ∧ Num (i-off) < strlen bs ∧
    strsub bs (Num (i-off)) ≠ #"\^@"
End

Theorem falsify_lit_thm:
  falsify_lit (off,bs) i ∧
  ¬satisfies_ilit w i
  ⇒
  ¬sat_vec (off,bs) w
Proof
  rw[sat_vec_def,falsify_lit_def]>>
  first_x_assum (irule_at Any)>>
  rw[]
QED

Definition falsify_vec_def:
  falsify_vec obs c ⇔
  EXISTS (λl. falsify_lit obs l) c
End

Theorem falsify_vec_thm:
  falsify_vec obs c ∧
  wf_clause c ∧
  ¬satisfies_cclause w c
  ⇒
  ¬sat_vec obs w
Proof
  rw[falsify_vec_def,EXISTS_MEM,satisfies_cclause_def]>>
  gvs[wf_clause_def]>>
  Cases_on`obs`>>irule falsify_lit_thm>>
  metis_tac[]
QED

(* Overapproximates F *)
Definition falsify_vec_sat_scpv_def:
  (falsify_vec_sat_scpv iter (r:num) ov cd cp =
    if iter = 0n then T
    else
      let iter = iter-1 in
      case vec_lookup ov r of
        NONE => T
      | SOME n =>
        case n of
          Prov ls bs =>
            falsify_vec bs cd ∨
            EXISTS (λi. falsify_vec_sat_scpv iter i ov cd cp) ls
        | Sumv ll rr =>
            (case ll of INL i => falsify_vec_sat_scpv iter i ov cd cp | INR l => MEM l cd)
            ∧
            (case rr of INL i => falsify_vec_sat_scpv iter i ov cd cp | INR l => MEM l cd)
      | Skov bs => falsify_vec bs cp)
End

Theorem falsify_vec_sat_scpv_thm:
  ∀iter r.
  falsify_vec_sat_scpv iter r ov cd cp ∧
  wf_clause cd ∧ wf_clause cp ∧
  ¬satisfies_cclause w cd ∧  ¬satisfies_cclause w cp
  ⇒
  ¬vec_sat_scpv iter r ov w
Proof
  Induct>>rw[Once falsify_vec_sat_scpv_def,Once vec_sat_scpv_def]>>
  gvs[AllCasePreds()]>>
  gvs[EXISTS_MEM,satisfies_cclause_def,wf_clause_def]>>
  metis_tac[falsify_vec_thm,satisfies_cclause_def,wf_clause_def]
QED

(* Phase 4: exploit ddnnf *)

Definition clean_vec_def:
  (clean_vec [] c ev acc = acc) ∧
  (clean_vec (l::ls) c ev acc =
    if c = [] then acc
    else
    case vec_lookup ev l of
      NONE => acc
    | SOME (s: unit option vector) =>
      let (rc,lc) = PARTITION (λx. vec_lookup s (var_ilit x) = NONE) c in
      if lc = []
      then
        clean_vec ls rc ev acc
      else
        clean_vec ls rc ev ((l,lc)::acc))
End

(* Overapproximates F *)
Definition efalsify_vec_sat_scpv_def:
  (efalsify_vec_sat_scpv iter (r:num) ov ev c =
    if iter = 0n then T
    else
      case vec_lookup ov r of
        NONE => T
      | SOME n =>
        let iter = iter-1 in
        case n of
          Prov ls bs =>
            falsify_vec bs c ∨
            let lcs = clean_vec ls c ev [] in
            EXISTS (λ(i,ic). efalsify_vec_sat_scpv iter i ov ev ic) lcs
        | Sumv ll rr =>
            (case ll of INL i => efalsify_vec_sat_scpv iter i ov ev c | INR l => MEM l c)
            ∧
            (case rr of INL i => efalsify_vec_sat_scpv iter i ov ev c | INR l => MEM l c)
      | Skov bs => falsify_vec bs c)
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
  EVERY wf_scp ns ∧ r ≠ 0 ∧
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

Definition falsify_top_def:
  falsify_top pc iter (r:num) ov c =
    let c = FILTER (\i. i ≠ 0) c in
    let (cd,cp) = PARTITION (λl. is_data_var pc (var_ilit l)) c in
      falsify_vec_sat_scpv iter (r:num) ov cd cp
End

Definition get_node_vars_def:
  (get_node_vars vm [] accl accr = (accl,accr)) ∧
  (get_node_vars vm (i::is) accl accr =
    let v = var_ilit i in
    case lookup v vm of
      NONE => get_node_vars vm is (v::accl) accr
    | SOME vs => get_node_vars vm is accl (vs::accr))
End

Definition big_union_def:
  big_union ts = FOLDL (merge (λx y:num. x ≤ y)) [] ts
End

Definition mk_pro_vm_def:
  mk_pro_vm v ls vm =
    let (l,ls) = get_node_vars vm ls [] [] in
    let l = sort (\x y:num. x ≤ y) l in
    let vs = big_union (l::ls) in
    if SORTED $< vs
    then SOME (insert v vs vm)
    else NONE
End

Definition mk_strict_sorted_num_def:
  mk_strict_sorted_num ls =
  mk_strict (sort (\x y:num. y ≤ x) ls)
End

Theorem mk_strict_sorted_num_SORTED:
  SORTED $< (mk_strict_sorted_num ls)
Proof
  rw[mk_strict_sorted_num_def]>>
  irule SORTED_weaken>>
  irule_at Any mk_strict_SORTED>>
  simp[]>>
  qexists_tac`(λx y. y <= x)`>>
  rw[]>>
  irule sort_SORTED >>
  simp[total_def,transitive_def]
QED

Theorem mk_strict_sorted_num_MEM:
  MEM x (mk_strict_sorted_num ls) ⇔ MEM x ls
Proof
  rw[mk_strict_sorted_num_def]>>
  simp[mk_strict_MEM]>>
  metis_tac[sort_MEM,MEM]
QED

Definition mk_sum_vm_def:
  mk_sum_vm v ls vm =
    let (l,ls) = get_node_vars vm ls [] [] in
    let l = sort (\x y:num. x ≤ y) l in
    let vs = big_union (l::ls) in
      SOME (insert v (mk_strict_sorted_num vs) vm)
End

Definition mk_sko_vm_def:
  mk_sko_vm  v ls vm =
    let vs = sort (\x y. x ≤ y) (MAP var_ilit ls) in
    if SORTED $< vs
    then SOME (insert v vs vm)
    else NONE
End

(* Check decomposable_scp T r scp *)
Definition check_dec_def:
  (check_dec [] = INR LN) ∧
  (check_dec ((v,n)::ns) =
    case check_dec ns of INL v => INL v
    | INR vm =>
    let res = (case n of
      Pro ls => mk_pro_vm v ls vm
    | Sum ls => mk_sum_vm v ls vm
    | Sko ls => mk_sko_vm v ls vm ) in
    case res of NONE => INL v
    | SOME m => INR m)
End

Theorem set_merge:
  set (merge R xs ys) =
  set xs ∪ set ys
Proof
  rw[EXTENSION]>>
  `PERM (xs++ys) (merge R xs ys)` by metis_tac[mergesortTheory.merge_perm]>>
  drule PERM_MEM_EQ>>
  simp[]
QED

Theorem set_FOLDL_union:
  ∀ls tt.
  set (FOLDL (merge R) tt ls) =
  set tt ∪ BIGUNION (IMAGE set (set ls))
Proof
  Induct>>rw[]>>
  simp[set_merge,UNION_ASSOC]
QED

Theorem set_big_union:
  set (big_union ls) =
  BIGUNION (IMAGE set (set ls))
Proof
  rw[big_union_def]>>
  DEP_REWRITE_TAC[set_FOLDL_union]>>
  simp[]
QED

Theorem set_mk_strict_sorted_num:
  set (mk_strict_sorted_num ls) = set ls
Proof
  rw[EXTENSION]>>
  simp[mk_strict_sorted_num_MEM]
QED

Theorem get_node_vars_PERM:
  ∀ls accl accr.
  (∀n.
  case lookup n vm of
    NONE => ALOOKUP ns n = NONE
  | SOME vs => SORTED $< vs ∧ vars_scp T (&n) ns = set vs) ∧
  EVERY (λh. lookup (var_ilit h) vm ≠ NONE ⇒ h > 0) ls ∧
  get_node_vars vm ls accl accr = (l,r) ⇒
  PERM (MAP (λi. {i}) accl ++ MAP (λi. vars_scp T i ns) ls ++ MAP set accr)
    (MAP (λi. {i}) l ++ MAP set r)
Proof
  Induct>>rw[get_node_vars_def]>>
  gvs[AllCaseEqs()]>>
  first_x_assum (qspec_then`var_ilit h` assume_tac)>>
  gvs[]
  >- (
    first_x_assum drule>>rw[]>>
    drule vars_scp_ALOOKUP_NONE>>
    rw[]>>
    drule_at (Pos last) PERM_TRANS>>
    disch_then irule>>
    metis_tac[PERM_APPEND_IFF,APPEND,PERM_TRANS,PERM_SYM,PERM_APPEND])>>
  first_x_assum drule>>rw[]>>
  drule_at (Pos last) PERM_TRANS>>
  disch_then irule>>
  metis_tac[PERM_APPEND_IFF,APPEND,PERM_TRANS,PERM_SYM,PERM_APPEND]
QED

Theorem get_node_vars_eq:
  (∀n.
  case lookup n vm of
    NONE => ALOOKUP ns n = NONE
  | SOME vs => SORTED $< vs ∧ vars_scp T (&n) ns = set vs) ∧
  EVERY (λh. lookup (var_ilit h) vm ≠ NONE ⇒ h > 0) ls ∧
  get_node_vars vm ls [] [] = (l,r) ⇒
  BIGUNION (IMAGE (λi. vars_scp T i ns) (set ls))  =
    set l ∪ BIGUNION (IMAGE set (set r)) ∧
  PERM (MAP (λi. vars_scp T i ns) ls)
    (MAP (λi. {i}) l ++ MAP set r)
Proof
  strip_tac>>
  drule_all get_node_vars_PERM>>
  rw[]>>
  drule PERM_LIST_TO_SET>>
  rw[EXTENSION,MEM_MAP,PULL_EXISTS]>>
  metis_tac[IN_SING]
QED

Theorem PERM_FOLDL_merge:
  ∀ls (acc:num list) acc'.
  PERM acc acc' ⇒
  PERM (FOLDL (merge (λx y. x ≤ y)) acc ls) (acc' ++ FLAT ls)
Proof
  Induct>>rw[]>>
  first_x_assum irule>>
  `PERM (merge (λx y. x ≤ y) acc h) (acc ++ h)` by
    metis_tac[mergesortTheory.merge_perm,PERM_SYM]>>
  irule PERM_TRANS>>
  first_x_assum (irule_at Any)>>
  metis_tac[PERM_APPEND_IFF]
QED

Theorem SORTED_big_union_ALL_DISTINCT:
  ∀ls.
  SORTED $< (big_union ls) ⇒
  ALL_DISTINCT (FLAT ls)
Proof
  rw[]>>
  drule_at Any SORTED_ALL_DISTINCT>>
  simp[irreflexive_def]>>
  rw[big_union_def]>>
  `PERM (FOLDL (merge (λx y. x ≤ y)) [] ls) ([] ++ FLAT ls)` by (irule PERM_FOLDL_merge>>simp[])>>
  gvs[]>>drule ALL_DISTINCT_PERM>>
  simp[]
QED

Theorem all_disjoint_APPEND_2:
  all_disjoint (xs ++ ys) ⇒
  all_disjoint (ys ++ xs)
Proof
  rw[all_disjoint_APPEND]>>
  metis_tac[DISJOINT_SYM]
QED

Theorem all_disjoint_APPEND_3:
  ∀xs.
  all_disjoint (xs ++ ys ++ zs) ⇒
  all_disjoint (xs ++ zs ++ ys)
Proof
  Induct>>rw[]
  >-
    metis_tac[all_disjoint_APPEND_2]>>
  gvs[all_disjoint_CONS]>>
  metis_tac[]
QED

Theorem all_disjoint_PERM:
  PERM ls ls' ∧ all_disjoint ls ⇒
  all_disjoint ls'
Proof
  rw[]>>
  irule_at Any PERM_lifts_invariants>>
  first_x_assum (irule_at Any)>>
  rw[]>>
  metis_tac[all_disjoint_APPEND_3]
QED

Theorem ALL_DISTINCT_FLAT_all_disjoint:
  ∀ls.
  ALL_DISTINCT (FLAT ls) ⇒
  all_disjoint (MAP set ls)
Proof
  Induct>>rw[]
  >-
    simp[all_disjoint_def]>>
  gvs[ALL_DISTINCT_APPEND]>>
  rw[all_disjoint_CONS]>>
  gvs[DISJOINT_DEF,EXTENSION,MEM_MAP,MEM_FLAT]>>
  metis_tac[]
QED

Theorem check_dec_decomposable_scp:
  D ∩ E = {} ∧ Y ∩ E = {} ⇒
  ∀ns vm.
  dir_scp D Y E ns ∧
  check_dec ns = INR vm ⇒
  (∀n vs.
    case lookup n vm of
      NONE => ALOOKUP ns n = NONE
    | SOME vs =>
      ALOOKUP ns n ≠ NONE ∧
      SORTED $< vs ∧
      vars_scp T (&n) ns = set vs) ∧
  (∀r. decomposable_scp T r ns)
Proof
  strip_tac>>
  Induct>>simp[check_dec_def]
  >-
    rw[decomposable_scp_def]>>
  Cases>>rpt gen_tac>>
  simp[check_dec_def,decomposable_scp_def]>>
  TOP_CASE_TAC>>gvs[]>>
  strip_tac>>
  gvs[AllCaseEqs(),dir_scp_def]
  >- (
    gvs[mk_pro_vm_def,vars_scp_def]>>
    pairarg_tac>>gvs[]>>
    drule_at Any get_node_vars_eq>>
    disch_then (qspec_then`ns` mp_tac)>>
    impl_tac >- (
      CONJ_TAC >- (
        gvs[AllCasePreds()]>>
        metis_tac[])>>
      gvs[EVERY_MEM]>>rw[]>>
      first_x_assum drule>>
      simp[is_data_ext_lit_def]>>
      rw[]>>
      first_x_assum (qspec_then `var_ilit h` mp_tac)>>
      gvs[GSYM IS_SOME_EQ_NOT_NONE,IS_SOME_EXISTS]>>
      drule dir_scp_MAP_FST>>
      rw[SUBSET_DEF]>>gvs[EXTENSION]>>
      drule ALOOKUP_MEM>>
      rw[]>>
      gvs[MEM_MAP]>>
      metis_tac[FST])>>
    rw[lookup_insert]>>gvs[]
    >- (
      rw[]>>
      simp[set_big_union]>>
      rw[EXTENSION]>>
      metis_tac[sort_MEM])>>
    irule all_disjoint_PERM>>
    simp[Once PERM_SYM]>>
    first_x_assum (irule_at Any)>>
    drule SORTED_big_union_ALL_DISTINCT>>
    `FLAT (sort (λx y. x ≤ y) l::ls') =
     FLAT (MAP (λi. [i]) (sort (λx y. x ≤ y) l) ++ ls')` by
      simp[FLAT_MAP_SING]>>
    pop_assum SUBST_ALL_TAC>>
    strip_tac>>
    drule ALL_DISTINCT_FLAT_all_disjoint>>
    simp[MAP_MAP_o,o_DEF]>>
    strip_tac>>
    irule all_disjoint_PERM>>
    first_x_assum (irule_at Any)>>
    simp[PERM_APPEND_IFF]>>
    irule PERM_MAP>>
    metis_tac[sort_PERM,PERM_SYM])
  >- (
    gvs[mk_sum_vm_def,vars_scp_def]>>
    pairarg_tac>>gvs[]>>
    drule_at Any get_node_vars_eq>>
    disch_then (qspec_then`ns` mp_tac)>>
    impl_tac >- (
      CONJ_TAC >- (
        gvs[AllCasePreds()]>>
        metis_tac[])>>
      gvs[EVERY_MEM]>>rw[]>>
      first_x_assum drule>>
      simp[is_data_ext_lit_def]>>
      rw[]>>
      first_x_assum (qspec_then `var_ilit h` mp_tac)>>
      gvs[GSYM IS_SOME_EQ_NOT_NONE,IS_SOME_EXISTS]>>
      drule dir_scp_MAP_FST>>
      rw[SUBSET_DEF]>>gvs[EXTENSION]>>
      drule ALOOKUP_MEM>>
      rw[]>>
      gvs[MEM_MAP]>>
      metis_tac[FST])>>
    rw[lookup_insert]>>gvs[]>>
    rw[]
    >-
      metis_tac[mk_strict_sorted_num_SORTED]>>
    simp[set_mk_strict_sorted_num,set_big_union]>>
    rw[EXTENSION]>>
    metis_tac[sort_MEM])
  >- (
    gvs[mk_sko_vm_def,vars_scp_def]>>
    rename1`EVERY _ lss`>>
    `EVERY (λl. vars_scp T l ns = {var_ilit l}) lss` by
      (irule EVERY_MONOTONIC>>
      first_x_assum (irule_at Any)>>
      rw[]>>
      irule vars_scp_ALOOKUP_NONE>>
      drule dir_scp_MAP_FST>>
      rw[SUBSET_DEF]>>gvs[EXTENSION]>>
      gvs[ALOOKUP_NONE]>>
      metis_tac[])>>
    rw[]
    >- (
      gvs[EVERY_MEM,EXTENSION,sort_MEM,MEM_MAP]>>
      metis_tac[])
    >-
      rw[lookup_insert]
    >- (
      `MAP (λi. vars_scp T i ns) lss =
        MAP (λi. {var_ilit i}) lss` by
        gvs[EVERY_MEM,MAP_EQ_f]>>
      gvs[]>>
      drule_at Any SORTED_ALL_DISTINCT>>
      simp[irreflexive_def]>>
      strip_tac>>
      `ALL_DISTINCT (MAP var_ilit lss)` by
        metis_tac[ALL_DISTINCT_PERM,sort_PERM]>>
      `ALL_DISTINCT (FLAT (MAP (λi. [i]) (MAP var_ilit lss)))` by
        simp[FLAT_MAP_SING]>>
      drule ALL_DISTINCT_FLAT_all_disjoint>>
      simp[MAP_MAP_o,o_DEF]))
QED

Definition check_inputs_scp_def:
  check_inputs_scp r pc scp fml =
  if ISL (check_dec scp) then NONE
  else
  if is_data_var pc (var_ilit r)
  then
    if (∀c. c ∈ get_input_fml pc.nc fml ⇒ MEM r c)
    then
      SOME (INR (r,scp))
    else NONE
  else
    let ns = map_scpnv pc scp in
    let ov = alist_to_vec ns in
    let iter = LENGTH scp in
    if (∀c. c ∈ get_input_fml pc.nc fml ⇒ falsify_top pc iter (var_ilit r) ov c)
    then
      SOME (INR (r,scp))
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

Theorem MAP_FST_map_scpnv[simp]:
  MAP FST (map_scpnv pc ns) =
  MAP FST ns
Proof
  rw[map_scpnv_def,MAP_MAP_o,o_DEF,MAP_EQ_f]>>
  pairarg_tac>>rw[]
QED

Theorem LENGTH_map_scpnv[simp]:
  LENGTH (map_scpnv pc ns) =
  LENGTH ns
Proof
  rw[map_scpnv_def]
QED

Theorem falsify_top_thm:
  falsify_top pc iter r ov c ∧
  ¬satisfies_cclause w c
  ⇒
  ¬vec_sat_scpv iter r ov w
Proof
  rw[falsify_top_def]>>
  pairarg_tac>>gvs[]>>
  irule falsify_vec_sat_scpv_thm>>
  first_x_assum (irule_at (Pos last))>>
  gvs[PARTITION_DEF]>>
  qpat_x_assum`PART _ _ _ _ = _` (assume_tac o SYM)>>
  drule PART_MEM >>
  rw[MEM_FILTER]>>gvs[wf_clause_def,satisfies_cclause_def]>>
  metis_tac[]
QED

(* Guarantees preservation of all models
  + decomposability
  + deterministic

  Note that there are other minor syntactic well-formedness
  properties of the POG that are implied as well by conf_inv.
  For example, the output POG satisfies dir_scp. *)
Theorem scpog_soundness:
  good_pc pc ∧ pc.nc = LENGTH fmlls ∧
  EVERY (λC. vars_clause C ⊆ count (pc.nv + 1)) fmlls ∧
  check_scpsteps pc (build_cfml 1 (MAP Vector fmlls)) {} init_sc xs =
    SOME (fml',tg',sc') ∧
  check_final pc sc' fml' = SOME (INR (r,ns)) ⇒
  models (get_data_vars pc) (sat_scp F r ns) =
    models (get_data_vars pc) {w | satisfies_cfml w (set fmlls)} ∧
  decomposable_scp F r ns ∧
  deterministic_scp F r ns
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
  drule check_scpsteps_conf_inv>>
  disch_then drule>>
  impl_tac>- (
    gvs[conf_inv_def,init_sc_def,dir_scp_def,decomposable_scp_def,deterministic_scp_def,
      satisfies_cfml_def,satisfies_fml_gen_def])>>
  `r' = r ∧ ns = sc'.scp` by
    gvs[check_inputs_scp_def,AllCaseEqs()]>>
  gvs[]>>
  strip_tac>>
  `decomposable_scp T r sc'.scp` by (
    gvs[check_inputs_scp_def,quantHeuristicsTheory.ISR_exists,conf_inv_def]>>
    drule_at Any check_dec_decomposable_scp>>
    simp[]>>
    impl_tac >- (
      gvs[good_pc_def,SUBSET_DEF,EXTENSION]>>
      metis_tac[] )>>
    simp[])>>
  gvs[conf_inv_def]>>
  reverse(rw[])
  >- (
    gvs[check_inputs_scp_def,AllCaseEqs()]>>
    metis_tac[decomposable_scp_T_to_F])>>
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
    gvs[check_inputs_scp_def,AllCaseEqs()]
    >- (
      first_x_assum drule>>
      DEP_REWRITE_TAC[sat_scp_ALOOKUP_NONE]>>
      gvs[satisfies_cclause_def]>>
      CONJ_TAC >- (
        gvs[ALOOKUP_NONE,is_data_var_get_data_vars,good_pc_def,SUBSET_DEF,EXTENSION]>>
        metis_tac[])>>
      metis_tac[])
    >- (
      gvs[is_data_ext_lit_run_def]>>
      first_x_assum drule>> strip_tac>>
      (* Phase 3 *)
      drule_all falsify_top_thm>>
      (* Phase 2 *)
      DEP_REWRITE_TAC[vec_sat_scpv_eq]>>
      simp[]>>
      irule_at Any dir_scp_dir_scpv>>
      first_assum (irule_at Any)>>
      (* Phase 1 *)
      DEP_REWRITE_TAC[GEN_ALL (GSYM scpn_to_scpnv_sound)]>>
      simp[]>>
      first_x_assum (irule_at Any)>>
      first_x_assum (irule_at Any)>>
      simp[]>>
      CONJ_TAC>- metis_tac[var_ilit_pos]>>
      gvs[EXTENSION]>>
      metis_tac[option_CLAUSES,domain_lookup]))>>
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
