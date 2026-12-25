(*
  Proves correctness of the graph-colouring register allocator.
*)
Theory reg_allocProof
Libs
  preamble ml_monadBaseLib
Ancestors
  mllist state_transformer reg_alloc sorting ml_monadBase

val _ = temp_delsimps ["lift_disj_eq", "lift_imp_disj"]

val _ = ParseExtras.temp_tight_equality();
val _ = monadsyntax.temp_add_monadsyntax()
val _ = diminish_srw_ss ["ABBREV"]

val _ = monadsyntax.temp_enable_monad "st_ex";

(* Edge from node x to node y, in terms of an adjacency list *)
Definition has_edge_def:
  has_edge adjls x y ⇔
  x < LENGTH adjls ∧
  y < LENGTH adjls ∧
  MEM y (EL x adjls)
End

Definition undirected_def:
  undirected adjls ⇔
  ∀x y.
    has_edge adjls x y ⇒
    has_edge adjls y x
End

(* ---
  some well-formedness properties on the state.
  this basically says that all of the arrays have the right dimensions,
  and that the worklists always contain legal nodes
  --- *)

Definition good_ra_state_def:
  good_ra_state s ⇔
  LENGTH s.adj_ls = s.dim ∧
  LENGTH s.node_tag = s.dim ∧
  LENGTH s.degrees = s.dim ∧
  LENGTH s.coalesced = s.dim ∧
  LENGTH s.move_related = s.dim ∧
  EVERY (\v. v < s.dim) s.coalesced ∧
  EVERY (λls. EVERY (λv. v < s.dim) ls) s.adj_ls ∧
  EVERY (λls. SORTED $> ls) s.adj_ls ∧
  EVERY (λv. v < s.dim) s.simp_wl ∧
  EVERY (λv. v < s.dim) s.spill_wl ∧
  EVERY (λv. v < s.dim) s.freeze_wl ∧
  EVERY (λ(p:num,x,y). x < s.dim ∧ y < s.dim) s.avail_moves_wl ∧
  EVERY (λ(p:num,x,y). x < s.dim ∧ y < s.dim) s.unavail_moves_wl ∧
  undirected s.adj_ls
End

(* --- invariant: no two adjacent nodes have the same colour --- *)
Definition no_clash_def:
  no_clash adj_ls node_tag ⇔
  ∀x y.
    has_edge adj_ls x y ⇒
    case (EL x node_tag,EL y node_tag) of
      (Fixed n,Fixed m) =>
        n = m ⇒ x = y
    | _ => T
End

(*
  Good preference oracle may only inspect, but not touch the state
  Moreover, it must always select a member of the input list
*)
Definition good_pref_def:
  good_pref pref ⇔
  ∀n ks s.
    good_ra_state s ⇒
    ∃res.
    pref n ks s = (M_success res,s) ∧
    case res of
      NONE => T
    | SOME k => MEM k ks
End

val msimps = [st_ex_bind_def,st_ex_ignore_bind_def,st_ex_return_def];

val get_eqns = [get_dim_def, get_unavail_moves_wl_def,get_avail_moves_wl_def,get_simp_wl_def,get_spill_wl_def,set_spill_wl_def,get_freeze_wl_def,get_stack_def];

val set_eqns = [set_dim_def, set_unavail_moves_wl_def,set_avail_moves_wl_def,set_simp_wl_def,set_spill_wl_def,set_freeze_wl_def,set_stack_def];

val add_eqns = [add_freeze_wl_def,add_unavail_moves_wl_def,add_spill_wl_def];

val all_eqns = get_eqns @ set_eqns @ add_eqns @ msimps;

(* M_success conditions *)
Theorem case_eq_thms = pair_case_eq::
  List.map TypeBase.case_eq_of
           [``:('a,'b) exc``,``:tag``,``:'a list``,``:'a option``]
         |> LIST_CONJ

Theorem tag_case_st:
    !t.
  (tag_CASE t a b c) f = (tag_CASE t (λn. a n f) (b f) (c f))
Proof
  Cases>>fs[]
QED

Theorem list_case_st:
    !t.
  (list_CASE t a b) f = (list_CASE t (a f) (λx y.b x y f))
Proof
  Cases>>fs[]
QED

(* ---
  TODO: These lemmas should be automatically generated for each array used!

  Note that they can be stated independently of the precise state invariants
  (as shown below)

  The array components we have are:
    adj_ls, node_tag, degrees, coalesced, move_related
  ---*)

(* Rewriting lemmas for array "sub" *)
Theorem Msub_eqn[simp]:
    ∀e n ls v.
  Msub e n ls =
  if n < LENGTH ls then M_success (EL n ls)
                   else M_failure e
Proof
  ho_match_mp_tac Msub_ind>>rw[]>>
  simp[Once Msub_def]>>
  Cases_on`ls`>>fs[]>>
  IF_CASES_TAC>>fs[]>>
  Cases_on`n`>>fs[]
QED

Theorem adj_ls_sub_eqn[simp]:
    adj_ls_sub n s =
  if n < LENGTH s.adj_ls then
    (M_success (EL n s.adj_ls),s)
  else
    (M_failure (Subscript),s)
Proof
  rw[adj_ls_sub_def]>>
  fs[Marray_sub_def]
QED

Theorem node_tag_sub_eqn[simp]:
    node_tag_sub n s =
  if n < LENGTH s.node_tag then
    (M_success (EL n s.node_tag),s)
  else
    (M_failure (Subscript),s)
Proof
  rw[node_tag_sub_def]>>
  fs[Marray_sub_def]
QED

Theorem degrees_sub_eqn[simp]:
    degrees_sub n s =
  if n < LENGTH s.degrees then
    (M_success (EL n s.degrees),s)
  else
    (M_failure (Subscript),s)
Proof
  rw[degrees_sub_def]>>
  fs[Marray_sub_def]
QED

Theorem coalesced_sub[simp]:
    coalesced_sub n s =
  if n < LENGTH s.coalesced then
    (M_success (EL n s.coalesced),s)
  else
    (M_failure Subscript,s)
Proof
  rw[coalesced_sub_def]>>fs[Marray_sub_def]
QED

Theorem move_related_sub[simp]:
    move_related_sub n s =
  if n < LENGTH s.move_related then
    (M_success (EL n s.move_related),s)
  else
    (M_failure Subscript,s)
Proof
  rw[move_related_sub_def]>>fs[Marray_sub_def]
QED

(* Rewriting lemmas for array "update" *)
Theorem Mupdate_eqn[simp]:
    ∀e x n ls.
  Mupdate e x n ls =
  if n < LENGTH ls then
    M_success (LUPDATE x n ls)
  else
    M_failure e
Proof
  ho_match_mp_tac Mupdate_ind>>rw[]>>
  simp[Once Mupdate_def]>>
  Cases_on`ls`>>fs[]>>
  IF_CASES_TAC>>fs[LUPDATE_def]>>
  Cases_on`n`>>fs[LUPDATE_def]
QED

Theorem update_adj_ls_eqn[simp]:
    update_adj_ls n t s =
  if n < LENGTH s.adj_ls then
     (M_success (),s with adj_ls := LUPDATE t n s.adj_ls)
  else
     (M_failure (Subscript),s)
Proof
  rw[update_adj_ls_def]>>
  fs[Marray_update_def]
QED

Theorem update_node_tag_eqn[simp]:
    update_node_tag n t s =
  if n < LENGTH s.node_tag then
     (M_success (),s with node_tag := LUPDATE t n s.node_tag)
  else
     (M_failure (Subscript),s)
Proof
  rw[update_node_tag_def]>>
  fs[Marray_update_def]
QED

Theorem update_degrees_eqn[simp]:
    update_degrees n t s =
  if n < LENGTH s.degrees then
     (M_success (),s with degrees := LUPDATE t n s.degrees)
  else
     (M_failure (Subscript),s)
Proof
  rw[update_degrees_def]>>
  fs[Marray_update_def]
QED

Theorem update_coalesced_eqn[simp]:
    update_coalesced n t s =
  if n < LENGTH s.coalesced then
     (M_success (),s with coalesced := LUPDATE t n s.coalesced)
  else
     (M_failure (Subscript),s)
Proof
  rw[update_coalesced_def]>>
  fs[Marray_update_def]
QED

Theorem update_move_related_eqn[simp]:
    update_move_related n t s =
  if n < LENGTH s.move_related then
     (M_success (),s with move_related := LUPDATE t n s.move_related)
  else
     (M_failure (Subscript),s)
Proof
  rw[update_move_related_def]>>
  fs[Marray_update_def]
QED

(* --- *)

(* The following are also routine theorems, but slightly more complicated.
  TODO: can they be stated generically? *)

(* This asserts, e.g. that the monadic map of (\i.adj_ls_sub i) returns
   success if the input list were all within range *)
Theorem st_ex_MAP_adj_ls_sub:
    ∀ls s.
  EVERY (λv. v < LENGTH s.adj_ls) ls ⇒
  st_ex_MAP adj_ls_sub ls s = (M_success (MAP (λi. EL i s.adj_ls) ls),s)
Proof
  Induct>>fs[st_ex_MAP_def]>>fs msimps
QED

Theorem st_ex_MAP_degrees_sub:
    ∀ls s.
  EVERY (λv. v < LENGTH s.degrees) ls ⇒
  st_ex_MAP degrees_sub ls s = (M_success (MAP (λi. EL i s.degrees) ls),s)
Proof
  Induct>>fs[st_ex_MAP_def]>>fs msimps
QED
(* --- *)

(* --- the main (core) correctness proofs start here --- *)
Theorem remove_colours_frame:
    ∀adjs ks s res s'.
  remove_colours adjs ks s = (res,s') ⇒
  s = s'
Proof
  ho_match_mp_tac remove_colours_ind>>rw[remove_colours_def]>>
  fs msimps>>
  pop_assum mp_tac >> IF_CASES_TAC>> simp[]>>
  rw[]>>fs [case_eq_thms,tag_case_st]>>
  rw[]>>fs[]>>
  metis_tac[]
QED

Theorem remove_colours_success:
    ∀adjs ks s ls s'.
  remove_colours adjs ks s = (M_success ls,s') ⇒
  Abbrev(set ls ⊆ set ks ∧
  ∀n. MEM n adjs ∧ n < LENGTH s'.node_tag ⇒
    case EL n s.node_tag of
      Fixed c => ¬MEM c ls
    | _ => T)
Proof
  ho_match_mp_tac remove_colours_ind>>rw[remove_colours_def]>>
  fs msimps
  >-
    (rw[markerTheory.Abbrev_def]>>TOP_CASE_TAC>>fs[])
  >-
    rw[markerTheory.Abbrev_def,SUBSET_DEF]
  >>
  pop_assum mp_tac>>IF_CASES_TAC>>fs[]>>
  strip_tac>>
  fs[case_eq_thms,tag_case_st]>>rw[]>>
  first_x_assum drule>>
  strip_tac>>
  fs[markerTheory.Abbrev_def]>>
  rw[]>>fs[]
  >-
    (fs[SUBSET_DEF]>>
    rw[]>>first_x_assum drule>>
    IF_CASES_TAC>>rw[]>>fs[MEM_FILTER])
  >>
    CCONTR_TAC>>
    fs[SUBSET_DEF]>>
    first_x_assum drule>>
    IF_CASES_TAC>>rw[]>>fs[MEM_FILTER]
QED

Theorem no_clash_LUPDATE_Stemp[local]:
  no_clash adjls tags ⇒
  no_clash adjls (LUPDATE Stemp n tags)
Proof
  rw[no_clash_def]>>
  fs[EL_LUPDATE]>>
  rw[]>>every_case_tac>>rw[]>>fs[]>>
  first_x_assum drule>>
  disch_then drule>>fs[]>>
  fs[]
QED

Theorem no_clash_LUPDATE_Fixed[local]:
  undirected adjls ∧
  EVERY (λls. EVERY (λv. v < LENGTH tags) ls) adjls ∧
  n < LENGTH adjls ∧
  (∀m. MEM m (EL n adjls) ∧ m < LENGTH tags ⇒
    EL m tags ≠ Fixed x) ∧
  no_clash adjls tags ⇒
  no_clash adjls (LUPDATE (Fixed x) n tags)
Proof
  rw[no_clash_def]>>
  fs[EL_LUPDATE]>>
  rw[]
  >-
    (fs[has_edge_def]>>
    last_x_assum drule>>
    impl_tac>-
      (fs[EVERY_MEM,MEM_EL]>>
      metis_tac[])>>
    rw[]>>
    TOP_CASE_TAC>>simp[]>>
    CCONTR_TAC>>fs[])
  >>
    `has_edge adjls n x'` by
      metis_tac[undirected_def]>>
    fs[has_edge_def]>>
    qpat_x_assum`MEM n _` kall_tac>>
    last_x_assum drule>>
    impl_tac>-
      (fs[EVERY_MEM,MEM_EL]>>
      metis_tac[])>>
    rw[]>>
    TOP_CASE_TAC>>simp[]>>
    CCONTR_TAC>>fs[]
QED

Theorem remove_colours_succeeds[local]:
  ∀adj ks s s.
  EVERY (\v. v < LENGTH s.node_tag) adj ⇒
  ∃ls. remove_colours adj ks s = (M_success ls,s)
Proof
  ho_match_mp_tac remove_colours_ind>>rw[remove_colours_def]>>
  simp msimps>>
  Cases_on`EL x s.node_tag`>>fs[]>>
  rpt (first_x_assum drule)>>rw[]>>fs[]>>
  first_x_assum(qspec_then`n` assume_tac)>>fs[]>>
  rfs[]
QED

Theorem assign_Atemp_tag_correct:
    good_ra_state s ∧
  no_clash s.adj_ls s.node_tag ∧
  good_pref pref ∧
  n < s.dim ⇒
  ∃s'.
  assign_Atemp_tag ks pref n s = (M_success (),s') ∧
  (∀m.
    if n = m ∧ EL n s.node_tag = Atemp
      then EL n s'.node_tag ≠ Atemp
      else EL m s'.node_tag = EL m s.node_tag) ∧
  no_clash s'.adj_ls s'.node_tag ∧
  good_ra_state s' ∧
  s' = s with node_tag := s'.node_tag
Proof
  rw[assign_Atemp_tag_def]>>
  pop_assum mp_tac>>
  simp msimps>>
  fs[good_ra_state_def]>>
  strip_tac>>
  simp[Once markerTheory.Abbrev_def]>>
  TOP_CASE_TAC>> simp[]>>
  `EVERY (\v. v < LENGTH s.node_tag) (EL n s.adj_ls)` by
    fs[EVERY_MEM,MEM_EL,PULL_EXISTS]>>
  drule remove_colours_succeeds>>
  disch_then(qspec_then`ks` assume_tac)>>fs[]>>
  simp[ra_state_component_equality]>>
  TOP_CASE_TAC>> simp[EL_LUPDATE]
  >-
    simp[no_clash_LUPDATE_Stemp]
  >>
  qpat_abbrev_tac`ls = h::t`>>
  fs[good_pref_def]>>
  first_x_assum(qspecl_then [`n`,`ls`,`s`] assume_tac)>>fs[good_ra_state_def]>>
  rfs[]>>
  TOP_CASE_TAC>>fs[]>>
  simp[EL_LUPDATE,Abbr`ls`]>>
  imp_res_tac remove_colours_success>>
  match_mp_tac no_clash_LUPDATE_Fixed>>
  fs[markerTheory.Abbrev_def]>>
  rw[]>>first_x_assum drule>>
  fs[]>>
  TOP_CASE_TAC>>fs[]>>
  metis_tac[]
QED

Theorem assign_Atemps_FOREACH_lem[local]:
  ∀ls s ks prefs.
  good_ra_state s ∧
  no_clash s.adj_ls s.node_tag ∧
  good_pref prefs ∧
  EVERY (\v. v < s.dim) ls ==>
  ∃s'.
    st_ex_FOREACH ls (assign_Atemp_tag ks prefs) s = (M_success (),s') ∧
    no_clash s'.adj_ls s'.node_tag ∧
    good_ra_state s' ∧
    s' = s with node_tag := s'.node_tag ∧
    (∀m.
      if MEM m ls ∧ EL m s.node_tag = Atemp
        then EL m s'.node_tag ≠ Atemp
        else EL m s'.node_tag = EL m s.node_tag)
Proof
  Induct>>rw[st_ex_FOREACH_def]>>
  fs msimps>>
  drule (GEN_ALL assign_Atemp_tag_correct)>>
  rpt(disch_then drule)>>
  disch_then(qspec_then`ks` assume_tac)>>fs[]>>
  first_x_assum drule>>
  rpt (disch_then drule)>>
  fs[]>>simp[]>>
  disch_then(qspec_then`ks` assume_tac)>>fs[]>>
  qpat_x_assum`s' = _` SUBST_ALL_TAC>>rfs[]>>
  rw[]
  >-
    (rpt(first_x_assum (qspec_then`h` mp_tac))>>
    simp[]>>
    strip_tac>>IF_CASES_TAC>>fs[])
  >-
    metis_tac[]
  >>
    fs[]>>(
    rpt(first_x_assum (qspec_then`m` mp_tac))>>
    simp[]>>
    strip_tac>>IF_CASES_TAC>>fs[]>>
    metis_tac[])
QED

Theorem assign_Atemps_correct:
    ∀k ls prefs s.
  good_ra_state s ∧
  good_pref prefs ∧
  no_clash s.adj_ls s.node_tag ==>
  ∃s'.
  assign_Atemps k ls prefs s = (M_success (),s') ∧
  no_clash s'.adj_ls s'.node_tag ∧
  good_ra_state s' ∧
  s' = s with node_tag := s'.node_tag ∧
  EVERY (λn. n ≠ Atemp) s'.node_tag ∧
  (* The next one is probably necessary for coloring correctness *)
  !m.
    m < LENGTH s.node_tag ∧ EL m s.node_tag ≠ Atemp ⇒
    EL m s'.node_tag = EL m s.node_tag
Proof
  rw[assign_Atemps_def,get_dim_def]>>
  simp msimps>>
  qmatch_goalsub_abbrev_tac`st_ex_FOREACH lsf`>>
  qpat_abbrev_tac`ks = (GENLIST _ k)`>>
  (* The heuristic step *)
  drule assign_Atemps_FOREACH_lem>>
  rpt(disch_then drule)>>
  disch_then(qspecl_then[`lsf`,`ks`] assume_tac)>>
  fs[EVERY_FILTER,Abbr`lsf`]>>
  (* The "real" step *)
  drule assign_Atemps_FOREACH_lem>>
  rpt(disch_then drule)>>
  qpat_x_assum`s' = _` SUBST_ALL_TAC>>
  qmatch_goalsub_abbrev_tac`st_ex_FOREACH lsg`>>
  disch_then(qspecl_then[`lsg`,`ks`] assume_tac)>>
  fs[EVERY_GENLIST,Abbr`lsg`]>>
  CONJ_TAC
  >- (
    fs[EVERY_MEM,MEM_GENLIST,good_ra_state_def]>>
    CCONTR_TAC>>
    fs[MEM_EL]>>
    first_x_assum(qspec_then`n` assume_tac)>>
    rfs[]>>fs[ra_state_component_equality])
  >>
    fs[MEM_GENLIST,MEM_FILTER,good_ra_state_def]>>
    rw[]>>
    rpt(first_x_assum(qspec_then`m` assume_tac))>>rfs[]>>
    fs[ra_state_component_equality]>>
    rfs[]
QED

Theorem SORTED_HEAD_LT[local]:
  ∀ls.
  (col:num) < h ∧ SORTED (λx y. x≤y) (h::ls) ⇒
  ¬MEM col ls
Proof
  Induct>>srw_tac[][SORTED_DEF]
  >-
    DECIDE_TAC
  >>
    last_x_assum mp_tac>>impl_tac>>
    Cases_on`ls`>>full_simp_tac(srw_ss())[SORTED_DEF]>>DECIDE_TAC
QED

(* Correctness for the second step *)
Theorem unbound_colour_correct:
  ∀ls k k'.
  SORTED (λx y.x ≤ y) ls  ==>
  k ≤ unbound_colour k ls ∧
  ~MEM (unbound_colour k ls) ls
Proof
  Induct>>fs[unbound_colour_def]>>rw[]>>
  fs[]>>
  imp_res_tac SORTED_TL>>
  first_x_assum drule>>rw[]
  >-
    metis_tac[SORTED_HEAD_LT]
  >-
    (first_x_assum(qspec_then`h+1` assume_tac)>>fs[])
  >-
    (first_x_assum(qspec_then`h+1` assume_tac)>>fs[])
  >>
    first_x_assum(qspec_then`k` assume_tac)>>fs[]
QED

(*
  Good negated preference oracle may only inspect, but not touch the state
  Moreover, it must always select an element ≥ k not in the input list
*)
Definition good_neg_pref_def:
  good_neg_pref (k:num) pref ⇔
  ∀n bads s.
    good_ra_state s ⇒
    ∃res.
    pref n bads s = (M_success res,s) ∧
    case res of
      NONE => T
    | SOME c => ¬MEM c bads ∧ k <= c
End

Theorem is_Stemp_eqn[local,simp]:
  is_Stemp n s =
  if n < LENGTH s.node_tag then
    (M_success (EL n s.node_tag = Stemp),s)
  else
    (M_failure Subscript,s)
Proof
  rw[is_Stemp_def]>>simp msimps
QED

Theorem class_members_LN[local,simp]:
  class_members LN a = [a]
Proof
  simp[class_members_def,lookup_def]
QED

Theorem SND_get_class[local,simp]:
  SND (get_class ms a) = class_members ms a
Proof
  Cases_on`lookup a ms`>>simp[get_class_def,class_members_def]
QED

Theorem in_class_eqn[local]:
  ∀ys a s.
  EVERY (λy. y < LENGTH s.coalesced) ys ⇒
  in_class ys a s = (M_success (EXISTS (λy. EL y s.coalesced = a) ys),s)
Proof
  Induct>>rw[in_class_def]>>simp msimps>>rw[]
QED

Theorem touches_class_eqn[local]:
  ∀xs a s.
  good_ra_state s ∧ EVERY (λx. x < s.dim) xs ⇒
  touches_class xs a s =
    (M_success (EXISTS (λx. EXISTS (λy. EL y s.coalesced = a) (EL x s.adj_ls)) xs),s)
Proof
  Induct>>rw[touches_class_def]>>simp msimps>>
  rename1`x < s.dim`>>
  `x < LENGTH s.adj_ls ∧ EVERY (λy. y < LENGTH s.coalesced) (EL x s.adj_ls)` by
    gvs[good_ra_state_def,EVERY_EL]>>
  simp[in_class_eqn]>>
  rw[]
QED

Theorem st_ex_FOREACH_update_coalesced[local]:
  ∀ls f s.
  EVERY (λx. x < LENGTH s.coalesced) ls ⇒
  ∃cs.
    st_ex_FOREACH ls (λx. update_coalesced x (f x)) s =
      (M_success (),s with coalesced := cs) ∧
    LENGTH cs = LENGTH s.coalesced ∧
    ∀i. i < LENGTH cs ⇒ EL i cs = if MEM i ls then f i else EL i s.coalesced
Proof
  Induct>>rw[st_ex_FOREACH_def]>>simp msimps
  >- (qexists_tac`s.coalesced`>>simp[ra_state_component_equality])>>
  qmatch_goalsub_abbrev_tac`st_ex_FOREACH _ _ ss`>>
  first_x_assum(qspecl_then[`f`,`ss`] mp_tac)>>
  simp[Abbr`ss`]>>
  rw[]>>
  qexists_tac`cs`>>rw[]>>
  gvs[EL_LUPDATE]
QED

Theorem st_ex_FOREACH_update_node_tag[local]:
  ∀ls t s.
  EVERY (λx. x < LENGTH s.node_tag) ls ⇒
  ∃tags.
    st_ex_FOREACH ls (λx. update_node_tag x t) s =
      (M_success (),s with node_tag := tags) ∧
    LENGTH tags = LENGTH s.node_tag ∧
    ∀i. i < LENGTH tags ⇒ EL i tags = if MEM i ls then t else EL i s.node_tag
Proof
  Induct>>rw[st_ex_FOREACH_def]>>simp msimps
  >- (qexists_tac`s.node_tag`>>simp[ra_state_component_equality])>>
  qmatch_goalsub_abbrev_tac`st_ex_FOREACH _ _ ss`>>
  first_x_assum(qspecl_then[`t`,`ss`] mp_tac)>>
  simp[Abbr`ss`]>>
  rw[]>>
  qexists_tac`tags`>>rw[]>>
  gvs[EL_LUPDATE]
QED

(* The classes of assign_Stemps: coalesced[x] is the class of x,
   class_members ms a lists the members of class a, no two members of a
   class are adjacent, and a class is coloured all at once *)
Definition classes_ok_def:
  classes_ok s (ms:(num # num list) num_map) ⇔
    (∀x. x < s.dim ⇒ MEM x (class_members ms (EL x s.coalesced))) ∧
    (∀x a. a < s.dim ∧ MEM x (class_members ms a) ⇒
      x < s.dim ∧ EL x s.coalesced = a) ∧
    (∀x y. x < s.dim ∧ y < s.dim ∧ x ≠ y ∧ EL x s.coalesced = EL y s.coalesced ⇒
      ¬has_edge s.adj_ls x y) ∧
    (∀x y. x < s.dim ∧ y < s.dim ∧ EL x s.coalesced = EL y s.coalesced ∧
      EL x s.node_tag = Stemp ⇒ EL y s.node_tag = Stemp)
End

(* Merging class b into class a, when no member of b is adjacent to a
   member of a *)
Theorem merge_into_classes_ok[local]:
  good_ra_state s ∧ classes_ok s ms ∧
  n < s.dim ∧ m < s.dim ∧ EL n s.node_tag = Stemp ∧ EL m s.node_tag = Stemp ∧
  EL n s.coalesced = a ∧ EL m s.coalesced = b ∧ a ≠ b ∧
  ¬EXISTS (λx. EXISTS (λy. EL y s.coalesced = a) (EL x s.adj_ls))
    (class_members ms b) ∧
  LENGTH cs = s.dim ∧
  (∀i. i < s.dim ⇒
    EL i cs = if MEM i (class_members ms b) then a else EL i s.coalesced) ⇒
  good_ra_state (s with coalesced := cs) ∧
  ∀sz:num. classes_ok (s with coalesced := cs)
    (insert a (sz,class_members ms b ++ class_members ms a) (insert b (0,[]) ms))
Proof
  strip_tac>>
  `a < s.dim ∧ b < s.dim` by
    (qpat_x_assum`EL n _ = a`(SUBST1_TAC o SYM)>>
    qpat_x_assum`EL m _ = b`(SUBST1_TAC o SYM)>>
    fs[good_ra_state_def,EVERY_EL])>>
  `∀i. i < s.dim ⇒
    EL i cs = if EL i s.coalesced = b then a else EL i s.coalesced` by
    (fs[classes_ok_def]>>metis_tac[])>>
  `∀sz r. class_members
        (insert a (sz,class_members ms b ++ class_members ms a) (insert b (0,[]) ms)) r =
       if r = a then class_members ms b ++ class_members ms a
       else if r = b then [] else class_members ms r` by
    rw[class_members_def,lookup_insert]>>
  conj_tac
  >- (
    fs[good_ra_state_def,EVERY_EL]>>
    rw[])>>
  qpat_x_assum`∀i. _ ⇒ EL i cs = if MEM _ _ then _ else _` kall_tac>>
  gen_tac>>
  fs[classes_ok_def]>>
  rpt conj_tac
  >- (rw[]>>metis_tac[])
  >- (rw[]>>metis_tac[])
  >- (
    rpt strip_tac>>
    `undirected s.adj_ls` by fs[good_ra_state_def]>>
    `∀u v. u < s.dim ∧ v < s.dim ∧ EL u s.coalesced = a ∧ EL v s.coalesced = b ⇒
       ¬has_edge s.adj_ls u v` by (
      rpt strip_tac>>
      `has_edge s.adj_ls v u` by metis_tac[undirected_def]>>
      fs[has_edge_def,EVERY_MEM,EXISTS_MEM]>>
      metis_tac[])>>
    qpat_x_assum`EL x cs = EL y cs`mp_tac>>
    simp[]>>
    rw[]>>
    metis_tac[undirected_def])>>
  rpt strip_tac>>
  qpat_x_assum`EL x cs = EL y cs`mp_tac>>
  simp[]>>
  rw[]>>
  metis_tac[]
QED

Theorem merge_into_correct[local]:
  good_ra_state s ∧ classes_ok s ms ∧
  n < s.dim ∧ m < s.dim ∧ EL n s.node_tag = Stemp ∧ EL m s.node_tag = Stemp ∧
  EL n s.coalesced = a ∧ EL m s.coalesced = b ∧ a ≠ b ⇒
  ∃ms' s'.
    merge_into a b (get_class ms a) (get_class ms b) ms s = (M_success ms',s') ∧
    s' = s with coalesced := s'.coalesced ∧
    good_ra_state s' ∧ classes_ok s' ms'
Proof
  rw[merge_into_def]>>
  `LENGTH s.coalesced = s.dim ∧ EL n s.coalesced < s.dim ∧ EL m s.coalesced < s.dim` by
    fs[good_ra_state_def,EVERY_EL]>>
  `EVERY (λx. x < s.dim) (class_members ms (EL m s.coalesced))` by
    (fs[classes_ok_def,EVERY_MEM]>>metis_tac[])>>
  simp (touches_class_eqn::msimps)>>
  IF_CASES_TAC>- (simp[]>>qexists_tac`s`>>simp[])>>
  qspecl_then [`class_members ms (EL m s.coalesced)`,`λx. EL n s.coalesced`,`s`]
    (mp_tac o BETA_RULE) st_ex_FOREACH_update_coalesced>>
  impl_tac>- simp[]>>
  strip_tac>>
  simp[]>>
  mp_tac (Q.INST [`a` |-> `EL n s.coalesced`, `b` |-> `EL m s.coalesced`]
            merge_into_classes_ok)>>
  impl_tac>- fs[]>>
  simp[]
QED

Theorem merge_classes_correct[local]:
  good_ra_state s ∧ classes_ok s ms ∧
  n < s.dim ∧ m < s.dim ∧ EL n s.node_tag = Stemp ∧ EL m s.node_tag = Stemp ∧
  EL n s.coalesced ≠ EL m s.coalesced ⇒
  ∃ms' s'.
    merge_classes (EL n s.coalesced) (EL m s.coalesced) ms s = (M_success ms',s') ∧
    s' = s with coalesced := s'.coalesced ∧
    good_ra_state s' ∧ classes_ok s' ms'
Proof
  rw[merge_classes_def]>>simp msimps>>
  IF_CASES_TAC
  >- (
    irule (Q.INST [`a` |-> `EL n s.coalesced`, `b` |-> `EL m s.coalesced`]
             merge_into_correct)>>
    simp[])>>
  irule (Q.INST [`n` |-> `m`, `m` |-> `n`, `a` |-> `EL m s.coalesced`,
                 `b` |-> `EL n s.coalesced`] merge_into_correct)>>
  simp[]
QED

Theorem merge_partners_correct[local]:
  ∀ps n ms s.
  good_ra_state s ∧ classes_ok s ms ∧
  n < s.dim ∧ EL n s.node_tag = Stemp ⇒
  ∃ms' s'.
    merge_partners n ps ms s = (M_success ms',s') ∧
    s' = s with coalesced := s'.coalesced ∧
    good_ra_state s' ∧ classes_ok s' ms'
Proof
  Induct>- (rw[merge_partners_def]>>simp msimps)>>
  qx_gen_tac`m`>>rw[merge_partners_def]>>simp (get_dim_def::msimps)>>
  `LENGTH s.node_tag = s.dim ∧ LENGTH s.coalesced = s.dim` by fs[good_ra_state_def]>>
  reverse (Cases_on`m < s.dim ∧ EL m s.node_tag = Stemp`)
  >- (Cases_on`m < s.dim`>>fs[])>>
  fs[]>>
  Cases_on`EL n s.coalesced = EL m s.coalesced`>>fs[]>>
  mp_tac merge_classes_correct>>
  impl_tac>- simp[]>>
  disch_then(qx_choosel_then[`ms1`,`s1`] strip_assume_tac)>>
  simp[]>>
  `s1.dim = s.dim ∧ s1.node_tag = s.node_tag` by
    (qpat_x_assum`s1 = _`SUBST1_TAC>>simp[])>>
  last_x_assum(qspecl_then[`n`,`ms1`,`s1`] mp_tac)>>
  impl_tac>- simp[]>>
  disch_then(qx_choosel_then[`ms2`,`s2`] strip_assume_tac)>>
  qexists_tac`ms2`>>qexists_tac`s2`>>
  fs[ra_state_component_equality]
QED

Theorem merge_Stemps_correct[local]:
  ∀ns mvs ms s.
  good_ra_state s ∧ classes_ok s ms ∧
  EVERY (λn. n < s.dim) ns ⇒
  ∃ms' s'.
    merge_Stemps mvs ns ms s = (M_success ms',s') ∧
    s' = s with coalesced := s'.coalesced ∧
    good_ra_state s' ∧ classes_ok s' ms'
Proof
  Induct>- (rw[merge_Stemps_def]>>simp msimps)>>
  qx_gen_tac`n`>>rw[merge_Stemps_def]>>simp msimps>>
  `n < LENGTH s.node_tag` by fs[good_ra_state_def]>>
  simp[]>>
  reverse IF_CASES_TAC>- fs[]>>
  qmatch_goalsub_abbrev_tac`merge_partners n ps ms s`>>
  `∃ms1 s1.
     merge_partners n ps ms s = (M_success ms1,s1) ∧
     s1 = s with coalesced := s1.coalesced ∧
     good_ra_state s1 ∧ classes_ok s1 ms1` by
    (irule merge_partners_correct>>fs[])>>
  `s1.dim = s.dim` by
    (qpat_x_assum`s1 = _`SUBST1_TAC>>simp[])>>
  `∃ms2 s2.
     merge_Stemps mvs ns ms1 s1 = (M_success ms2,s2) ∧
     s2 = s1 with coalesced := s2.coalesced ∧
     good_ra_state s2 ∧ classes_ok s2 ms2` by
    (last_x_assum irule>>fs[])>>
  qexists_tac`ms2`>>qexists_tac`s2`>>
  fs[ra_state_component_equality]
QED

Theorem first_pref_correct[local]:
  ∀xs k prefs bads s.
  good_neg_pref k prefs ∧ good_ra_state s ⇒
  ∃res.
    first_pref prefs xs bads s = (M_success res,s) ∧
    case res of NONE => T | SOME c => ¬MEM c bads ∧ k ≤ c
Proof
  Induct>>rw[first_pref_def]>>simp msimps>>
  `∃res. prefs h bads s = (M_success res,s) ∧
     case res of NONE => T | SOME c => ¬MEM c bads ∧ k ≤ c` by
    metis_tac[good_neg_pref_def]>>
  simp[]>>
  TOP_CASE_TAC>>fs[]
QED

Theorem stack_colours_correct[local]:
  ∀ys acc s.
  EVERY (λy. y < LENGTH s.node_tag) ys ⇒
  ∃cols.
    stack_colours k ys acc s = (M_success cols,s) ∧
    ∀c. MEM c cols ⇔
      MEM c acc ∨ ∃y. MEM y ys ∧ c = tag_col (EL y s.node_tag) ∧ k ≤ c
Proof
  Induct>- simp(stack_colours_def::msimps)>>
  qx_gen_tac`y`>>rw[stack_colours_def]>>simp msimps>>
  qmatch_goalsub_abbrev_tac`stack_colours k ys acc' s`>>
  first_x_assum(qspecl_then[`acc'`,`s`] mp_tac)>>
  impl_tac>- simp[]>>
  strip_tac>>
  simp[Abbr`acc'`]>>
  rw[]>>
  metis_tac[]
QED

Theorem neighbour_colours_correct[local]:
  ∀xs acc s.
  good_ra_state s ∧ EVERY (λx. x < s.dim) xs ⇒
  ∃cols.
    neighbour_colours k xs acc s = (M_success cols,s) ∧
    ∀c. MEM c cols ⇔
      MEM c acc ∨
      ∃x y. MEM x xs ∧ MEM y (EL x s.adj_ls) ∧ c = tag_col (EL y s.node_tag) ∧ k ≤ c
Proof
  Induct>- simp(neighbour_colours_def::msimps)>>
  qx_gen_tac`x`>>rw[neighbour_colours_def]>>simp msimps>>
  `x < LENGTH s.adj_ls ∧ EVERY (λy. y < LENGTH s.node_tag) (EL x s.adj_ls)` by
    gvs[good_ra_state_def,EVERY_EL]>>
  qspecl_then[`EL x s.adj_ls`,`acc`,`s`] mp_tac stack_colours_correct>>
  impl_tac>- simp[]>>
  disch_then(qx_choose_then`cols1` strip_assume_tac)>>
  simp[]>>
  first_x_assum(qspecl_then[`cols1`,`s`] mp_tac)>>
  impl_tac>- simp[]>>
  strip_tac>>
  simp[]>>
  metis_tac[]
QED

Theorem colour_Stemp_correct[local]:
  good_ra_state s ∧ classes_ok s ms ∧
  no_clash s.adj_ls s.node_tag ∧ good_neg_pref k prefs ∧ n < s.dim ⇒
  ∃s'.
    colour_Stemp k prefs ms n s = (M_success (),s') ∧
    s' = s with node_tag := s'.node_tag ∧
    good_ra_state s' ∧ classes_ok s' ms ∧ no_clash s'.adj_ls s'.node_tag ∧
    EL n s'.node_tag ≠ Stemp ∧
    ∀m. m < s.dim ⇒
      EL m s'.node_tag = EL m s.node_tag ∨
      EL m s.node_tag = Stemp ∧ ∃c. k ≤ c ∧ EL m s'.node_tag = Fixed c
Proof
  rw[colour_Stemp_def]>>simp msimps>>
  `n < LENGTH s.node_tag ∧ n < LENGTH s.coalesced ∧
   LENGTH s.adj_ls = s.dim ∧ LENGTH s.node_tag = s.dim` by
    fs[good_ra_state_def]>>
  reverse (Cases_on`EL n s.node_tag = Stemp`)>- simp[]>>
  simp[]>>
  qabbrev_tac`xs = class_members ms (EL n s.coalesced)`>>
  `EL n s.coalesced < s.dim` by fs[good_ra_state_def,EVERY_EL]>>
  `MEM n xs ∧ EVERY (λx. x < s.dim) xs ∧
   (∀x. MEM x xs ⇒ EL x s.coalesced = EL n s.coalesced)` by
    (fs[classes_ok_def,EVERY_MEM,Abbr`xs`]>>metis_tac[])>>
  `∀x. MEM x xs ⇒ EL x s.node_tag = Stemp` by
    (fs[classes_ok_def,EVERY_MEM]>>metis_tac[])>>
  `∀x y. MEM x xs ∧ MEM y xs ∧ x ≠ y ⇒ ¬has_edge s.adj_ls x y` by
    (fs[classes_ok_def,EVERY_MEM]>>metis_tac[])>>
  qspecl_then[`xs`,`[]`,`s`] mp_tac neighbour_colours_correct>>
  impl_tac>- simp[]>>
  disch_then(qx_choose_then`cols` strip_assume_tac)>>
  simp[]>>
  qmatch_goalsub_abbrev_tac`first_pref prefs xs bads`>>
  `∃res. first_pref prefs xs bads s = (M_success res,s) ∧
     case res of NONE => T | SOME c => ¬MEM c bads ∧ k ≤ c` by
    metis_tac[first_pref_correct]>>
  simp[]>>
  qabbrev_tac`col = case res of NONE => unbound_colour k bads | SOME y => y`>>
  `k ≤ col ∧ ¬MEM col bads` by
    (`SORTED (λx y. x ≤ y) bads` by
       (simp[Abbr`bads`]>>
       match_mp_tac sort_SORTED>>
       fs[relationTheory.transitive_def,relationTheory.total_def])>>
    Cases_on`res`>>fs[Abbr`col`]>>
    metis_tac[unbound_colour_correct])>>
  qspecl_then[`xs`,`Fixed col`,`s`] mp_tac st_ex_FOREACH_update_node_tag>>
  impl_tac>- fs[EVERY_MEM]>>
  strip_tac>>simp[]>>
  rpt conj_tac
  >- fs[good_ra_state_def]
  >- (
    `∀x. x < s.dim ∧ EL x s.coalesced = EL n s.coalesced ⇒ MEM x xs` by
      (fs[classes_ok_def,Abbr`xs`]>>metis_tac[])>>
    fs[classes_ok_def]>>
    rpt strip_tac>>
    rfs[]>>
    Cases_on`MEM x xs`>>fs[]>>
    Cases_on`MEM y xs`>>fs[]>>
    metis_tac[])
  >- (
    `∀x y. MEM x xs ∧ has_edge s.adj_ls x y ⇒ EL y s.node_tag ≠ Fixed col` by
      (rw[has_edge_def]>>strip_tac>>
      qpat_x_assum`¬MEM col bads`mp_tac>>
      simp[Abbr`bads`,sort_MEM]>>
      metis_tac[tag_col_def])>>
    `undirected s.adj_ls` by fs[good_ra_state_def]>>
    rw[no_clash_def]>>
    `x < s.dim ∧ y < s.dim` by fs[has_edge_def]>>
    rfs[]>>
    Cases_on`MEM x xs`>>Cases_on`MEM y xs`>>fs[]
    >- metis_tac[]
    >- (TOP_CASE_TAC>>rw[]>>metis_tac[])
    >- (TOP_CASE_TAC>>rw[]>>metis_tac[undirected_def])>>
    qpat_x_assum`no_clash _ _`mp_tac>>
    simp[no_clash_def]>>
    disch_then drule>>
    simp[])>>
  rw[]>>metis_tac[]
QED

Theorem colour_Stemps_FOREACH[local]:
  ∀ms ns s.
  good_ra_state s ∧ classes_ok s ms ∧
  no_clash s.adj_ls s.node_tag ∧ good_neg_pref k prefs ∧
  EVERY (λn. n < s.dim) ns ⇒
  ∃s'.
    st_ex_FOREACH ns (colour_Stemp k prefs ms) s = (M_success (),s') ∧
    s' = s with node_tag := s'.node_tag ∧
    good_ra_state s' ∧ no_clash s'.adj_ls s'.node_tag ∧
    (∀m. MEM m ns ⇒ EL m s'.node_tag ≠ Stemp) ∧
    ∀m. m < s.dim ⇒
      EL m s'.node_tag = EL m s.node_tag ∨
      EL m s.node_tag = Stemp ∧ ∃c. k ≤ c ∧ EL m s'.node_tag = Fixed c
Proof
  gen_tac>>Induct>>rw[st_ex_FOREACH_def]>>simp msimps>>
  drule_all colour_Stemp_correct>>
  disch_then(qx_choose_then`s1` strip_assume_tac)>>
  simp[]>>
  `s1.dim = s.dim` by
    (qpat_x_assum`s1 = _`SUBST1_TAC>>simp[])>>
  qpat_x_assum`∀s. _ ⇒ ∃s'. st_ex_FOREACH _ _ _ = _ ∧ _`
    (qspec_then`s1` mp_tac)>>
  impl_tac>- fs[]>>
  disch_then(qx_choose_then`s2` strip_assume_tac)>>
  qexists_tac`s2`>>
  simp[]>>
  rpt conj_tac
  >- fs[ra_state_component_equality]
  >- (rw[]>>metis_tac[])>>
  rw[]>>
  metis_tac[]
QED

Theorem assign_Stemps_correct:
  good_ra_state s ∧
  no_clash s.adj_ls s.node_tag ∧
  good_neg_pref k prefs ⇒
  ∃s'.
    assign_Stemps k mvs prefs s = (M_success (),s') ∧
    no_clash s'.adj_ls s'.node_tag ∧
    good_ra_state s' ∧
    s' = s with <| node_tag := s'.node_tag; coalesced := s'.coalesced |> ∧
    ∀m.
      m < LENGTH s.node_tag ==>
      if EL m s.node_tag = Stemp then
        ∃k'. EL m s'.node_tag = Fixed k' ∧ k ≤ k'
      else
      EL m s'.node_tag = EL m s.node_tag
Proof
  rw[assign_Stemps_def]>>simp (get_dim_def::msimps)>>
  `LENGTH s.coalesced = s.dim ∧ LENGTH s.node_tag = s.dim` by
    fs[good_ra_state_def]>>
  `do_upd_coalesce = λx. update_coalesced x x` by
    simp[FUN_EQ_THM,do_upd_coalesce_def]>>
  pop_assum SUBST1_TAC>>
  qspecl_then[`GENLIST (λx. x) s.dim`,`λx. x`,`s`]
    (mp_tac o BETA_RULE) st_ex_FOREACH_update_coalesced>>
  impl_tac>- simp[EVERY_GENLIST]>>
  strip_tac>>simp[]>>
  `∀i. i < s.dim ⇒ EL i cs = i` by simp[MEM_GENLIST]>>
  qabbrev_tac`s1 = s with coalesced := cs`>>
  `good_ra_state s1 ∧ classes_ok s1 LN` by
    (simp[Abbr`s1`,classes_ok_def]>>
    fs[good_ra_state_def,EVERY_EL]>>
    metis_tac[])>>
  `∃ms2 s2.
     merge_Stemps mvs (GENLIST (λx. x) s.dim) LN s1 = (M_success ms2,s2) ∧
     s2 = s1 with coalesced := s2.coalesced ∧
     good_ra_state s2 ∧ classes_ok s2 ms2` by
    (irule merge_Stemps_correct>>simp[Abbr`s1`,EVERY_GENLIST])>>
  `s2.dim = s.dim ∧ s2.adj_ls = s.adj_ls ∧ s2.node_tag = s.node_tag` by
    (qpat_x_assum`s2 = _`SUBST1_TAC>>simp[Abbr`s1`])>>
  qspecl_then[`ms2`,`GENLIST (λx. x) s.dim`,`s2`] mp_tac colour_Stemps_FOREACH>>
  impl_tac>- simp[EVERY_GENLIST]>>
  disch_then(qx_choose_then`s3` strip_assume_tac)>>
  qexists_tac`s3`>>
  simp[]>>
  conj_tac
  >- fs[Abbr`s1`,ra_state_component_equality]>>
  rw[]>>
  gvs[MEM_GENLIST]>>
  metis_tac[]
QED

(* --  Random sanity checks that will be needed at some point -- *)

(* Checking that biased_pref satisfies good_pref *)
Theorem first_match_col_correct[local]:
  ∀x ks s.
  ∃res. first_match_col ks x s = (res,s) ∧
  case res of
    M_failure v => v = Subscript
  | M_success (SOME k) => MEM k ks
  | _ => T
Proof
  Induct>>fs[first_match_col_def]>>fs msimps>>
  rw[]>>
  TOP_CASE_TAC>>fs[]>>
  IF_CASES_TAC>>fs[]
QED

Theorem coalesce_root_success:
  ∀n s. good_ra_state s ∧ n < s.dim ⇒
  ∃v. coalesce_root n s = (M_success v, s)
Proof
  completeInduct_on `n` >>
  rw[Once coalesce_root_def] >>
  simp msimps >>
  fs[good_ra_state_def] >>
  `EL n s.coalesced < s.dim` by (fs[EVERY_EL]) >>
  simp[is_Fixed_def] >> simp msimps >>
  TOP_CASE_TAC >> simp msimps >>
  IF_CASES_TAC >> simp msimps >>
  first_x_assum (qspec_then `EL n s.coalesced` mp_tac) >>
  simp[] >>
  disch_then (qspec_then `s` mp_tac) >>
  simp[good_ra_state_def]
QED

Theorem good_pref_biased_pref:
    ∀t. good_pref (biased_pref t)
Proof
  rw[good_pref_def,biased_pref_def]>>
  fs[get_dim_def]>>simp msimps>>
  IF_CASES_TAC>>fs[]>>
  drule_all coalesce_root_success >>
  strip_tac >> simp[] >>
  fs[good_ra_state_def,handle_Subscript_def]>>
  cases_on`lookup n t`>>fs[]>>
  qmatch_goalsub_abbrev_tac`first_match_col _ ls _`>>
  Q.ISPECL_THEN [`ls`,`ks`,`s`] assume_tac first_match_col_correct>>fs[]>>
  EVERY_CASE_TAC>>fs[]
QED

(* Checking that the bijection produced is correct *)

Definition in_clash_tree_def:
  (in_clash_tree (Delta w r) x ⇔ MEM x w ∨ MEM x r) ∧
  (in_clash_tree (Set names) x ⇔ x ∈ domain names) ∧
  (in_clash_tree (Branch name_opt t1 t2) x ⇔
    in_clash_tree t1 x ∨
    in_clash_tree t2 x ∨
    case name_opt of
      SOME names => x ∈ domain names
    | NONE => F) ∧
  (in_clash_tree (Seq t t') x ⇔ in_clash_tree t x ∨ in_clash_tree t' x)
End

(*g inverts f as an sptree *)
Definition sp_inverts_def:
  sp_inverts f g ⇔
  ∀m fm.
    lookup m f = SOME fm ⇒
    lookup fm g = SOME m
End

Theorem sp_inverts_insert:
    sp_inverts f g ∧
  x ∉ domain f ∧
  y ∉ domain g ⇒
  sp_inverts (insert x y f) (insert y x g)
Proof
  rw[sp_inverts_def,lookup_insert]>>
  pop_assum mp_tac>> IF_CASES_TAC>> rw[]>>
  CCONTR_TAC >> fs[]>> first_x_assum drule>>
  fs[domain_lookup]
QED

Theorem list_remap_domain[local]:
  ∀ls ta fa n ta' fa' n'.
  list_remap ls (ta,fa,n) = (ta',fa',n') ⇒
  domain ta' = domain ta ∪ set ls
Proof
  Induct>>rw[list_remap_def]>>
  EVERY_CASE_TAC>>
  first_x_assum drule>>fs[domain_insert]>>
  fs[EXTENSION]>>
  metis_tac[domain_lookup]
QED

val list_remap_bij = Q.prove(`
  ∀ls ta fa n ta' fa' n'.
  list_remap ls (ta,fa,n) = (ta',fa',n') ∧
  sp_inverts ta fa ∧
  sp_inverts fa ta ∧
  domain fa = count n ==>
  Abbrev(sp_inverts ta' fa' ∧
  sp_inverts fa' ta' ∧
  domain fa' = count n')`,
  Induct>>rw[list_remap_def]>>fs[markerTheory.Abbrev_def]>>
  reverse EVERY_CASE_TAC>>
  first_x_assum drule
  >-
    metis_tac[]
  >>
    impl_tac >-
      (rw[]>>
      TRY(match_mp_tac sp_inverts_insert>>
        fs[]>>
        CCONTR_TAC>>rfs[domain_lookup])>>
      fs[domain_insert,EXTENSION])>>
    metis_tac[])|>SIMP_RULE std_ss [markerTheory.Abbrev_def];

Theorem mk_bij_aux_domain[local]:
  ∀ct ta fa n ta' fa' n'.
  mk_bij_aux ct (ta,fa,n) = (ta',fa',n') ⇒
  domain ta' = domain ta ∪ {x | in_clash_tree ct x}
Proof
  Induct>>rw[mk_bij_aux_def]>>fs[in_clash_tree_def]
  >- (
    Cases_on`list_remap l0 (ta,fa,n)`>>Cases_on`r`>>
    imp_res_tac list_remap_domain>>
    fs[EXTENSION]>>
    metis_tac[])
  >- (
    imp_res_tac list_remap_domain>>
    fs[EXTENSION,toAList_domain])
  >- (
    `∃ta1 fa1 n1. mk_bij_aux ct (ta,fa,n) = (ta1,fa1,n1) ∧
     ∃ta2 fa2 n2. mk_bij_aux ct' (ta1,fa1,n1) = (ta2,fa2,n2)` by
       metis_tac[PAIR]>>
    last_x_assum drule>> simp[markerTheory.Abbrev_def]>>
    strip_tac>>
    last_x_assum drule >> simp[markerTheory.Abbrev_def]>>
    strip_tac>>
    qpat_x_assum`_= (_,_,n')` mp_tac>> TOP_CASE_TAC>> fs[]
    >-
      (rw[]>>
      simp[EXTENSION]>>metis_tac[])
    >>
      strip_tac>> drule list_remap_domain>>
      rw[]>>simp[EXTENSION,toAList_domain]>>
      metis_tac[])
  >>
    `∃ta1 fa1 n1. mk_bij_aux ct' (ta,fa,n) = (ta1,fa1,n1) ∧
     ∃ta2 fa2 n2. mk_bij_aux ct (ta1,fa1,n1) = (ta2,fa2,n2)` by
       metis_tac[PAIR]>>
    fs[]>>
    last_x_assum drule>> simp[markerTheory.Abbrev_def]>>
    strip_tac>>
    last_x_assum drule >> simp[markerTheory.Abbrev_def]>>
    rw[]>>simp[EXTENSION]>>
    metis_tac[]
QED

val mk_bij_aux_bij = Q.prove(`
  ∀ct ta fa n ta' fa' n'.
  mk_bij_aux ct (ta,fa,n) = (ta',fa',n') ∧
  sp_inverts ta fa ∧
  sp_inverts fa ta ∧
  domain fa = count n ==>
  Abbrev(sp_inverts ta' fa' ∧
  sp_inverts fa' ta' ∧
  domain fa' = count n')`,
  Induct>>rw[mk_bij_aux_def]>>
  simp[markerTheory.Abbrev_def]
  >- (
    Cases_on`list_remap l0 (ta,fa,n)`>>Cases_on`r`>>
    match_mp_tac list_remap_bij>>
    asm_exists_tac>> simp[]>>
    match_mp_tac list_remap_bij>>
    metis_tac[])
  >- (
    match_mp_tac list_remap_bij>>
    asm_exists_tac>> fs[])
  >- (
    `∃ta1 fa1 n1. mk_bij_aux ct (ta,fa,n) = (ta1,fa1,n1) ∧
     ∃ta2 fa2 n2. mk_bij_aux ct' (ta1,fa1,n1) = (ta2,fa2,n2)` by
       metis_tac[PAIR]>>
    last_x_assum drule>> simp[markerTheory.Abbrev_def]>>
    strip_tac>>
    last_x_assum drule >> simp[markerTheory.Abbrev_def]>>
    strip_tac>>
    qpat_x_assum`_= (_,_,n')` mp_tac>> TOP_CASE_TAC>> fs[]
    >-
      metis_tac[]
    >>
      strip_tac>> metis_tac[list_remap_bij])
  >>
    `∃ta1 fa1 n1. mk_bij_aux ct' (ta,fa,n) = (ta1,fa1,n1) ∧
     ∃ta2 fa2 n2. mk_bij_aux ct (ta1,fa1,n1) = (ta2,fa2,n2)` by
       metis_tac[PAIR]>>
    fs[]>>
    last_x_assum drule>> simp[markerTheory.Abbrev_def]>>
    strip_tac>>
    last_x_assum drule >> simp[markerTheory.Abbrev_def]) |> SIMP_RULE std_ss [markerTheory.Abbrev_def];

Theorem list_remap_wf[local]:
  ∀l ta fa n ta' fa' n'.
  list_remap l (ta,fa,n) = (ta',fa',n') /\
  wf ta ∧ wf fa ==>
  wf ta' ∧ wf fa'
Proof
  Induct>>fs[list_remap_def,FORALL_PROD]>>
  rw[]>>
  EVERY_CASE_TAC>>fs[]>>
  first_x_assum drule>>
  rpt (disch_then drule)>>
  fs[wf_insert]
QED

Theorem mk_bij_aux_wf:
    ∀ct ta fa n ta' fa' n'.
  mk_bij_aux ct (ta,fa,n) = (ta',fa',n') /\
  wf ta ∧ wf fa ⇒
  Abbrev(wf ta' ∧ wf fa')
Proof
  Induct>>rw[mk_bij_aux_def]
  >-
    (Cases_on`list_remap l0 (ta,fa,n)`>>Cases_on`r`>>
    simp[markerTheory.Abbrev_def]>>
    drule list_remap_wf>>fs[]>>strip_tac>>
    metis_tac[PAIR_EQ,PAIR,list_remap_wf,FST,SND])
  >-
    (simp[markerTheory.Abbrev_def]>>
    drule list_remap_wf>>fs[])
  >-
    (
    `∃ta1 fa1 n1. mk_bij_aux ct (ta,fa,n) = (ta1,fa1,n1) ∧
     ∃ta2 fa2 n2. mk_bij_aux ct' (ta1,fa1,n1) = (ta2,fa2,n2)` by
       metis_tac[PAIR]>>
    last_x_assum drule>> simp[markerTheory.Abbrev_def]>>
    strip_tac>>
    last_x_assum drule >> simp[markerTheory.Abbrev_def]>>
    strip_tac>>
    qpat_x_assum`_= (_,_,n')` mp_tac>> TOP_CASE_TAC>> fs[]
    >-
      metis_tac[]
    >>
      strip_tac>>
      metis_tac[list_remap_wf])
  >>
    `∃ta1 fa1 n1. mk_bij_aux ct' (ta,fa,n) = (ta1,fa1,n1) ∧
     ∃ta2 fa2 n2. mk_bij_aux ct (ta1,fa1,n1) = (ta2,fa2,n2)` by
       metis_tac[PAIR]>>
    fs[]>>
    last_x_assum drule>> simp[markerTheory.Abbrev_def]>>
    strip_tac>>
    last_x_assum drule >> simp[markerTheory.Abbrev_def]
QED

(* Properties of the graph manipulating functions
   All of these simultaneously prove success
   together with the correctness properties.

   One could also imagine proving the success separately from
   the correctness
*)
(* the list represents a clique *)
Definition is_clique_def:
  is_clique ls adjls ⇔
  ∀x y. MEM x ls ∧ MEM y ls ∧ x ≠ y ⇒
    has_edge adjls x y
End

Definition is_subgraph_def:
  is_subgraph g h ⇔
  ∀x y.
    has_edge g x y ⇒ has_edge h x y
End

Theorem is_subgraph_refl:
  is_subgraph s s
Proof
  rw[is_subgraph_def]
QED

Theorem is_subgraph_trans:
    is_subgraph s s' ∧
  is_subgraph s' s'' ==>
  is_subgraph s s''
Proof
  rw[is_subgraph_def]
QED

(* TODO quick sanity check: move to proof file when done *)
Definition hide_def:
  hide x = x
End

Theorem GT_TRANS[local]:
  a:num > b ∧ b > c ⇒ a > c
Proof
  fs[]
QED

Theorem GT_sorted_eq[local]:
  SORTED $> (x:num::L) ⇔ SORTED $> L ∧ ∀y. MEM y L ⇒ x > y
Proof
  match_mp_tac SORTED_EQ>>
  fs[transitive_def]
QED

Theorem sorted_insert_correct:
    ∀ls.
  SORTED $> ls ⇒
    SORTED $> (sorted_insert x ls) ∧
    ∀z.
    MEM z (sorted_insert x ls) ⇔ x = z ∨ MEM z ls
Proof
  Induct>>
  rw[sorted_insert_def, GT_sorted_eq]>>
  fs[]>>
  metis_tac[GT_TRANS]
QED

Theorem sorted_mem_correct:
    ∀ls.
  SORTED $> ls ⇒
  (sorted_mem x ls ⇔ MEM x ls)
Proof
  Induct>>rw[sorted_mem_def]>>
  fs[GT_sorted_eq]>>
  rw[EQ_IMP_THM]>>
  simp[NOT_GREATER]>>
  first_x_assum drule>>fs[]
QED

Theorem insert_edge_succeeds:
    good_ra_state s ∧
  y < s.dim ∧
  x < s.dim ⇒
  ∃s'. insert_edge x y s = (M_success (),s') ∧
  good_ra_state s' ∧
  s' = s with adj_ls := s'.adj_ls ∧
  ∀a b.
  (has_edge s'.adj_ls a b ⇔
    (a = x ∧ b = y) ∨ (a = y ∧ b = x) ∨ (has_edge s.adj_ls a b))
Proof
  rw[good_ra_state_def,insert_edge_def]>>fs msimps>>
  CONJ_TAC>- (
    match_mp_tac IMP_EVERY_LUPDATE>>
    CONJ_TAC>- (
      simp[EVERY_MEM]>>
      fs[EVERY_MEM]>>
      metis_tac[sorted_insert_correct,MEM_EL])>>
    match_mp_tac IMP_EVERY_LUPDATE>>
    simp[EVERY_MEM]>>
    fs[EVERY_MEM]>>
    metis_tac[sorted_insert_correct,MEM_EL] ) >>
  CONJ_TAC>- (
    match_mp_tac IMP_EVERY_LUPDATE>>
    CONJ_TAC>- (
      simp[EVERY_MEM]>>
      fs[EVERY_MEM]>>
      metis_tac[sorted_insert_correct,MEM_EL])>>
    match_mp_tac IMP_EVERY_LUPDATE>>
    simp[EVERY_MEM]>>
    fs[EVERY_MEM]>>
    metis_tac[sorted_insert_correct,MEM_EL] ) >>
  CONJ_ASM2_TAC>- (
    fs[undirected_def]>>
    metis_tac[])>>
  rw[has_edge_def]>>
  simp[EL_LUPDATE]>>
  fs[EVERY_MEM]>>
  rw[]>>metis_tac[sorted_insert_correct,MEM_EL]
QED

Theorem list_insert_edge_succeeds:
    ∀ys x s.
  good_ra_state s ∧
  x < s.dim ∧
  EVERY ( λy. y < s.dim) ys ⇒
  ∃s'. list_insert_edge x ys s = (M_success (),s') ∧
  good_ra_state s' ∧
  s' = s with adj_ls := s'.adj_ls ∧
  ∀a b.
  (has_edge s'.adj_ls a b ⇔
    (a = x ∧ MEM b ys) ∨
    (b = x ∧ MEM a ys) ∨
    (has_edge s.adj_ls a b))
Proof
  Induct>>rw[list_insert_edge_def]>>fs msimps>>
  drule (GEN_ALL insert_edge_succeeds)>>
  disch_then (qspecl_then [`h`,`x`] assume_tac)>>rfs[]>>
  last_x_assum drule>>
  qpat_x_assum`s' = _` SUBST_ALL_TAC>>fs[]>>
  disch_then (qspec_then`x` strip_assume_tac)>>rfs[]>>
  rw[]>>metis_tac[]
QED

(* From here onwards we stop characterizing s'.adj_ls exactly
   although it could be done
 *)
Theorem clique_insert_edge_succeeds:
    ∀ls s.
  good_ra_state s ∧
  EVERY ( λy. y < s.dim) ls ==>
  ∃s'. clique_insert_edge ls s = (M_success (),s') ∧
  good_ra_state s' ∧
  s' = s with adj_ls := s'.adj_ls ∧
  is_clique ls s'.adj_ls ∧
  is_subgraph s.adj_ls s'.adj_ls
Proof
  Induct>>rw[clique_insert_edge_def]>>fs msimps
  >-
    fs[ra_state_component_equality,is_subgraph_def,is_clique_def]>>
  drule list_insert_edge_succeeds>>
  rpt (disch_then drule)>>
  strip_tac>>simp[]>>
  last_x_assum drule>>
  qpat_x_assum`s' = _` SUBST_ALL_TAC>>fs[]>>
  strip_tac>>fs[]>>
  CONJ_TAC>-
    (fs[is_clique_def,is_subgraph_def]>>
    reverse (rw[]) >- metis_tac[] >>
    fs[EVERY_MEM])
  >>
  match_mp_tac (GEN_ALL is_subgraph_trans)>>
  qexists_tac`s'.adj_ls`>>fs[is_subgraph_def]
QED

Theorem extend_clique_succeeds:
    ∀ls cli s.
  good_ra_state s ∧
  is_clique cli s.adj_ls ∧
  EVERY ( λy. y < s.dim) ls ∧
  ALL_DISTINCT cli ∧
  EVERY ( λy. y < s.dim) cli ⇒
  ∃cli' s'. extend_clique ls cli s = (M_success cli', s') ∧
  good_ra_state s' ∧
  ALL_DISTINCT cli' ∧
  s' = s with adj_ls := s'.adj_ls ∧
  set cli' = set (cli++ls) ∧
  is_clique cli' s'.adj_ls ∧
  is_subgraph s.adj_ls s'.adj_ls
Proof
  Induct>>rw[extend_clique_def]>>fs msimps
  >-
    simp[ra_state_component_equality,is_subgraph_def]
  >-
    (first_x_assum drule>> disch_then drule>> simp[]>> strip_tac>>
    fs[EXTENSION]>>
    metis_tac[])
  >>
    drule list_insert_edge_succeeds>>
    disch_then drule>> disch_then drule>> strip_tac>> fs[]>>
    first_x_assum(qspecl_then [`h::cli`,`s'`] mp_tac)>>
    qpat_x_assum`s' = _` SUBST_ALL_TAC>>
    impl_tac>-
      (fs[is_clique_def]>>
      metis_tac[])>>
    fs[]>> strip_tac>>
    fs[]>>
    CONJ_TAC>-
      (simp[EXTENSION]>>metis_tac[])>>
    fs[is_subgraph_def]
QED

(* The col needed to get colouring satisfactory can be generated
   from the node tags
   The correctness should be a consequence of no_clash *)
Definition colouring_satisfactory_def:
  colouring_satisfactory col adjls =
  ∀x. x < LENGTH adjls ⇒
   (∀y. y < LENGTH adjls ∧ MEM y (EL x adjls) ⇒
   col x = col y ==> x = y)
End

(*TODO: this is in word_allocProof*)
Theorem INJ_less[local]:
  ∀f s' t s.
  INJ f s' t ∧ s ⊆ s'
  ⇒
  INJ f s t
Proof
  metis_tac[INJ_DEF,SUBSET_DEF]
QED

Theorem check_partial_col_success:
    ∀ls live flive col.
  domain flive = IMAGE col (domain live) ∧
  INJ col (set ls ∪ domain live) UNIV
  ⇒
  ∃livein flivein.
  check_partial_col col ls live flive = SOME (livein,flivein) ∧
  domain flivein = IMAGE col (domain livein)
Proof
  Induct>>fs[check_partial_col_def]>>rw[]>>
  TOP_CASE_TAC>>fs[]
  >-
    (`h ∉ domain live` by fs[domain_lookup]>>
    `lookup (col h) flive = NONE` by
      (
      (*TOO LONG*)
      CCONTR_TAC>>
      `∃s. lookup(col h) flive = SOME s` by
        (Cases_on`lookup (col h) flive`>>fs[]) >>
      last_x_assum kall_tac>>
      fs[EXTENSION,domain_lookup]>>
      first_x_assum(qspec_then`col h` mp_tac)>>
      rw[EQ_IMP_THM]>>
      Cases_on`h=x'`>>fs[]>>
      Cases_on`lookup x' live = SOME ()`>>fs[]>>
      FULL_SIMP_TAC bool_ss[INJ_DEF]>>
      first_x_assum(qspecl_then[`h`,`x'`] assume_tac)>>
      fs[domain_lookup]>>
      metis_tac[])>>
    fs[]>>
    first_x_assum(qspecl_then[`insert h () live`,`insert (col h) () flive`,`col`] mp_tac)>>
    impl_tac>-
      (fs[]>>match_mp_tac INJ_less>>
      HINT_EXISTS_TAC>>fs[SUBSET_DEF])>>
    rw[]>>fs[EXTENSION]>>
    metis_tac[])>>
  res_tac>>pop_assum mp_tac>>
  impl_tac>-
    (match_mp_tac INJ_less>>
    HINT_EXISTS_TAC>>fs[SUBSET_DEF])>>
  rw[]>>fs[EXTENSION]
QED

Theorem INJ_COMPOSE_IMAGE:
    ∀a b u.
  INJ f a b ∧
  INJ g (IMAGE f a) u ⇒
  INJ (g o f) a u
Proof
  rw[]>>
  match_mp_tac INJ_COMPOSE>>
  metis_tac[INJ_IMAGE]
QED

Theorem colouring_satisfactory_cliques:
    ∀ls g (f:num->num).
  ALL_DISTINCT ls ∧
  EVERY (λx. x < LENGTH g) ls ∧
  colouring_satisfactory f g ∧ is_clique ls g
  ⇒
  ALL_DISTINCT (MAP f ls)
Proof
  Induct>>fs[is_clique_def,colouring_satisfactory_def]>>
  rw[]
  >-
    (fs[MEM_MAP]>>rw[]>>
    first_x_assum(qspecl_then [`h`,`y`] assume_tac)>>rfs[]>>
    Cases_on`MEM y ls`>>Cases_on`h=y`>>fs[]>>
    fs[has_edge_def]>>
    metis_tac[])
  >>
    first_x_assum(qspecl_then [`g`,`f`] mp_tac)>>rev_full_simp_tac(srw_ss())[]
QED

Theorem domain_eq_IMAGE[local]:
  domain s = IMAGE FST (set(toAList s))
Proof
  fs[EXTENSION,EXISTS_PROD]>>
  fs[MEM_toAList,domain_lookup]
QED

Theorem is_clique_FILTER[local]:
  ∀ls.
  is_clique ls G ⇒
  is_clique (FILTER P ls) G
Proof
  Induct>>fs[is_clique_def]>>
  strip_tac>>
  cases_on`P h`>>
  fs[MEM_FILTER]>>
  metis_tac[]
QED

Theorem is_clique_subgraph[local]:
  is_clique ls s ∧
  is_subgraph s s' ⇒
  is_clique ls s'
Proof
  fs[is_clique_def,is_subgraph_def]
QED

Theorem domain_numset_list_delete:
    ∀l live.
  domain (numset_list_delete l live) =
  domain live DIFF set l
Proof
  Induct>>fs[numset_list_delete_def]>>rw[]>>
  fs[EXTENSION]>>
  metis_tac[]
QED

(* The success theorem is separated here *)
Theorem mk_graph_succeeds:
    ∀ct ta liveout s.
  good_ra_state s ∧
  (∀x. in_clash_tree ct x ⇒ ta x < s.dim) ∧
  INJ ta ({x | in_clash_tree ct x}) (count (LENGTH s.adj_ls)) ∧
  (is_clique liveout s.adj_ls) ∧
  ALL_DISTINCT liveout ∧
  (EVERY (λy.y < s.dim) liveout) ⇒
  ∃livein s'. mk_graph ta ct liveout s = (M_success livein, s') ∧
  good_ra_state s' ∧
  is_clique livein s'.adj_ls ∧
  s' = s with adj_ls := s'.adj_ls ∧
  (EVERY (λy.y < s.dim) livein) ∧
  ALL_DISTINCT livein ∧
  set livein SUBSET set liveout ∪ IMAGE ta {x | in_clash_tree ct x} ∧
  is_subgraph s.adj_ls s'.adj_ls
Proof
  Induct>>
  rw[in_clash_tree_def,mk_graph_def]>>fs msimps
  >-
    (drule extend_clique_succeeds>>
    disch_then drule>>simp[]>>
    disch_then(qspec_then`MAP ta l` mp_tac)>>
    impl_tac>-
      simp[EVERY_MAP,EVERY_MEM]>>
    rw[]>>
    simp[]>>
    qpat_x_assum`s' = _` SUBST_ALL_TAC>>fs[EVERY_MEM,MEM_MAP]>>
    qmatch_goalsub_abbrev_tac`extend_clique x xs _`>>
    drule extend_clique_succeeds>>
    disch_then (qspecl_then [`x`,`xs`] mp_tac)>>
    impl_keep_tac>-
      (unabbrev_all_tac>>simp[is_clique_FILTER]>>
      simp[EVERY_MAP,EVERY_MEM,FILTER_ALL_DISTINCT,MEM_FILTER]>>
      fs[MEM_MAP]>>
      metis_tac[])>>
    rw[]>>
    simp[]>>
    unabbrev_all_tac>>
    fs[EVERY_MEM,SUBSET_DEF,EXTENSION,MEM_FILTER,MEM_MAP]>>
    metis_tac[is_subgraph_trans])
  >-
    (drule clique_insert_edge_succeeds>>
    qmatch_goalsub_abbrev_tac`_ ls  s'`>>
    disch_then (qspec_then`ls` mp_tac)>>
    impl_keep_tac>-
      (simp[Abbr`ls`,EVERY_MEM,Once MEM_MAP,toAList_domain]>>
      metis_tac[])>>
    strip_tac>>simp[Abbr`ls`]>>
    CONJ_TAC>-(
      match_mp_tac ALL_DISTINCT_MAP_INJ>>fs[ALL_DISTINCT_MAP_FST_toAList,toAList_domain]>>
      FULL_SIMP_TAC std_ss [INJ_DEF])>>
    fs[Once LIST_TO_SET_MAP,SUBSET_DEF,toAList_domain])
  >-
    (last_x_assum drule>>
    disch_then(qspecl_then[`ta`,`liveout`] mp_tac)>>simp[]>>
    impl_tac>-
      (match_mp_tac INJ_less>> asm_exists_tac>>fs[SUBSET_DEF])>>
    strip_tac>>simp[]>>
    last_x_assum drule>>
    disch_then(qspecl_then[`ta`,`liveout`] mp_tac)>>simp[]>>
    qpat_x_assum`s' = _` SUBST_ALL_TAC>>fs[]>>
    impl_tac>- (
      reverse(rw[])>- metis_tac[is_clique_subgraph]>>
      fs[good_ra_state_def]>>rfs[]>>
      match_mp_tac INJ_less>> asm_exists_tac>>
      fs[SUBSET_DEF])>>
    strip_tac>>simp[]>>
    qpat_x_assum`s'' = _` SUBST_ALL_TAC>>
    Cases_on`o'`>>simp[]
    >-
      (drule extend_clique_succeeds>>
      disch_then(qspecl_then[`livein`,`livein'`] mp_tac)>>simp[]>>
      simp[]>>strip_tac>>
      simp[]>>
      fs[EVERY_MEM,SUBSET_DEF,EXTENSION,MEM_FILTER,MEM_MAP]>>
      metis_tac[is_subgraph_trans])
    >>
      drule clique_insert_edge_succeeds>>
      qmatch_goalsub_abbrev_tac`clique_insert_edge ls _`>>
      disch_then(qspec_then`ls` mp_tac)>>
      impl_keep_tac>-
        (fs[Abbr`ls`,EVERY_MEM,Once MEM_MAP,toAList_domain]>>
        metis_tac[])>>
      strip_tac>>fs[Abbr`ls`]>>
      rw[]
      >-
        (match_mp_tac ALL_DISTINCT_MAP_INJ>>fs[ALL_DISTINCT_MAP_FST_toAList,toAList_domain]>>
        FULL_SIMP_TAC std_ss [INJ_DEF]>>
        rw[])
      >-
        (fs[Once LIST_TO_SET_MAP,SUBSET_DEF,toAList_domain]>>
        metis_tac[])
      >>
      metis_tac[is_subgraph_trans])
  >>
    first_x_assum drule>>
    simp[Once CONJ_COMM,GSYM CONJ_ASSOC]>>
    disch_then(qspecl_then[`ta`,`liveout`] mp_tac)>>
    simp[]>>
    impl_tac>-
      (match_mp_tac INJ_less>>asm_exists_tac>>fs[SUBSET_DEF])>>
    rw[]>>simp[]>>
    first_x_assum drule>>
    simp[Once CONJ_COMM,GSYM CONJ_ASSOC]>>
    disch_then(qspecl_then[`ta`,`livein`] mp_tac)>>
    simp[]>>
    impl_tac>-
      (qpat_x_assum`s'=_` SUBST_ALL_TAC>>
      fs[good_ra_state_def]>>rfs[]>>
      match_mp_tac INJ_less>>asm_exists_tac>>fs[SUBSET_DEF])>>
    strip_tac>>fs[]>>
    qpat_x_assum`s' = _` SUBST_ALL_TAC>>fs[]>>
    CONJ_TAC>-
      (fs[SUBSET_DEF]>>metis_tac[])>>
    metis_tac[is_subgraph_trans]
QED

Theorem colouring_satisfactory_subgraph:
    colouring_satisfactory f h ∧
  is_subgraph g h ⇒
  colouring_satisfactory f g
Proof
  fs[colouring_satisfactory_def,is_subgraph_def]>>rw[]>>
  fs[has_edge_def]>>
  metis_tac[]
QED

Theorem ALL_DISTINCT_set_INJ[local]:
  ∀ls col.
  ALL_DISTINCT (MAP col ls) ⇒
  INJ col (set ls) UNIV
Proof
  Induct>>fs[INJ_DEF]>>rw[]>>
  fs[MEM_MAP]>>
  metis_tac[]
QED

Theorem IMAGE_DIFF[local]:
  INJ f (s ∪ t) UNIV ⇒
  IMAGE f (s DIFF t) =
  (IMAGE f s DIFF IMAGE f t)
Proof
  rw[EXTENSION,INJ_DEF]>>
  metis_tac[]
QED

Theorem set_FILTER[local]:
  set (FILTER P live) =
  set live DIFF (λx. ¬P x)
Proof
  rw[EXTENSION,MEM_FILTER]>>
  metis_tac[]
QED

Theorem MEM_MAP_IMAGE[local]:
  (λx. MEM x (MAP f l)) = IMAGE f (set l)
Proof
  rw[EXTENSION,MEM_MAP]
QED

Theorem domain_difference[local]:
  domain(difference s t) = domain s DIFF domain t
Proof
  fs[EXTENSION,domain_lookup,lookup_difference]>>
  rw[EQ_IMP_THM]>>fs[]>>
  metis_tac[option_nchotomy]
QED

Theorem UNION_DIFF_3[local]:
  s DIFF t ∪ t = s ∪ t
Proof
  rw[EXTENSION]>>
 metis_tac[]
QED

Theorem check_partial_col_domain:
    ∀ls f live flive v.
  check_partial_col f ls live flive = SOME v ⇒
  domain (FST v) = set ls ∪ domain live
Proof
  Induct>>fs[check_partial_col_def]>>rw[]>>EVERY_CASE_TAC>>fs[]>>
  first_x_assum drule>>
  fs[EXTENSION]>>
  metis_tac[domain_lookup]
QED

Theorem check_clash_tree_domain:
    ∀ct f live flive live' flive'.
  check_clash_tree f ct live flive = SOME (live',flive') ⇒
  domain live' ⊆ domain live ∪ {x | in_clash_tree ct x}
Proof
  Induct>>fs[check_clash_tree_def,in_clash_tree_def]>>
  rw[]>>fs[case_eq_thms,FORALL_PROD,check_col_def]>>
  rw[]>>imp_res_tac check_partial_col_domain>>
  fs[SUBSET_DEF,domain_numset_list_delete,toAList_domain,domain_difference]>>
  metis_tac[]
QED

(* the correctness theorem for mk_graph *)
Theorem mk_graph_check_clash_tree:
    ∀ct ta livelist s livelist' s' col live flive.
  mk_graph ta ct livelist s = (M_success livelist',s') ∧
  colouring_satisfactory col s'.adj_ls ∧
  INJ ta ({x | in_clash_tree ct x} ∪ domain live) (count (LENGTH s.adj_ls)) ∧
  IMAGE ta (domain live) = set livelist ∧
  ALL_DISTINCT livelist ∧
  EVERY (λy.y < s.dim) livelist ∧
  is_clique livelist s.adj_ls ∧
  good_ra_state s ∧
  domain flive = IMAGE (col o ta) (domain live) ==>
  ∃livein flivein.
  check_clash_tree (col o ta) ct live flive = SOME (livein,flivein) ∧
  IMAGE ta (domain livein) = set livelist' ∧
  domain flivein = IMAGE (col o ta) (domain livein)
Proof
  Induct>>rw[mk_graph_def,check_clash_tree_def]>>fs msimps>>
  fs[case_eq_thms,in_clash_tree_def]>>rw[]
  >- (
    drule extend_clique_succeeds>> disch_then drule>>
    disch_then(qspec_then`MAP ta l` mp_tac)>>
    simp[AND_IMP_INTRO]>>
    impl_tac>- (
      fs[EVERY_MEM,MEM_MAP,good_ra_state_def]>>
      FULL_SIMP_TAC std_ss [INJ_DEF,IN_COUNT,EXTENSION,IN_IMAGE]>>
      rw[]>>
      last_x_assum match_mp_tac>>simp[])>>
    rw[]>>
    drule extend_clique_succeeds>>
    qmatch_asmsub_abbrev_tac`extend_clique ls cli _`>>
    disch_then (qspecl_then[`ls`,`cli`] mp_tac)>>
    impl_tac>-(
      unabbrev_all_tac>>fs[good_ra_state_def]>>rw[]
      >-
        metis_tac[is_clique_FILTER]
      >-
        (fs[INJ_DEF,EVERY_MEM]>>
        fs[ra_state_component_equality]>>
        metis_tac[MEM_MAP])
      >-
        fs[FILTER_ALL_DISTINCT]
      >>
        fs[EVERY_MEM,EXTENSION,MEM_FILTER,MEM_MAP]>>
        fs[ra_state_component_equality]>>
        metis_tac[])>>
    rw[]>>fs[]>>
    drule check_partial_col_success>>
    disch_then(qspec_then `l` mp_tac)>>
    impl_keep_tac>-(
      match_mp_tac INJ_COMPOSE_IMAGE>>
      qexists_tac`count (LENGTH s.adj_ls)`>>
      CONJ_TAC>-
        (match_mp_tac INJ_less>>asm_exists_tac>>fs[SUBSET_DEF])>>
      fs[IMAGE_UNION,LIST_TO_SET_MAP]>>
      simp[Once UNION_COMM]>>
      qpat_assum`set live' = _`(SUBST1_TAC o SYM)>>
      match_mp_tac ALL_DISTINCT_set_INJ>>
      match_mp_tac colouring_satisfactory_cliques>>
      fs[]>>
      HINT_EXISTS_TAC>>fs[good_ra_state_def]>>rfs[]>>
      fs[EXTENSION,EVERY_MEM]>>
      CONJ_TAC>-
        (fs[ra_state_component_equality]>>
        FULL_SIMP_TAC std_ss [INJ_DEF]>>
        rw[]>-metis_tac[IN_UNION,EXTENSION]>>
        fs[IN_COUNT])>>
      metis_tac[is_clique_subgraph])>>
    rw[]>>simp[]>>
    qmatch_goalsub_abbrev_tac`_ _ a b c`>>
    qspecl_then [`a`,`b`,`c`,`col o ta`] mp_tac check_partial_col_success>>
    unabbrev_all_tac>>
    fs[domain_numset_list_delete]>>
    impl_keep_tac >-
      (rw[LIST_TO_SET_MAP] >-(
        match_mp_tac (GSYM IMAGE_DIFF)>>
        metis_tac[UNION_COMM])>>
      match_mp_tac INJ_COMPOSE_IMAGE>>
      qexists_tac`count (LENGTH s.adj_ls)`>>
      CONJ_TAC>-
        (match_mp_tac INJ_less>>asm_exists_tac>>fs[SUBSET_DEF])>>
      fs[set_FILTER,MEM_MAP_IMAGE]>>
      qmatch_goalsub_abbrev_tac`_ _ ss _`>>
      `ss = set livelist'` by
        (unabbrev_all_tac>>fs[]>>
        qpat_x_assum`_ = set livelist` sym_sub_tac>>
        fs[LIST_TO_SET_MAP]>>
        simp[DIFF_SAME_UNION,UNION_COMM]>>
        AP_TERM_TAC>>
        match_mp_tac IMAGE_DIFF>>
        match_mp_tac INJ_SUBSET >> asm_exists_tac>> simp[SUBSET_DEF])>>
      pop_assum SUBST1_TAC>>
      match_mp_tac ALL_DISTINCT_set_INJ>>
      match_mp_tac colouring_satisfactory_cliques>>fs[]>>
      HINT_EXISTS_TAC>>fs[good_ra_state_def]>>rfs[]>>
      fs[EXTENSION,EVERY_MEM,IN_COUNT]>>
      fs[ra_state_component_equality,MEM_MAP]>>
      FULL_SIMP_TAC std_ss [INJ_DEF,IN_COUNT]>>
      strip_tac>> strip_tac
      >- metis_tac[]
      >- metis_tac[] >>
      simp[])>>
    rw[]>>
    simp[set_FILTER]>>
    imp_res_tac check_partial_col_domain>>fs[]>>
    simp[MEM_MAP_IMAGE,LIST_TO_SET_MAP,DIFF_SAME_UNION,UNION_COMM]>>
    AP_TERM_TAC>>
    qpat_x_assum`_ = set livelist` sym_sub_tac>>
    fs[domain_numset_list_delete]>>
    match_mp_tac IMAGE_DIFF>>
    match_mp_tac INJ_SUBSET>>
    asm_exists_tac>>fs[SUBSET_DEF])
  >- (
    fs[check_col_def]>>
    fs[LIST_TO_SET_MAP]>>
    CONJ_TAC>-
      (simp[GSYM MAP_MAP_o]>>
      qpat_abbrev_tac`tas = MAP ta _`>>
      match_mp_tac colouring_satisfactory_cliques>>
      qexists_tac`s''.adj_ls`>>fs[]>>
      drule clique_insert_edge_succeeds>>
      disch_then (qspec_then`tas` mp_tac)>>
      impl_keep_tac>- (
        unabbrev_all_tac>>
        rw[EVERY_MEM]>>
        fs[Once MEM_MAP,toAList_domain]>>
        FULL_SIMP_TAC std_ss [good_ra_state_def]>>
        FULL_SIMP_TAC std_ss [MEM_MAP,INJ_DEF,AND_IMP_INTRO,IN_COUNT]>>
        first_x_assum match_mp_tac>>
        metis_tac[IN_UNION])>>
      strip_tac>>rfs[]>>
      rw[]>>
      fs[good_ra_state_def]>>
      qpat_x_assum`s'' = _` SUBST_ALL_TAC>>
      fs[Abbr`tas`]>>
      match_mp_tac ALL_DISTINCT_MAP_INJ>>
      fs[ALL_DISTINCT_MAP_FST_toAList,toAList_domain]>>
      rw[]>>
      FULL_SIMP_TAC std_ss [INJ_DEF]>>
      first_x_assum(qspecl_then[`x`,`y`] mp_tac)>>
      simp[])>>
    simp[GSYM domain_eq_IMAGE]>>
    simp[domain_fromAList,EXTENSION,MEM_MAP,EXISTS_PROD,MEM_toAList]>>
    simp[PULL_EXISTS,domain_lookup])
  >- (
    drule mk_graph_succeeds>>
    disch_then(qspecl_then[`ct`,`ta`,`livelist`] mp_tac)>>
    impl_tac>- (
      simp[]>>
      ntac 2 (last_x_assum kall_tac)>>
      CONJ_TAC>-
        fs[INJ_DEF,EVERY_MEM,EXTENSION,good_ra_state_def]>>
      match_mp_tac INJ_less>> asm_exists_tac>> simp[SUBSET_DEF])>>
    strip_tac>>fs[]>>rw[]>>
    drule mk_graph_succeeds>>
    disch_then(qspecl_then[`ct'`,`ta`,`livelist`] mp_tac)>>
    impl_tac>- (
      ntac 2 (last_x_assum kall_tac)>>fs[good_ra_state_def]>>
      qpat_x_assum`s''=_` SUBST_ALL_TAC>>fs[]>>
      CONJ_TAC>- fs[INJ_DEF,EVERY_MEM,EXTENSION]>>
      CONJ_TAC>-
        (match_mp_tac INJ_less >> asm_exists_tac>>fs[SUBSET_DEF])>>
      metis_tac[is_clique_subgraph])>>
    strip_tac>>fs[]>>rw[]>>
    Cases_on`o'`>>fs[]
    >-(
      drule extend_clique_succeeds>>
      disch_then(qspecl_then[`livein`,`livein'`] mp_tac)>>fs[AND_IMP_INTRO]>>
      impl_tac>-
        (fs[ra_state_component_equality]>>rfs[])>>
      strip_tac>>
      fs[]>>rw[]>>
      last_x_assum drule>>simp[]>>
      disch_then(qspecl_then[`col`,`live`,`flive`] mp_tac)>>
      impl_keep_tac>-(
        rw[]
        >-
          metis_tac[colouring_satisfactory_subgraph]
        >>
          match_mp_tac INJ_less>>
          asm_exists_tac>>fs[SUBSET_DEF])>>
      strip_tac>>fs[]>>
      last_x_assum drule>>simp[]>>
      disch_then(qspecl_then[`col`,`live`,`flive`] mp_tac)>>
      impl_keep_tac>-(
        rw[]
        >- metis_tac[colouring_satisfactory_subgraph]
        >-
          (match_mp_tac INJ_less>>
          fs[good_ra_state_def]>>
          qpat_x_assum`s''=_` SUBST_ALL_TAC>>fs[]>>
          asm_exists_tac>>fs[SUBSET_DEF])
        >-
          fs[ra_state_component_equality]>>
        metis_tac[is_clique_subgraph])>>
      strip_tac>>simp[]>>
      imp_res_tac check_clash_tree_domain>>fs[]>>
      qmatch_goalsub_abbrev_tac`_ _ a b c`>>
      qspecl_then [`a`,`b`,`c`,`col o ta`] mp_tac check_partial_col_success>>
      impl_tac>- (
        unabbrev_all_tac>>
        fs[]>>match_mp_tac INJ_COMPOSE_IMAGE>>
        simp[LIST_TO_SET_MAP]>>
        simp[GSYM domain_eq_IMAGE]>>
        qpat_x_assum`_=set livein` sym_sub_tac>>
        SIMP_TAC std_ss [Once (GSYM IMAGE_UNION),domain_difference]>>
        SIMP_TAC std_ss [UNION_DIFF_3]>>
        qexists_tac`count (LENGTH s.adj_ls)`>>
        CONJ_TAC>-(
          match_mp_tac INJ_less>>
          last_assum (match_exists_tac o concl)>>
          fs[SUBSET_DEF]>>
          metis_tac[])>>
        simp[]>>
        qpat_assum`set cli' = _` (SUBST1_TAC o SYM)>>
        match_mp_tac ALL_DISTINCT_set_INJ>>
        match_mp_tac colouring_satisfactory_cliques>>fs[]>>
        qexists_tac`s'.adj_ls`>>simp[]>>
        fs[EXTENSION,EVERY_MEM,IN_COUNT]>>
        fs[ra_state_component_equality,MEM_MAP]>>
        strip_tac>> strip_tac
        >-
          (first_x_assum drule>>
          fs[good_ra_state_def])
        >>
        qpat_x_assum`INJ ta _ _` kall_tac>>
        qpat_x_assum`INJ ta _ _` mp_tac>>
        fs[good_ra_state_def]>>
        qmatch_goalsub_abbrev_tac`INJ ta ss _`>>
        `x' ∈ ss` by
          (fs[Abbr`ss`,SUBSET_DEF]>>
          metis_tac[])>>
        pop_assum mp_tac>>
        rpt (pop_assum kall_tac)>> simp[INJ_DEF,IN_COUNT])>>
      strip_tac>>
      unabbrev_all_tac>>simp[]>>
      imp_res_tac check_partial_col_domain>>fs[]>>
      qmatch_goalsub_abbrev_tac`set (MAP FST ls)`>>
      `set (MAP FST ls) = domain livein''' DIFF domain livein''` by
        fs[Abbr`ls`,EXTENSION,toAList_domain,domain_difference]>>
      fs[]>>rw[]>>
      fs[SUBSET_DEF,EXTENSION]>>
      metis_tac[])
    >>
      drule clique_insert_edge_succeeds>>
      disch_then(qspec_then`MAP ta (MAP FST (toAList x))` mp_tac)>>
      impl_tac>-
        (simp[Once EVERY_MAP,EVERY_MEM,toAList_domain]>>
        fs[ra_state_component_equality]>>
        FULL_SIMP_TAC std_ss [INJ_DEF,IN_COUNT,good_ra_state_def]>>
        ntac 2 strip_tac>>last_x_assum match_mp_tac>>
        simp[])>>
      strip_tac>>fs[]>>
      last_x_assum drule>>simp[]>>
      disch_then(qspecl_then[`col`,`live`,`flive`] mp_tac)>>
      impl_keep_tac>-(
        rw[]
        >-
          metis_tac[colouring_satisfactory_subgraph]
        >>
          match_mp_tac INJ_less>>
          asm_exists_tac>>fs[SUBSET_DEF])>>
      strip_tac>>fs[]>>
      imp_res_tac check_clash_tree_domain>>
      last_x_assum drule>>simp[]>>
      disch_then(qspecl_then[`col`,`live`,`flive`] mp_tac)>>
      impl_keep_tac>-(
        rw[]
        >- metis_tac[colouring_satisfactory_subgraph]
        >-
          (match_mp_tac INJ_less>>
          fs[good_ra_state_def]>>
          qpat_x_assum`s''=_` SUBST_ALL_TAC>>fs[]>>
          asm_exists_tac>>fs[SUBSET_DEF])
        >-
          fs[ra_state_component_equality]>>
        metis_tac[is_clique_subgraph])>>
      strip_tac>>simp[]>>
      imp_res_tac check_clash_tree_domain>>
      simp[check_col_def]>>
      fs[LIST_TO_SET_MAP]>>
      CONJ_TAC>-
        (simp[GSYM MAP_MAP_o]>>
        match_mp_tac colouring_satisfactory_cliques>>
        rw[]>>
        qexists_tac`s'.adj_ls`>>fs[]>>
        CONJ_TAC>-
          (fs[good_ra_state_def]>>
          match_mp_tac ALL_DISTINCT_MAP_INJ>>
          fs[ALL_DISTINCT_MAP_FST_toAList,toAList_domain]>>
          rw[]>>
          ntac 3 (pop_assum mp_tac)>>
          ntac 30 (pop_assum kall_tac)>>
          FULL_SIMP_TAC std_ss [INJ_DEF,AND_IMP_INTRO]>>
          strip_tac>>
          first_x_assum(qspecl_then[`x'`,`y`] match_mp_tac)>>
          simp[])>>
        fs[Once EVERY_MAP,EVERY_MEM,toAList_domain,ra_state_component_equality,good_ra_state_def]>>
        rw[]>>
        FULL_SIMP_TAC std_ss [INJ_DEF,IN_COUNT]>>
        last_x_assum match_mp_tac>>
        simp[])>>
      rw[]
      >-
        (simp[Once LIST_TO_SET_MAP]>>AP_TERM_TAC>>
        metis_tac[EXTENSION,toAList_domain])
      >>
        simp[EXTENSION,domain_fromAList,MEM_MAP,EXISTS_PROD,MEM_toAList]>>
        simp[domain_lookup])
  >>
    drule mk_graph_succeeds>>
    disch_then(qspecl_then[`ct'`,`ta`,`livelist`] mp_tac)>>
    impl_tac>- (
      ntac 2 (last_x_assum kall_tac)>> simp[]>>
      CONJ_TAC>-
        fs[INJ_DEF,EVERY_MEM,EXTENSION,good_ra_state_def]>>
      match_mp_tac INJ_less>>asm_exists_tac>>fs[SUBSET_DEF])>>
    strip_tac>>fs[]>>rw[]>>
    drule mk_graph_succeeds>>
    disch_then(qspecl_then[`ct`,`ta`,`live'`] mp_tac)>>
    impl_tac>- (
      ntac 2 (last_x_assum kall_tac)>>
      fs[good_ra_state_def]>>
      qpat_x_assum`s''=_` SUBST_ALL_TAC>>fs[]>>
      CONJ_TAC>-
        (fs[INJ_DEF,EVERY_MEM,EXTENSION,good_ra_state_def]>>
        metis_tac[is_clique_subgraph])>>
      match_mp_tac INJ_less>>asm_exists_tac>>fs[SUBSET_DEF])>>
    strip_tac>>fs[]>>rw[]>>
    first_x_assum drule>>
    disch_then(qspecl_then[`col`,`live`,`flive`] mp_tac)>>
    impl_keep_tac>-(
      rw[]
      >-
        metis_tac[colouring_satisfactory_subgraph]
      >>
        match_mp_tac INJ_less>>
        asm_exists_tac>>fs[SUBSET_DEF])>>
    strip_tac>>fs[]>>
    imp_res_tac check_clash_tree_domain>>
    last_x_assum drule>>simp[]>>
    disch_then(qspecl_then[`col`,`livein'`,`flivein`] mp_tac)>>
    impl_keep_tac>-(
      simp[]>>
      rw[]
      >-
        (fs[good_ra_state_def]>>rfs[]>>
        match_mp_tac INJ_less>>
        qpat_x_assum`s''=_` SUBST_ALL_TAC>>fs[]>>
        last_assum (match_exists_tac o concl)>> fs[SUBSET_DEF]>>
        metis_tac[])
      >>
        fs[EVERY_MEM,SUBSET_DEF,good_ra_state_def]>>
        qpat_x_assum`s''=_` SUBST_ALL_TAC>>fs[])>>
    strip_tac>>fs[SUBSET_DEF]>>
    metis_tac[]
QED

(* This precise characterization is needed to show that the forced edges
   correctly force any two to be distinct *)
Theorem extend_graph_succeeds:
    ∀forced:(num,num)alist f s.
  good_ra_state s ∧
  EVERY (λx,y.f x < s.dim ∧ f y < s.dim) forced ==>
  ∃s'.
    extend_graph f forced s = (M_success (),s') ∧
    good_ra_state s' ∧
    s' = s with adj_ls := s'.adj_ls ∧
    ∀a b.
    (has_edge s'.adj_ls a b ⇔
    (∃x y. f x = a ∧ f y = b ∧ MEM (y,x) forced) ∨
    (∃x y. f x = a ∧ f y = b ∧ MEM (x,y) forced) ∨ (has_edge s.adj_ls a b))
Proof
  Induct>>fs[extend_graph_def]>>fs msimps
  >>
    Cases>>fs[extend_graph_def]>>rw[]>>fs msimps>>
    drule (GEN_ALL insert_edge_succeeds)>>
    disch_then (qspecl_then [`f r`,`f q`] assume_tac)>>rfs[]>>
    simp[]>>
    first_x_assum (qspecl_then [`f`,`s'`] assume_tac)>>rfs[]>>
    fs[ra_state_component_equality]>>rfs[]>>
    fs[good_ra_state_def]>>
    metis_tac[]
QED

(* Again, this characterization is only needed for the conventions,
   but not for the correctness theorem *)
Theorem mk_tags_st_ex_FOREACH_lem[local]:
  ∀ls s fa.
  good_ra_state s ∧
  EVERY (\v. v < s.dim) ls ⇒
  ∃s'.
    st_ex_FOREACH ls
       (λi.
       if fa i MOD 4 = 1 then
        (case lookup (fa i) fs of NONE => update_node_tag i Atemp
        | SOME () => update_node_tag i Stemp)
       else if fa i MOD 4 = 3 then update_node_tag i Stemp
       else update_node_tag i (Fixed (fa i DIV 2))) s = (M_success (),s') ∧
    good_ra_state s' ∧
    s' = s with node_tag := s'.node_tag ∧
    (∀x.
    x < s.dim ⇒
    if MEM x ls then
      (if is_phy_var (fa x) then EL x s'.node_tag = Fixed ((fa x) DIV 2)
      else if is_stack_var (fa x) then EL x s'.node_tag = Stemp
      else EL x s'.node_tag = Atemp ∨ EL x s'.node_tag = Stemp)
    else
       EL x s'.node_tag = EL x s.node_tag)
Proof
  Induct>>fs[st_ex_FOREACH_def]>>fs msimps>>
  rw[]>>
  TRY(rename1`lookup (fa h) fs`>>Cases_on`lookup (fa h) fs`>> gvs[])>>
  (reverse IF_CASES_TAC >- fs[good_ra_state_def])>>
  simp[]>>
  qmatch_goalsub_abbrev_tac`st_ex_FOREACH _ _ ss` >>
  first_x_assum(qspecl_then [`ss`,`fa`] mp_tac)>>
  (impl_tac>-
    fs[Abbr`ss`,good_ra_state_def])>>
  rw[]>> fs[Abbr`ss`]>>
  ntac 2 strip_tac>>
  first_x_assum drule>>
  IF_CASES_TAC>> simp[]>>
  rw[EL_LUPDATE]
  >-
    (`is_alloc_var (fa h)` by fs[is_alloc_var_def]>>
    rw[]>>fs[Once convention_partitions])
  >-
    (`is_alloc_var (fa h)` by fs[is_alloc_var_def]>>
    rw[]>>fs[Once convention_partitions])
  >-
    (`is_alloc_var (fa h)` by fs[is_alloc_var_def]>>
    rw[]>>fs[Once convention_partitions])
  >-
    (`is_stack_var (fa h)` by fs[is_stack_var_def]>>
    rw[]>>fs[Once convention_partitions])
  >-
    (`¬is_alloc_var (fa h) ∧ ¬ is_stack_var (fa h)` by fs[is_stack_var_def,is_alloc_var_def]>>
    metis_tac[convention_partitions])
QED

Theorem mk_tags_succeeds:
  good_ra_state s ∧
  n = s.dim ⇒
  ∃s'.
    mk_tags n fs fa s = (M_success (),s') ∧
    good_ra_state s' ∧
    s' = s with node_tag := s'.node_tag ∧
    ∀x y.
    x < n ∧ y = fa x ⇒
    if is_phy_var y then EL x s'.node_tag = Fixed (y DIV 2)
    else if is_stack_var y then EL x s'.node_tag = Stemp
    else EL x s'.node_tag = Atemp ∨ EL x s'.node_tag = Stemp
Proof
  rw[mk_tags_def]>>fs msimps>>
  drule mk_tags_st_ex_FOREACH_lem>>
  qpat_abbrev_tac`ls = GENLIST _ _`>>
  disch_then(qspecl_then[`fs`,`ls`,`fa`] mp_tac)>>impl_tac>>
  unabbrev_all_tac>>fs[EVERY_GENLIST]>>rw[]>>simp[]>>
  fs[MEM_GENLIST]
QED

(* copied from word-to-stack proof*)
Theorem TWOxDIV2:
   2 * x DIV 2 = x
Proof
  ONCE_REWRITE_TAC[MULT_COMM]
  \\ simp[MULT_DIV]
QED

Theorem extract_color_st_ex_MAP_lem[local]:
  ∀ls s.
  EVERY (λ(k,v). v < LENGTH s.node_tag) ls ⇒
  st_ex_MAP (λ(k,v). do t <- node_tag_sub v; return (k,extract_tag t) od) ls s =
  (M_success(MAP (λ(k,v). (k,extract_tag (EL v s.node_tag))) ls),s)
Proof
  Induct>>fs[st_ex_MAP_def]>>fs msimps>>rw[]>>
  Cases_on`h`>>fs[]
QED

Theorem extract_color_succeeds:
    good_ra_state s ∧
  (∀x y. lookup x ta = SOME y ==> y < s.dim) /\
  wf ta ==>
  extract_color ta s =
  (M_success (map (λv. extract_tag (EL v s.node_tag)) ta ),s)
Proof
  rw[extract_color_def]>>
  simp[Once st_ex_bind_def,Once st_ex_return_def]>>
  simp[Once st_ex_bind_def]>>
  Q.ISPECL_THEN [`toAList ta`,`s`] mp_tac extract_color_st_ex_MAP_lem>>
  impl_tac>-
    (fs[EVERY_MEM,MEM_toAList,FORALL_PROD,good_ra_state_def]>>
    metis_tac[])>>
  rw[]>>simp msimps>>
  simp[GSYM map_fromAList]>>
  drule fromAList_toAList>>
  simp[]
QED

(* Here are the proofs about the "heuristic steps" *)

(* st_ex_PARTITION is similar to st_ex_MAP in that there ought to be
   some generic way to state the following lemmas
*)

(* is_not_coalesced succeeds and preserves state *)
Theorem is_not_coalesced_succeeds[local]:
  good_ra_state s ∧ n < s.dim ⇒
  ∃b. is_not_coalesced n s = (M_success b, s)
Proof
  rw[is_not_coalesced_def]>>simp msimps>>
  fs[good_ra_state_def]
QED

(* As an example, we don't bother fully characterizing
   st_ex_PARTITION, but merely that show it succeeds *)
Theorem st_ex_PARTITION_split_degree[local]:
  ∀atemps k lss lss' s.
  good_ra_state s ⇒
  ?ts fs. st_ex_PARTITION (split_degree s.dim k) atemps lss lss' s =
    (M_success (ts,fs),s) ∧
  EVERY (λx. MEM x (lss) ∨ MEM x atemps ) ts ∧
  EVERY (λx. MEM x (lss') ∨ MEM x atemps ) fs
Proof
  Induct_on`atemps`>>fs[st_ex_PARTITION_def,EXISTS_PROD]>>fs msimps>>
  fs[EVERY_MEM]>>
  rw[split_degree_def]>>rfs msimps>>
  every_case_tac>>
  fs[degrees_accessor,Marray_sub_def]>>
  fs msimps>>
  rfs[]>>fs[]>>
  imp_res_tac is_not_coalesced_succeeds>>fs[]>>
  first_x_assum drule>>
  fs[good_ra_state_def]>>
  rw[]>>rfs[]
  >-
    (first_x_assum(qspecl_then [`k`,`h::lss`,`lss'`] assume_tac)>>fs[]>>
    metis_tac[MEM])
  >-
    (first_x_assum(qspecl_then [`k`,`lss`,`h::lss'`] assume_tac)>>fs[]>>
    metis_tac[MEM])
  >-
    (first_x_assum(qspecl_then [`k`,`lss`,`h::lss'`] assume_tac)>>fs[]>>
    metis_tac[MEM])
  >>
    (first_x_assum(qspecl_then [`k`,`h::lss`,`lss'`] assume_tac)>>fs[]>>
    metis_tac[MEM])
QED

Theorem st_ex_PARTITION_move_related_sub[local]:
  ∀atemps lss lss' s.
  EVERY (λx. x < LENGTH s.move_related) atemps ⇒
  ?ts fs. st_ex_PARTITION move_related_sub atemps lss lss' s =
    (M_success (ts,fs),s) ∧
  EVERY (λx. MEM x lss ∨ MEM x atemps ) ts ∧
  EVERY (λx. MEM x lss' ∨ MEM x atemps ) fs
Proof
  Induct_on`atemps`>>fs[st_ex_PARTITION_def,EXISTS_PROD]>>fs msimps>>
  fs[EVERY_MEM]>>rw[]>>
  first_x_assum drule>>rw[]
  >-
    (first_x_assum(qspecl_then [`h::lss`,`lss'`] assume_tac)>>fs[]>>
    metis_tac[MEM])
  >-
    (first_x_assum(qspecl_then [`lss`,`h::lss'`] assume_tac)>>fs[]>>
    metis_tac[MEM])
QED

(* This is currently more general than necessary because it doesn't
   do any coalescing (yet) *)
Theorem dec_deg_success[local]:
  ∀ls s.
  EVERY (λv. v < s.dim) ls ∧
  good_ra_state s ⇒
  ∃d. st_ex_FOREACH ls dec_deg s = (M_success (),s with degrees :=d) ∧
  LENGTH d = LENGTH s.degrees
Proof
  Induct>>fs[st_ex_FOREACH_def]>>fs msimps >- fs[ra_state_component_equality]>>
  rw[dec_deg_def]>>fs msimps>>fs[degrees_accessor,Marray_sub_def]>>
  reverse IF_CASES_TAC>- fs[good_ra_state_def]>> simp[]>>
  qmatch_goalsub_abbrev_tac`st_ex_FOREACH _ _ ss`>>
  first_x_assum(qspec_then`ss` assume_tac)>>rfs[Abbr`ss`,good_ra_state_def]>>
  simp[ra_state_component_equality]
QED

Theorem dec_degree_success[local]:
  ∀ls s.
  good_ra_state s ⇒
  ∃d.
  st_ex_FOREACH ls dec_degree s = (M_success (),s with degrees :=d)∧
  LENGTH d = LENGTH s.degrees
Proof
  Induct>>fs[st_ex_FOREACH_def]>>fs msimps >- fs[ra_state_component_equality]>>
  rw[dec_degree_def]>>fs msimps>>
  fs[get_dim_def]>>
  reverse IF_CASES_TAC>>fs[]>>
  reverse IF_CASES_TAC>-fs[good_ra_state_def]>>
  fs[]>>
  `EVERY (\v. v < s.dim) (EL h s.adj_ls)` by
    fs[good_ra_state_def,EVERY_EL]>>
  drule dec_deg_success>>rw[]>>simp[]>>
  first_x_assum (qspec_then `s with degrees := d` assume_tac)>>
  rfs[good_ra_state_def]>>fs[]>>
  metis_tac[]
QED

Theorem MEM_smerge[local]:
  ∀xs ys.
  MEM x (smerge xs ys) ⇔
  MEM x xs ∨ MEM x ys
Proof
  ho_match_mp_tac smerge_ind>>rw[smerge_def]>>
  metis_tac[]
QED

Theorem revive_moves_success[local]:
  EVERY (λx. x < LENGTH s.adj_ls) ls ⇒
  ∃s'.
  revive_moves ls s = (M_success(),s') ∧
  s' = s with  <|
    avail_moves_wl:=s'.avail_moves_wl;
    unavail_moves_wl := s'.unavail_moves_wl |> ∧
  EVERY (λx. MEM x (s.avail_moves_wl ++ s.unavail_moves_wl)) s'.avail_moves_wl ∧
  EVERY (λx. MEM x (s.avail_moves_wl ++ s.unavail_moves_wl)) s'.unavail_moves_wl
Proof
  rw[revive_moves_def]>>fs msimps>>
  drule st_ex_MAP_adj_ls_sub>>rw[]>>
  fs get_eqns>> fs set_eqns>>
  pairarg_tac>>fs[]>>
  fs[EVERY_MEM,MEM_smerge]>>
  fs[PARTITION_DEF,sort_moves_def]>>
  pop_assum (assume_tac o GSYM)>>
  drule PART_MEM>>
  simp[]>>
  metis_tac[]
QED

Theorem unspill_success[local]:
  ∀k s.
  good_ra_state s ⇒
  ∃s' b.
  unspill k s = (M_success (),s') ∧
  good_ra_state s' ∧
  is_subgraph s.adj_ls s'.adj_ls ∧
  s.dim = s'.dim ∧
  s.node_tag = s'.node_tag
Proof
  rw[unspill_def]>> fs msimps>>
  simp get_eqns>>
  drule st_ex_PARTITION_split_degree>>
  disch_then(qspecl_then[`s.spill_wl`,`k`,`[]:num list`,`[]:num list`] assume_tac)>>
  fs[]>>
  simp[set_spill_wl_def,add_simp_wl_def]>>simp msimps>>
  `EVERY (λx. x < LENGTH s.adj_ls) ts` by
    fs[good_ra_state_def,EVERY_MEM]>>
  drule revive_moves_success>>rw[]>>simp[]>>
  `EVERY (λx. x < LENGTH s'.move_related) ts` by
    (
    qpat_x_assum`s'=_` SUBST_ALL_TAC>>
    rw[]>>
    fs[good_ra_state_def,EVERY_MEM])>>
  drule st_ex_PARTITION_move_related_sub>>
  disch_then(qspecl_then[`[]:num list`,`[]:num list`] assume_tac)>>
  rw[]>>
  simp all_eqns>>
  fs[ good_ra_state_def]>>qpat_x_assum`s' = _` SUBST_ALL_TAC >> rw[]>>
  fs[EVERY_MEM,is_subgraph_refl]>>
  metis_tac[]
QED

Theorem push_stack_success[local]:
  ∀ls s.
  EVERY (λx. x < s.dim) ls ∧
  good_ra_state s ⇒
  ∃d mr st.
  st_ex_FOREACH ls push_stack s = (M_success (),
    s with
    <| degrees:=d; move_related:=mr;stack:=st |>)∧
  LENGTH d = LENGTH s.degrees ∧
  LENGTH mr = LENGTH s.move_related
Proof
  Induct>>fs[st_ex_FOREACH_def]>>fs msimps
  >- fs[ra_state_component_equality]>>
  rw[push_stack_def]>>fs all_eqns>>
  fs[good_ra_state_def]>>
  qmatch_goalsub_abbrev_tac`st_ex_FOREACH _ _ s'`>>
  first_x_assum(qspec_then`s'` mp_tac)>>
  impl_tac>-
    fs[Abbr`s'`]>>
  rw[]>>
  simp[Abbr`s'`,ra_state_component_equality]
QED

Theorem do_simplify_success[local]:
  ∀s.
  good_ra_state s ⇒
  ∃s' b.
  do_simplify k s = (M_success b,s') ∧
  good_ra_state s' ∧
  is_subgraph s.adj_ls s'.adj_ls ∧
  s.dim = s'.dim ∧
  s.node_tag = s'.node_tag
Proof
  rw[do_simplify_def]>>fs msimps>>fs[get_simp_wl_def]>>
  rw[]>- fs[is_subgraph_refl]>>
  drule dec_degree_success>>
  disch_then(qspec_then`s.simp_wl` assume_tac)>>fs[]>>
  `EVERY (λx. x < (s with degrees:=d).dim) s.simp_wl` by
    fs[good_ra_state_def]>>
  drule push_stack_success>>fs[good_ra_state_def]>>
  rw[]>>simp all_eqns>>
  qmatch_goalsub_abbrev_tac`unspill k ss`>>
  qspecl_then [`k`,`ss`] assume_tac unspill_success >>
  rfs[Abbr`ss`,good_ra_state_def]
QED

(* This basically says nothing at the moment *)
Theorem st_ex_FILTER_is_not_coalesced[local]:
  ∀ls acc s.
  EVERY (λx. x < LENGTH s.coalesced) ls ∧
  EVERY (λx. x < LENGTH s.coalesced) acc ⇒
  ?ts fs. st_ex_FILTER is_not_coalesced ls acc s =
    (M_success ts,s) ∧
  EVERY (λx. x < LENGTH s.coalesced) ts
Proof
  Induct>>rw[]>>fs[st_ex_FILTER_def,is_not_coalesced_def]>>
  fs msimps>>
  fs[good_ra_state_def]>>fs[]>>
  IF_CASES_TAC>>fs[]>>
  first_x_assum match_mp_tac>>fs[]
QED

Theorem consistency_ok_success[local]:
  ∀x y s.
  good_ra_state s ∧
  x < s.dim ∧
  y < s.dim ⇒
  ∃b.
  consistency_ok x y s = (M_success b,s) ∧
  (b ⇒ x < s.dim ∧ y < s.dim)
Proof
  rw[]>>simp[Once consistency_ok_def]>>
  IF_CASES_TAC>>simp msimps>>simp get_eqns>>
  reverse IF_CASES_TAC
  >-
    fs[good_ra_state_def]>>
  fs[is_Fixed_def]>>fs msimps>>
  EVERY_CASE_TAC>>simp msimps>>
  fs[good_ra_state_def]
QED

Theorem st_ex_FILTER_consistency_ok[local]:
  ∀ls acc s.
  good_ra_state s ∧
  EVERY (λ(p:num,x,y). x < s.dim ∧ y < s.dim) ls
  ⇒
  ?ts. st_ex_FILTER (λ(_,x,y). consistency_ok x y) ls acc s =
    (M_success ts,s) ∧
  EVERY (λ(p,(x,y)). x < s.dim ∧ y < s.dim ∨ MEM (p,(x,y)) acc) ts
Proof
  Induct>>rw[]>>fs[st_ex_FILTER_def]>>
  fs msimps
  >-
    fs[EVERY_MEM,FORALL_PROD]>>
  Cases_on`h`>>Cases_on`r`>>
  simp[]>>
  drule consistency_ok_success>>
  disch_then(qspecl_then [`q'`,`r'`] mp_tac)>>
  impl_tac>-
    fs[]>>
  rw[]>>fs[]>>
  IF_CASES_TAC>>simp msimps>>simp get_eqns>>
  fs[is_Fixed_def]>>fs msimps>>
  first_x_assum(qspecl_then [`(q,q',r')::acc`,`s`] assume_tac)>>
  rfs[]>>
  fs[EVERY_MEM,FORALL_PROD]>>
  rw[]>>first_x_assum drule>>fs[]>>rw[]>>
  fs[]>>metis_tac[]
QED

(* do_coalesce *)
Theorem st_ex_FILTER_considered_var[local]:
  ∀ls acc s.
  EVERY (λx. x < LENGTH s.node_tag) ls ∧
  EVERY (λx. x < LENGTH s.node_tag) acc ⇒
  ?ts fs. st_ex_FILTER (considered_var k) ls acc s =
    (M_success ts,s) ∧
  EVERY (λx. x < LENGTH s.node_tag) ts
Proof
  Induct>>rw[]>>fs[st_ex_FILTER_def,considered_var_def,is_Atemp_def,is_Fixed_k_def]>>
  fs msimps>>
  fs[good_ra_state_def]>>fs[]>>
  IF_CASES_TAC>>fs[]
QED

(* For lists sorted by >: the elements of xs not in ys, in their order. *)
Definition sorted_diff_def:
  (sorted_diff [] (ys:num list) = []) ∧
  (sorted_diff xs [] = xs) ∧
  (sorted_diff (x::xs) (y::ys) =
    if x = y then sorted_diff xs ys
    else if x > y then x :: sorted_diff xs (y::ys)
    else sorted_diff (x::xs) ys)
End

(* considered_var k v, as a function of the state *)
Definition bg_considered_def:
  bg_considered k s v ⇔
    EL v s.node_tag = Atemp ∨ ∃n. EL v s.node_tag = Fixed n ∧ n < k
End

(* The degree of v, a register below j counting as having degree j *)
Definition bg_deg_def:
  bg_deg j s v =
    if ∃n. EL v s.node_tag = Fixed n ∧ n < j then j else EL v s.degrees
End

(* The Briggs and George test that bg_ok computes, as a function of the state:
   the considered nodes of cases 1 and 2 in the order st_ex_FILTER leaves
   them, and the number of nodes of each case of degree ≥ k, a register
   counting as having degree k (k + 1 in case 1, whose nodes lose one) *)
Definition bg_ok_spec_def:
  bg_ok_spec k s x y =
  let (a1,a2) = sorted_split (EL x s.adj_ls) (EL y s.adj_ls) [] [] in
  let case1 = REVERSE (FILTER (bg_considered k s) a1) in
  let case2 = REVERSE (FILTER (bg_considered k s) a2) in
  let c2len = LENGTH (FILTER (λd. d ≥ k) (MAP (bg_deg k s) case2)) in
  if c2len = 0 then SOME (case1,case2)
  else
  let case3 = FILTER (bg_considered k s) (sorted_diff (EL x s.adj_ls) (EL y s.adj_ls)) in
  let c1len = LENGTH (FILTER (λd. d - 1 ≥ k) (MAP (bg_deg (k + 1) s) case1)) in
  let c3len = LENGTH (FILTER (λd. d ≥ k) (MAP (bg_deg k s) case3)) in
  if c1len + c2len + c3len < k then SOME (case1,case2) else NONE
End

Theorem LENGTH_FILTER_MAP_FILTER[local]:
  ∀l. LENGTH (FILTER P (MAP f (FILTER Q l))) = LENGTH (FILTER (λv. Q v ∧ P (f v)) l)
Proof
  Induct>>rw[]>>gvs[]
QED

Theorem st_ex_FILTER_considered_var_eqn[local]:
  ∀ls acc s.
  EVERY (λx. x < LENGTH s.node_tag) ls ⇒
  st_ex_FILTER (considered_var k) ls acc s =
    (M_success (REVERSE (FILTER (bg_considered k s) ls) ++ acc),s)
Proof
  Induct>-
    simp(st_ex_FILTER_def::msimps)>>
  qx_gen_tac`v`>>
  rw[st_ex_FILTER_def,considered_var_def,is_Atemp_def,is_Fixed_k_def]>>
  simp msimps>>
  Cases_on`EL v s.node_tag`>>gvs[bg_considered_def]>>
  rw[]>>gvs[]
QED

Theorem significant_eqn[local]:
  v < LENGTH s.node_tag ∧ v < LENGTH s.degrees ⇒
  significant k v s =
    (M_success (bg_considered k s v ∧ bg_deg k s v ≥ k),s)
Proof
  rw[significant_def]>>simp msimps>>
  Cases_on`EL v s.node_tag`>>simp[bg_considered_def,bg_deg_def]
QED

Theorem significant1_eqn[local]:
  v < LENGTH s.node_tag ∧ v < LENGTH s.degrees ⇒
  significant1 k v s =
    (M_success (bg_considered k s v ∧ bg_deg (k + 1) s v - 1 ≥ k),s)
Proof
  rw[significant1_def]>>simp msimps>>
  Cases_on`EL v s.node_tag`>>simp[bg_considered_def,bg_deg_def]
QED

Theorem bg_case2_eqn[local]:
  ∀ys acc c s.
  EVERY (λy. y < LENGTH s.node_tag ∧ y < LENGTH s.degrees) ys ⇒
  bg_case2 k ys acc c s =
    (M_success
      (if 0 < LENGTH (FILTER (λv. bg_considered k s v ∧ bg_deg k s v ≥ k) ys) ∧
          k ≤ c + LENGTH (FILTER (λv. bg_considered k s v ∧ bg_deg k s v ≥ k) ys)
       then NONE
       else
         SOME (REVERSE (FILTER (bg_considered k s) ys) ++ acc,
               c + LENGTH (FILTER (λv. bg_considered k s v ∧ bg_deg k s v ≥ k) ys))),s)
Proof
  Induct>-
    simp(bg_case2_def::msimps)>>
  qx_gen_tac`v`>>
  simp(bg_case2_def::msimps)>>rpt strip_tac>>
  Cases_on`EL v s.node_tag`>>gvs[bg_considered_def,bg_deg_def]>>
  rw[]>>gvs[]
QED

Theorem bg_case1_eqn[local]:
  ∀xs c s.
  EVERY (λx. x < LENGTH s.node_tag ∧ x < LENGTH s.degrees) xs ⇒
  ∃r.
    bg_case1 k xs c s = (M_success r,s) ∧
    (k ≤ r ⇔
     k ≤ c + LENGTH (FILTER (λv. bg_considered k s v ∧ bg_deg (k + 1) s v - 1 ≥ k) xs)) ∧
    (r < k ⇒
     r = c + LENGTH (FILTER (λv. bg_considered k s v ∧ bg_deg (k + 1) s v - 1 ≥ k) xs))
Proof
  Induct>-
    simp(bg_case1_def::msimps)>>
  qx_gen_tac`v`>>
  simp(bg_case1_def::msimps)>>rpt strip_tac>>
  simp[significant1_eqn]>>
  reverse (Cases_on`bg_considered k s v ∧ bg_deg (k + 1) s v - 1 ≥ k`)
  >- (
    first_x_assum(qspecl_then[`c`,`s`] mp_tac)>>
    simp[]>>strip_tac>>gvs[])>>
  simp[]>>
  Cases_on`c + 1 ≥ k`>>simp[]>>
  first_x_assum(qspecl_then[`c + 1`,`s`] mp_tac)>>
  simp[]>>strip_tac>>simp[]
QED

Theorem bg_case3_eqn[local]:
  ∀k xs ys c s.
  EVERY (λx. x < LENGTH s.node_tag ∧ x < LENGTH s.degrees) xs ⇒
  ∃r.
    bg_case3 k xs ys c s = (M_success r,s) ∧
    (k ≤ r ⇔
     k ≤ c + LENGTH (FILTER (λv. bg_considered k s v ∧ bg_deg k s v ≥ k) (sorted_diff xs ys))) ∧
    (r < k ⇒
     r = c + LENGTH (FILTER (λv. bg_considered k s v ∧ bg_deg k s v ≥ k) (sorted_diff xs ys)))
Proof
  ho_match_mp_tac bg_case3_ind>>
  rpt conj_tac
  >- simp(bg_case3_def::sorted_diff_def::msimps)
  >- (
    rpt gen_tac>>strip_tac>>gen_tac>>
    simp[]>>strip_tac>>
    `sorted_diff xs [] = xs` by (Cases_on`xs`>>simp[sorted_diff_def])>>
    simp(bg_case3_def::sorted_diff_def::significant_eqn::msimps)>>
    reverse (Cases_on`bg_considered k s x ∧ bg_deg k s x ≥ k`)
    >- (
      qpat_x_assum`∀b. ¬b ⇒ _`(qspec_then`F` mp_tac)>>
      simp[]>>
      disch_then(qspec_then`s` mp_tac)>>
      simp[]>>strip_tac>>simp[])>>
    simp[]>>
    Cases_on`c + 1 ≥ k`>>simp[]>>
    qpat_x_assum`∀b. b ∧ _ ⇒ _`(qspec_then`T` mp_tac)>>
    simp[]>>
    disch_then(qspec_then`s` mp_tac)>>
    simp[]>>strip_tac>>simp[])>>
  rpt gen_tac>>strip_tac>>gen_tac>>
  simp[]>>strip_tac>>
  simp[Once bg_case3_def,sorted_diff_def]>>
  Cases_on`x = y`
  >- (
    qpat_x_assum`x = y ⇒ _` mp_tac>>
    simp[]>>
    disch_then(qspec_then`s` mp_tac)>>
    simp[])>>
  reverse (Cases_on`x > y`)
  >- (
    qpat_x_assum`x ≠ y ∧ ¬(x > y) ⇒ _` mp_tac>>
    simp[]>>
    disch_then(qspec_then`s` mp_tac)>>
    simp[])>>
  simp(significant_eqn::msimps)>>
  reverse (Cases_on`bg_considered k s x ∧ bg_deg k s x ≥ k`)
  >- (
    qpat_x_assum`∀b. x ≠ y ∧ x > y ∧ ¬b ⇒ _`(qspec_then`F` mp_tac)>>
    simp[]>>
    disch_then(qspec_then`s` mp_tac)>>
    simp[]>>strip_tac>>simp[])>>
  simp[]>>
  Cases_on`c + 1 ≥ k`>>simp[]>>
  qpat_x_assum`∀b. x ≠ y ∧ x > y ∧ b ∧ _ ⇒ _`(qspec_then`T` mp_tac)>>
  simp[]>>
  disch_then(qspec_then`s` mp_tac)>>
  simp[]>>strip_tac>>simp[]
QED

Theorem sorted_split_MEM[local]:
  ∀xs ys a1 a2 v.
  MEM v (FST (sorted_split xs ys a1 a2)) ∨ MEM v (SND (sorted_split xs ys a1 a2)) ⇒
  MEM v ys ∨ MEM v a1 ∨ MEM v a2
Proof
  ho_match_mp_tac sorted_split_ind>>
  rw[sorted_split_def]>>
  metis_tac[MEM]
QED

Theorem bg_ok_eqn[local]:
  good_ra_state s ∧ x < s.dim ∧ y < s.dim ⇒
  bg_ok k x y s = (M_success (bg_ok_spec k s x y),s)
Proof
  strip_tac>>
  `x < LENGTH s.adj_ls ∧ y < LENGTH s.adj_ls` by fs[good_ra_state_def]>>
  Cases_on`sorted_split (EL x s.adj_ls) (EL y s.adj_ls) [] []`>>
  rename1`sorted_split _ _ _ _ = (a1,a2)`>>
  `∀v. MEM v a1 ∨ MEM v a2 ∨ MEM v (EL x s.adj_ls) ⇒
       v < LENGTH s.node_tag ∧ v < LENGTH s.degrees` by (
    rpt gen_tac>>strip_tac>>
    qspecl_then[`EL x s.adj_ls`,`EL y s.adj_ls`,`[]`,`[]`,`v`] mp_tac sorted_split_MEM>>
    gvs[good_ra_state_def,EVERY_MEM]>>
    metis_tac[MEM_EL])>>
  `EVERY (λv. v < LENGTH s.node_tag ∧ v < LENGTH s.degrees) a1 ∧
   EVERY (λv. v < LENGTH s.node_tag ∧ v < LENGTH s.degrees) a2 ∧
   EVERY (λv. v < LENGTH s.node_tag ∧ v < LENGTH s.degrees) (EL x s.adj_ls) ∧
   EVERY (λv. v < LENGTH s.node_tag) a1` by
    simp[EVERY_MEM]>>
  simp(bg_ok_def::bg_case2_eqn::st_ex_FILTER_considered_var_eqn::msimps)>>
  qabbrev_tac`cs1 = REVERSE (FILTER (bg_considered k s) a1)`>>
  qabbrev_tac`cs2 = REVERSE (FILTER (bg_considered k s) a2)`>>
  qabbrev_tac`n1 = LENGTH (FILTER (λv. bg_considered k s v ∧ bg_deg (k + 1) s v - 1 ≥ k) cs1)`>>
  qabbrev_tac`n2 = LENGTH (FILTER (λv. bg_considered k s v ∧ bg_deg k s v ≥ k) a2)`>>
  qabbrev_tac`n3 = LENGTH (FILTER (λv. bg_considered k s v ∧ bg_deg k s v ≥ k)
                    (sorted_diff (EL x s.adj_ls) (EL y s.adj_ls)))`>>
  `bg_ok_spec k s x y =
   if n2 = 0 then SOME (cs1,cs2)
   else if n1 + n2 + n3 < k then SOME (cs1,cs2) else NONE` by (
    `∀Q l. FILTER (λv. bg_considered k s v ∧ Q v) (FILTER (bg_considered k s) l) =
           FILTER (λv. bg_considered k s v ∧ Q v) l` by (
      gen_tac>>Induct>>rw[])>>
    simp[bg_ok_spec_def,Abbr`cs1`,Abbr`cs2`,Abbr`n1`,Abbr`n2`,Abbr`n3`,
         MAP_REVERSE,FILTER_REVERSE,LENGTH_FILTER_MAP_FILTER])>>
  pop_assum SUBST1_TAC>>
  `EVERY (λv. v < LENGTH s.node_tag ∧ v < LENGTH s.degrees) cs1` by
    gvs[Abbr`cs1`,EVERY_MEM,MEM_FILTER]>>
  qunabbrev_tac`cs1`>>
  Cases_on`n2 = 0`
  >- simp(st_ex_FILTER_considered_var_eqn::msimps)>>
  Cases_on`k ≤ n2`
  >- simp[]>>
  simp(st_ex_FILTER_considered_var_eqn::msimps)>>
  qspecl_then[`REVERSE (FILTER (bg_considered k s) a1)`,`n2`,`s`] mp_tac bg_case1_eqn>>
  impl_tac>- simp[]>>
  disch_then(qx_choose_then`c1` strip_assume_tac)>>
  qpat_x_assum`Abbrev (n1 = _)`
    (SUBST_ALL_TAC o SYM o REWRITE_RULE[markerTheory.Abbrev_def])>>
  simp[]>>
  Cases_on`c1 ≥ k`
  >- gvs[]>>
  qspecl_then[`k`,`EL x s.adj_ls`,`EL y s.adj_ls`,`c1`,`s`] mp_tac bg_case3_eqn>>
  impl_tac>- simp[]>>
  disch_then(qx_choose_then`c3` strip_assume_tac)>>
  qpat_x_assum`Abbrev (n3 = _)`
    (SUBST_ALL_TAC o SYM o REWRITE_RULE[markerTheory.Abbrev_def])>>
  gvs[]>>
  Cases_on`c3 ≥ k`>>gvs[]
QED

Theorem bg_ok_success[local]:
  good_ra_state s ∧
  x < s.dim ∧ y < s.dim ⇒
  ∃opt.
  bg_ok k x y s = (M_success opt, s) ∧
  case opt of
   NONE => T
  | SOME (case1,case2) =>
    EVERY (\v. v < s.dim) case1 ∧ EVERY (\v.v<s.dim) case2
Proof
  strip_tac>>
  simp[bg_ok_eqn,bg_ok_spec_def]>>
  Cases_on`sorted_split (EL x s.adj_ls) (EL y s.adj_ls) [] []`>>
  rename1`sorted_split _ _ _ _ = (a1,a2)`>>
  `∀v. MEM v a1 ∨ MEM v a2 ⇒ v < s.dim` by (
    rpt gen_tac>>strip_tac>>
    qspecl_then[`EL x s.adj_ls`,`EL y s.adj_ls`,`[]`,`[]`,`v`] mp_tac sorted_split_MEM>>
    gvs[good_ra_state_def,EVERY_MEM]>>
    metis_tac[MEM_EL])>>
  rw[EVERY_MEM,MEM_FILTER]
QED

Theorem coalesce_parent_success[local]:
  ∀x s.
  x < s.dim ∧
  good_ra_state s ⇒
  ∃y s' coal.
  coalesce_parent x s = (M_success y, s') ∧
  y < s.dim ∧
  good_ra_state s' ∧
  s' = s with coalesced:=coal
Proof
  ho_match_mp_tac coalesce_parent_ind>> rw[]>>
  simp[Once coalesce_parent_def]>>
  fs msimps>> reverse (rw[])
  >-
    fs[good_ra_state_def]
  >>
  fs[is_Fixed_def]>>fs msimps>>
  reverse IF_CASES_TAC
  >- (
    fs[good_ra_state_def]>>
    fs[EVERY_EL]>>
    metis_tac[] )>>
  simp[]>>
  IF_CASES_TAC >- (
    simp[ra_state_component_equality]>>
    fs[good_ra_state_def]) >>
  IF_CASES_TAC >- (
    simp[ra_state_component_equality]>>
    fs[good_ra_state_def]) >>
  fs[]>>
  first_x_assum drule>>
  disch_then(qspec_then `s` mp_tac)>>
  impl_tac>-
    fs[good_ra_state_def]>>
  rw[]>>
  simp[]>>
  reverse IF_CASES_TAC
  >-
   fs[good_ra_state_def]>>
  simp[ra_state_component_equality]>>
  fs[good_ra_state_def]>>
  match_mp_tac IMP_EVERY_LUPDATE>>
  fs[]
QED

Theorem canonize_move_success[local]:
  x < s.dim ∧ y < s.dim ∧ good_ra_state s ⇒
  ∃x2 y2.
  canonize_move x y s = (M_success(x2,y2),s) ∧
  x2 < s.dim ∧ y2 < s.dim
Proof
  rw[canonize_move_def,is_Fixed_def]>>simp msimps>>
  fs[good_ra_state_def]>>
  every_case_tac>>fs[]
QED

Theorem st_ex_FIRST_consistency_ok_bg_ok[local]:
  ∀ls acc s.
  good_ra_state s ∧
  EVERY (λ(p:num,x,y). x < s.dim ∧ y < s.dim) ls ∧
  EVERY (λ(p:num,x,y). x < s.dim ∧ y < s.dim) acc
  ⇒
  ∃ores ys s' coal.
  st_ex_FIRST consistency_ok (bg_ok k) ls acc s = (M_success (ores,ys),s') ∧
  good_ra_state s' ∧
  s' = s with coalesced:=coal ∧
  EVERY (λ(p:num,x,y). x < s.dim ∧ y < s.dim) ys ∧
  case ores of
    SOME((x,y),(case1,case2),rest) =>
    x < s.dim ∧ y < s.dim ∧
    EVERY (\v. v < s.dim) case1 ∧
    EVERY (\v. v < s.dim) case2 ∧
    EVERY (λ(p:num,x,y). x < s.dim ∧ y < s.dim) rest
  | _ => T
Proof
  Induct>>
  rw[st_ex_FIRST_def]>>fs msimps
  >-
    fs[ra_state_component_equality,good_ra_state_def]>>
  pairarg_tac>>fs[]>>
  qpat_x_assum`x < _` assume_tac>>
  drule coalesce_parent_success>>
  rw[]>>
  simp[]>>
  `y < (s with coalesced :=coal).dim` by fs[]>>
  drule coalesce_parent_success>>
  rw[]>>
  simp[]>>
  drule (consistency_ok_success)>>
  disch_then(qspecl_then [`y'`,`y''`] assume_tac)>>rfs[]>>
  IF_CASES_TAC>>fs[]
  >- (
    first_x_assum drule>>
    disch_then(qspec_then `acc` assume_tac)>>rfs[]>>
    metis_tac[ra_state_component_equality])
  >>
  qspecl_then [`y''`,`y'`,`s with coalesced:=coal'`] assume_tac (GEN_ALL canonize_move_success)>>
  rfs[]>>
  drule (GEN_ALL bg_ok_success)>>
  disch_then(qspecl_then[`y2`,`x2`,`k`] assume_tac)>>rfs[]>>
  simp[]>>
  TOP_CASE_TAC>>fs[]
  >- (
    first_x_assum drule>>
    disch_then(qspec_then `(p,x2,y2)::acc` assume_tac)>>rfs[]>>
    metis_tac[ra_state_component_equality])
  >>
  metis_tac[ra_state_component_equality]
QED

Theorem do_coalesce_real_success[local]:
  ∀x y case1 case2 s.
  y < s.dim ∧
  x < s.dim ∧
  EVERY (\v. v < s.dim) case1 ∧
  EVERY (\v. v < s.dim) case2 ∧
  good_ra_state s ⇒
  ∃s'.
  do_coalesce_real x y case1 case2 s = (M_success (),s') ∧
  good_ra_state s' ∧
  is_subgraph s.adj_ls s'.adj_ls ∧
  s.dim = s'.dim ∧
  s.node_tag = s'.node_tag
Proof
  rw[do_coalesce_real_def]>>fs msimps>>
  reverse IF_CASES_TAC
  >-
    fs[good_ra_state_def]>>
  fs[is_Fixed_def]>>
  fs all_eqns>>
  reverse IF_CASES_TAC
  >-
    fs[good_ra_state_def]>>
  fs[inc_deg_def]>>
  fs msimps>>
  IF_CASES_TAC >> simp[]>>
  `x < LENGTH s.degrees` by fs[good_ra_state_def]>>fs[]>>
  qmatch_goalsub_abbrev_tac`_ _ _ ss`>>
  `good_ra_state ss` by (
    fs[good_ra_state_def,Abbr`ss`]>>
    match_mp_tac IMP_EVERY_LUPDATE>>
    fs[])>>
  drule list_insert_edge_succeeds>>
  disch_then(qspecl_then[`case2`,`x`] mp_tac)>>
  (impl_tac>-
    fs[Abbr`ss`])>>
  rw[]>>simp[]>>
  `EVERY (λv. v < s'.dim) case1` by
    fs[ra_state_component_equality,Abbr`ss`]>>
  drule dec_deg_success>>
  rw[]>>simp[]>>
  Q.ISPECL_THEN [`[y]`,`s' with degrees:=d`] mp_tac push_stack_success >>
  (impl_tac>-
    fs[ra_state_component_equality,good_ra_state_def,Abbr`ss`])>>
  simp[st_ex_FOREACH_def]>>simp msimps>>
  rw[]>>
  qpat_x_assum`s' = _` SUBST_ALL_TAC>>
  unabbrev_all_tac>>
  ntac 7 (pop_assum mp_tac)>>
  qpat_x_assum`good_ra_state _` mp_tac>>
  rpt(pop_assum kall_tac)>>
  ntac 2 (TOP_CASE_TAC>>fs[])>>
  fs[ra_state_component_equality,good_ra_state_def]>>
  rw[]>>fs[]>>
  fs[is_subgraph_def]
QED

Theorem do_coalesce_success[local]:
  ∀s.
    good_ra_state s ⇒
    ∃s' b.
     do_coalesce k s = (M_success b,s') ∧
     good_ra_state s' ∧
     is_subgraph s.adj_ls s'.adj_ls ∧
     s.dim = s'.dim ∧
     s.node_tag = s'.node_tag
Proof
  rw[do_coalesce_def]>>fs msimps>>fs all_eqns>>
  FREEZE_THEN drule st_ex_FIRST_consistency_ok_bg_ok>>
  disch_then (qspecl_then [`s.avail_moves_wl`,`[]`] mp_tac)>>
  impl_tac>-
    fs[good_ra_state_def]>>
  rw[]>>fs[]>>
  TOP_CASE_TAC>-
    fs[good_ra_state_def,is_subgraph_refl]>>
  ntac 4 (TOP_CASE_TAC>>fs[])>>
  qmatch_goalsub_abbrev_tac`_ x y case1 case2 ss`>>
  qspecl_then [`x`,`y`,`case1`,`case2`,`ss`] mp_tac do_coalesce_real_success>>
  fs[Abbr`ss`]>>
  impl_tac>-
    fs[good_ra_state_def]>>
  rw[]>>simp[]>>
  drule unspill_success>>
  disch_then(qspec_then`k` assume_tac)>>fs[]>>
  simp[respill_def]>>simp msimps>>
  reverse IF_CASES_TAC>>fs[]
  >-
    fs[good_ra_state_def]>>
  fs all_eqns>>
  rw[] >- metis_tac[is_subgraph_trans]>>
  rw[] >-
    (fs[good_ra_state_def,EVERY_FILTER]>>
    fs[EVERY_MEM])>>
  metis_tac[is_subgraph_trans]
QED

Theorem st_ex_FOREACH_update_move_related[local]:
  ∀ls s b.
  EVERY (λv. v < LENGTH s.move_related) ls ⇒
  ∃lss.
  st_ex_FOREACH ls (\x. update_move_related x b) s = (M_success (),s with move_related := lss) ∧
  LENGTH lss = LENGTH s.move_related
Proof
  Induct>>fs[st_ex_FOREACH_def]>>fs msimps>>
  fs[ra_state_component_equality]>>rw[]>>
  qmatch_goalsub_abbrev_tac`_ _ _ ss`>>
  first_x_assum (qspec_then `ss` assume_tac)>>fs[Abbr`ss`]
QED

Theorem mark_move_related_success[local]:
  ∀ls s.
  good_ra_state s ∧
  EVERY (λ(p,(x,y)). x < s.dim ∧ y < s.dim) ls
  ⇒
  ∃mv.
  mark_move_related ls s = (M_success (), s with move_related:= mv) ∧
  LENGTH mv = s.dim
Proof
  Induct>>fs[mark_move_related_def,st_ex_FOREACH_def]>>fs msimps>>
  fs[ra_state_component_equality,good_ra_state_def]>>
  fs[FORALL_PROD]>>rw[]>>
  fs[is_Fixed_def]>>fs msimps>>
  qmatch_goalsub_abbrev_tac`st_ex_FOREACH _ _ ss`>>
  first_x_assum (qspec_then `ss` mp_tac)>>
  simp[Abbr`ss`]
QED

Theorem do_prefreeze_success[local]:
  ∀s.
  good_ra_state s ⇒
  ∃s' b.
  do_prefreeze k s = (M_success b,s') ∧
  good_ra_state s' ∧
  is_subgraph s.adj_ls s'.adj_ls ∧
  s.dim = s'.dim ∧
  s.node_tag = s'.node_tag
Proof
  rw[do_prefreeze_def]>> fs all_eqns>>
  `EVERY (\x. x < LENGTH s.coalesced) s.freeze_wl` by
    fs[good_ra_state_def]>>
  drule st_ex_FILTER_is_not_coalesced>> disch_then(qspec_then`[]` assume_tac)>>
  rfs[]>>
  `EVERY (\x. x < LENGTH s.coalesced) s.spill_wl` by
    fs[good_ra_state_def]>>
  drule st_ex_FILTER_is_not_coalesced>> disch_then(qspec_then`[]` assume_tac)>>
  rfs[]>>
  (Q.ISPECL_THEN [`s.unavail_moves_wl`] mp_tac st_ex_FILTER_consistency_ok )>>
  disch_then (qspecl_then [`[]`,`s with spill_wl := ts'`] assume_tac)>>
  rfs[good_ra_state_def]>>
  qspecl_then[`ts`,`s with spill_wl := ts'`,`F`] mp_tac st_ex_FOREACH_update_move_related>>
  impl_tac>- simp[]>>
  strip_tac>>simp[]>>
  qmatch_goalsub_abbrev_tac`st_ex_FOREACH _ _ s1`>>
  qspecl_then[`ts'`,`s1`,`F`] mp_tac st_ex_FOREACH_update_move_related>>
  impl_tac>- simp[Abbr`s1`]>>
  strip_tac>>simp[Abbr`s1`]>>
  qmatch_goalsub_abbrev_tac`mark_move_related _ s2`>>
  Q.ISPECL_THEN [`ts''`,`s2`] mp_tac mark_move_related_success>>
  impl_tac>-
    fs[good_ra_state_def,Abbr`s2`]>>
  rw[]>>simp[Abbr`s2`]>>
  qmatch_goalsub_abbrev_tac`_ _ _ [] [] ss`>>
  `EVERY (λx. x < LENGTH ss.move_related) ts` by
    fs[Abbr`ss`]>>
  drule st_ex_PARTITION_move_related_sub>>
  disch_then(qspecl_then[`[]:num list`,`[]:num list`] assume_tac)>>
  rw[]>>simp all_eqns>>
  simp[add_simp_wl_def]>>fs msimps>>fs all_eqns>>
  qmatch_goalsub_abbrev_tac`_ _ sss`>>
  `good_ra_state sss` by
    (fs[good_ra_state_def,Abbr`sss`,Abbr`ss`]>>
    fs[EVERY_MEM])>>
  drule do_simplify_success>>
  rw[]>>simp[]>>unabbrev_all_tac>>rfs[]>>
  fs[good_ra_state_def]
QED

(* do freeze *)
Theorem do_freeze_success[local]:
  ∀s.
  good_ra_state s ⇒
  ∃s' b.
  do_freeze k s = (M_success b,s') ∧
  good_ra_state s' ∧
  is_subgraph s.adj_ls s'.adj_ls ∧
  s.dim = s'.dim ∧
  s.node_tag = s'.node_tag
Proof
  rw[do_freeze_def]>> fs all_eqns>>
  TOP_CASE_TAC>-fs[is_subgraph_def]>>
  drule dec_degree_success>>
  disch_then(qspec_then `[h]` assume_tac)>>
  fs[st_ex_FOREACH_def]>>fs msimps>>
  TOP_CASE_TAC>>fs[]>>
  TOP_CASE_TAC>>fs[]>>
  Q.ISPECL_THEN [`[h]`,`s with degrees:=d`] mp_tac push_stack_success>>
  impl_tac>-
    fs[good_ra_state_def]>>
  rw[]>>fs[st_ex_FOREACH_def]>>fs msimps>>
  TOP_CASE_TAC>>fs[]>>
  TOP_CASE_TAC>>fs[]>>
  qmatch_goalsub_abbrev_tac`unspill k ss`>>
  qspecl_then [`k`,`ss`] mp_tac unspill_success>>
  impl_tac>-
    fs[Abbr`ss`,good_ra_state_def]>>
  rw[]>>fs[Abbr`ss`]
QED

(* do spill *)
Theorem st_ex_list_MIN_cost_success[local]:
  ∀ls s k v acc.
  good_ra_state s ∧
  EVERY (λv. v < s.dim) acc ∧
  k < s.dim ⇒
  ∃x y.
  st_ex_list_MIN_cost scost ls (s.dim) k v acc s = (M_success (x,y),s) ∧
  x < s.dim ∧
  EVERY (λv. v < s.dim) y
Proof
  Induct>>fs[st_ex_list_MIN_cost_def]>>simp msimps>>rw[]>>
  fs[degrees_accessor,Marray_sub_def]>>
  reverse (rw[])>- fs[good_ra_state_def]>>
  rw[]
QED

Theorem st_ex_list_MAX_deg_success[local]:
  ∀ls s k v acc.
  good_ra_state s ∧
  EVERY (λv. v < s.dim) acc ∧
  k < s.dim ⇒
  ∃x y.
  st_ex_list_MAX_deg ls (s.dim) k v acc s = (M_success (x,y),s) ∧
  x < s.dim ∧
  EVERY (λv. v < s.dim) y
Proof
  Induct>>fs[st_ex_list_MAX_deg_def]>>simp msimps>>rw[]>>
  fs[degrees_accessor,Marray_sub_def]>>
  reverse (rw[])>- fs[good_ra_state_def]>>
  rw[]
QED

Theorem do_spill_success[local]:
  ∀s.
    good_ra_state s
    ⇒
    ∃s' b.
      do_spill scost k s = (M_success b,s') ∧
      good_ra_state s' ∧
      is_subgraph s.adj_ls s'.adj_ls ∧
      s.dim = s'.dim ∧
      s.node_tag = s'.node_tag
Proof
  rw[do_spill_def]>>fs msimps>>fs[get_spill_wl_def]>>fs[get_dim_def]>>
  TOP_CASE_TAC>-
    fs[is_subgraph_def]>>
  reverse IF_CASES_TAC>- (
    fs[good_ra_state_def,is_subgraph_def]>>
    fs[])>>
  fs[degrees_accessor,Marray_sub_def]>>
  Cases_on`scost`>>fs[]>>
  TRY(drule st_ex_list_MAX_deg_success>>
    disch_then(qspecl_then [`t`,`h`,`EL h s.degrees`,`[]`] mp_tac)>>
    impl_tac>-
      fs[good_ra_state_def]>>
    rw[]>>simp[])>>
  TRY(qmatch_goalsub_abbrev_tac`st_ex_list_MIN_cost scost ls _ kk vv acc _`>>
    FREEZE_THEN drule st_ex_list_MIN_cost_success>>
    rw[]>>fs[good_ra_state_def,degrees_accessor,Marray_sub_def]>>
    first_x_assum(qspecl_then[`ls`,`kk`,`vv`,`acc`] assume_tac)>>
    rfs[Abbr`acc`])>>
  (`good_ra_state s` by fs[good_ra_state_def])>>
  qmatch_goalsub_abbrev_tac`dec_degree yy`>>
  drule dec_degree_success>>
  disch_then(qspec_then `[yy]` assume_tac)>>
  fs[st_ex_FOREACH_def]>>fs msimps>>
  TOP_CASE_TAC>>fs[]>>
  TOP_CASE_TAC>>fs[]>>
  Q.ISPECL_THEN [`[yy]`,`s with degrees:=d`] mp_tac push_stack_success>>
  (impl_tac>-
    fs[good_ra_state_def])>>
  rw[]>>fs[st_ex_FOREACH_def]>>fs msimps>>
  TOP_CASE_TAC>>fs[]>>
  TOP_CASE_TAC>>fs[set_spill_wl_def]>>
  qmatch_goalsub_abbrev_tac`unspill k ss`>>
  qspecl_then [`k`,`ss`] mp_tac unspill_success>>
  (impl_tac>-
    fs[Abbr`ss`,good_ra_state_def])>>
  rw[]>>fs[Abbr`ss`,good_ra_state_def]
QED

Theorem do_step_success[local]:
  ∀scost k s.
    good_ra_state s ⇒
    ∃b s'.
      do_step scost k s = (M_success b,s') ∧
      good_ra_state s' ∧
      is_subgraph s.adj_ls s'.adj_ls ∧
      s.dim = s'.dim ∧
      s.node_tag = s'.node_tag
Proof
  rw[do_step_def]>>fs msimps>>
  FREEZE_THEN drule do_simplify_success>>rw[]>>simp[]>>
  IF_CASES_TAC>>fs[]>>
  FREEZE_THEN drule do_coalesce_success>>rw[]>>simp[]>>
  IF_CASES_TAC>>fs[]>- metis_tac[is_subgraph_trans]>>
  FREEZE_THEN drule do_prefreeze_success>>rw[]>>simp[]>>
  IF_CASES_TAC>>fs[]>- metis_tac[is_subgraph_trans]>>
  FREEZE_THEN drule do_freeze_success>>rw[]>>simp[]>>
  IF_CASES_TAC>>fs[]>- metis_tac[is_subgraph_trans]>>
  FREEZE_THEN drule do_spill_success>>rw[]>>simp[]>>
  metis_tac[is_subgraph_trans]
QED

val drule = FREEZE_THEN drule
Theorem rpt_do_step_success[local]:
  ∀n s k sc.
    good_ra_state s ⇒
    ∃s'.
      rpt_do_step scost k n s = (M_success (),s') ∧
      good_ra_state s' ∧
      is_subgraph s.adj_ls s'.adj_ls ∧
      s.dim = s'.dim ∧
      s.node_tag = s'.node_tag
Proof
  Induct>>fs[rpt_do_step_def]>>fs msimps>-fs[is_subgraph_def]>>
  rw[]>>
  drule do_step_success>> disch_then(qspecl_then[`scost`,`k`] assume_tac)>>rfs[]>>
  metis_tac[is_subgraph_trans,do_step_success]
QED

Theorem full_consistency_ok_success[local]:
  ∀x y s.
  good_ra_state s ⇒
  ∃b.
  full_consistency_ok k x y s = (M_success b,s) ∧
  (b ⇒ x < s.dim ∧ y < s.dim)
Proof
  rw[]>>simp[Once full_consistency_ok_def]>>
  rpt(IF_CASES_TAC>>simp msimps>>simp get_eqns)>>
  fs[is_Fixed_k_def,is_Atemp_def]>>fs msimps>>
  EVERY_CASE_TAC>>simp msimps>>
  fs[good_ra_state_def]
QED

Theorem st_ex_FILTER_full_consistency_ok[local]:
  ∀ls acc s.
  good_ra_state s ⇒
  ?ts. st_ex_FILTER (λ(_,x,y). full_consistency_ok k x y) ls acc s =
    (M_success ts,s) ∧
  EVERY (λ(p,(x,y)). x < s.dim ∧ y < s.dim ∨ MEM (p,(x,y)) acc) ts
Proof
  Induct>>rw[]>>fs[st_ex_FILTER_def]>>
  fs msimps
  >-
    fs[EVERY_MEM,FORALL_PROD]>>
  Cases_on`h`>>Cases_on`r`>>
  simp[]>>
  drule full_consistency_ok_success>>
  disch_then(qspecl_then [`q'`,`r'`] assume_tac)>>
  fs[]>>
  IF_CASES_TAC>>simp msimps>>simp get_eqns>>
  fs[is_Fixed_def]>>fs msimps>>
  first_x_assum(qspecl_then [`(q,q',r')::acc`,`s`] assume_tac)>>
  rfs[]>>
  fs[EVERY_MEM,FORALL_PROD]>>
  rw[]>>first_x_assum drule>>fs[]>>rw[]>>
  fs[]>>metis_tac[]
QED

Theorem do_alloc1_success[local]:
  good_ra_state s ∧
  EVERY (λ(p:num,x,y). x < s.dim ∧ y < s.dim) moves
  ⇒
  ∃ls s'.
  do_alloc1 moves scost k s = (M_success ls,s') ∧
  good_ra_state s' ∧
  is_subgraph s.adj_ls s'.adj_ls ∧
  (* This allows the coalescing phase to modify the adjacency list *)
  s'.dim = s.dim ∧
  s'.node_tag = s.node_tag
Proof
  rw[do_alloc1_def]>>simp msimps>>
  simp[get_dim_def,init_alloc1_heu_def]>> simp msimps>>
  qmatch_goalsub_abbrev_tac`_ is_Atemp ls lss s`>>
  `EVERY (λv. v < s.dim) ls` by fs[Abbr`ls`,EVERY_MEM,MEM_COUNT_LIST] >>
  `EVERY (\v. v < s.dim) lss` by fs[Abbr`lss`]>>
  `∃atemps. st_ex_FILTER is_Atemp ls lss s = (M_success atemps,s) ∧
    EVERY (λv. v < s.dim) atemps` by
    (qpat_x_assum`EVERY _ ls` mp_tac>>
    qpat_x_assum`good_ra_state s` mp_tac>>
    qpat_x_assum`EVERY _ lss` mp_tac>>
    qid_spec_tac`lss`>>qid_spec_tac`s`>>
    rpt (pop_assum kall_tac)>>
    Induct_on`ls`>>fs[st_ex_FILTER_def]>>fs msimps>>
    rw[]>>rfs[is_Atemp_def]>>fs msimps>>
    fs[good_ra_state_def]>>
    rw[])>>
  simp[]>>
  qmatch_goalsub_abbrev_tac`st_ex_FOREACH ls f s`>>
  `?s'. st_ex_FOREACH ls f s = (M_success (),s') ∧ s with degrees := s'.degrees = s' ∧
    good_ra_state s' ∧ LENGTH s'.degrees = LENGTH s.degrees` by
    (
    fs[Abbr`f`,Abbr`lss`]>>
    ntac 3 (pop_assum kall_tac)>>
    pop_assum mp_tac>>
    pop_assum kall_tac>>
    pop_assum kall_tac>>
    pop_assum mp_tac>>
    qid_spec_tac`s`>> Induct_on`ls`>>
    fs[st_ex_FOREACH_def]>>fs msimps>>fs[ra_state_component_equality]>>
    reverse (rw[])>-fs[good_ra_state_def]>>
    qmatch_goalsub_abbrev_tac`_ _ lss acc s`>>
    qspecl_then [`lss`,`acc`,`s`] mp_tac st_ex_FILTER_considered_var>>
    impl_tac>-
      (unabbrev_all_tac>>fs[good_ra_state_def]>>
      metis_tac[EVERY_EL])>>
    `(\v.considered_var k v) = considered_var k` by fs[FUN_EQ_THM]>>
    rw[]>>simp[]>>
    reverse(rw[])>- fs[good_ra_state_def]>>
    qpat_abbrev_tac`ss = s with degrees := _`>>
    `good_ra_state ss` by
      fs[Abbr`ss`,good_ra_state_def]>>
    first_x_assum drule>> fs[Abbr`ss`])>>
  simp[set_avail_moves_wl_def]>>
  `?s'' coal.
    st_ex_FOREACH ls do_upd_coalesce s' = (M_success (),s'') ∧
    s'' = s' with coalesced := coal ∧
    LENGTH coal = s'.dim ∧
    good_ra_state s''` by
    (`EVERY (λx. x < LENGTH s'.coalesced) ls` by
      fs[good_ra_state_def]>>
    qpat_x_assum`_ s'` mp_tac>>
    pop_assum mp_tac>>
    qid_spec_tac`s'`>> qid_spec_tac `ls`>>
    rpt(pop_assum kall_tac)>>
    Induct>>fs[st_ex_FOREACH_def]>>fs msimps>>rw[]
    >-
      fs[ra_state_component_equality,good_ra_state_def]>>
    simp[do_upd_coalesce_def]>>
    qmatch_goalsub_abbrev_tac`_ _ _ ss`>>
    first_x_assum (qspec_then`ss` mp_tac)>>fs[Abbr`ss`]>>
    impl_tac>- (
      fs[good_ra_state_def]>>
      match_mp_tac IMP_EVERY_LUPDATE>>fs[])>>
    rw[])>>
  simp[]>>
  fs[ra_state_component_equality]>>
  qmatch_goalsub_abbrev_tac`_ moves ss`>>
  Q.ISPECL_THEN [`moves`,`ss`] mp_tac  mark_move_related_success>>
  impl_tac>-
    (fs[good_ra_state_def,Abbr`ss`]>>
    fs[EVERY_MEM,FORALL_PROD,sort_moves_def]>>
    metis_tac[])>>
  rw[]>> fs[]>>
  `good_ra_state (ss with move_related := mv)` by (
    fs[good_ra_state_def,Abbr`ss`,sort_moves_def,EVERY_MEM]>>
    metis_tac[])>>
  drule st_ex_PARTITION_split_degree >>
  disch_then(qspecl_then[`atemps`,`k`,`lss`,`lss`] assume_tac)>>fs[]>>
  `s'.dim = ss.dim` by fs[Abbr`ss`]>>
  fs[]>>
  `EVERY (\x. x < LENGTH (ss with move_related:=mv).move_related) ts` by
    fs[EVERY_MEM,Abbr`lss`,Abbr`ss`]>>
  drule st_ex_PARTITION_move_related_sub>>
  disch_then(qspecl_then [`lss`,`lss`] assume_tac)>>
  fs[]>>simp all_eqns>>
  qmatch_goalsub_abbrev_tac`rpt_do_step _ _ _ sss`>>
  qspecl_then [`LENGTH atemps`,`sss`,`k`,`scost`] mp_tac rpt_do_step_success>>
  impl_tac>-
    (fs[Abbr`sss`,good_ra_state_def,Abbr`lss`,EVERY_MEM]>>
    metis_tac[])>>
  rw[]>>simp[get_stack_def]>>
  fs[Abbr`sss`,Abbr`ss`]
QED

Theorem no_clash_colouring_satisfactory:
    no_clash adjls node_tag ∧
  LENGTH adjls = LENGTH node_tag ∧
  EVERY (λn. n ≠ Stemp ∧ n ≠ Atemp) node_tag
  ⇒
  colouring_satisfactory
    (λf. if f < LENGTH node_tag
    then extract_tag (EL f node_tag)
    else 0) adjls
Proof
  rw[no_clash_def,colouring_satisfactory_def]>>
  fs[has_edge_def]>>
  first_x_assum (qspecl_then[`f`,`f'`] mp_tac)>>simp[]>>
  fs[EVERY_EL]>>
  TOP_CASE_TAC>>rfs[]>>
  TOP_CASE_TAC>>rfs[]>>
  fs[extract_tag_def]
QED

Theorem check_partial_col_same_dom:
    ∀ls f g t ft.
  (∀x. MEM x ls ⇒ f x = g x) ⇒
  check_partial_col f ls t ft = check_partial_col g ls t ft
Proof
  Induct>>fs[check_partial_col_def]>>rw[]>>
  metis_tac[]
QED

Theorem check_clash_tree_same_dom:
    ∀ct f g live flive.
  (∀x. in_clash_tree ct x ∨ x ∈ domain live ⇒ f x = g x) ⇒
  check_clash_tree f ct live flive =
  check_clash_tree g ct live flive
Proof
  Induct>>fs[in_clash_tree_def,check_clash_tree_def]>>rw[]
  >-
    metis_tac[check_partial_col_same_dom,MAP_EQ_f]
  >-
    (fs[check_col_def]>>
    qpat_abbrev_tac`lsf= MAP _ (toAList s)`>>
    qpat_abbrev_tac`lsg= MAP _ (toAList s)`>>
    `lsf = lsg` by
      (unabbrev_all_tac>>fs[MAP_EQ_f,FORALL_PROD,MEM_toAList,domain_lookup])>>
    metis_tac[])
  >-
    (fs[DISJ_IMP_THM,FORALL_AND_THM]>>
    rpt (first_x_assum drule)>>
    rw[]>>EVERY_CASE_TAC>>fs[check_col_def]
    >-
      (imp_res_tac check_clash_tree_domain>>
      match_mp_tac check_partial_col_same_dom>>
      simp[toAList_domain,domain_difference]>>
      fs[SUBSET_DEF]>>
      metis_tac[SUBSET_DEF,IN_UNION])
    >>
      qpat_abbrev_tac`lsf= MAP _ (toAList s)`>>
      qpat_abbrev_tac`lsg= MAP _ (toAList s)`>>
      `lsf = lsg` by
        (unabbrev_all_tac>>fs[MAP_EQ_f,FORALL_PROD,MEM_toAList,domain_lookup])>>
      metis_tac[])
  >>
    fs[DISJ_IMP_THM,FORALL_AND_THM]>>
    rpt (first_x_assum drule)>> rw[]>>
    EVERY_CASE_TAC>>fs[]>>
    first_x_assum match_mp_tac>>
    drule check_clash_tree_domain>>
    fs[SUBSET_DEF]>>
    metis_tac[]
QED

Theorem opt_split[local]:
  a ≠ NONE ⇔ a = SOME ()
Proof
  Cases_on`a`>>fs[]
QED

Theorem INJ_IMG_lookup:
    ∀x. INJ g UNIV UNIV ∧
  domain (gt:num_set) = IMAGE g (domain ft) ⇒
  lookup (g x) gt = lookup x ft
Proof
  fs[EXTENSION,domain_lookup,INJ_DEF]>>rw[]>>
  Cases_on`lookup x ft`>>
  CCONTR_TAC>>fs[opt_split]>>
  metis_tac[NOT_SOME_NONE]
QED

Theorem check_partial_col_INJ:
    ∀ls t ft gt.
  INJ g UNIV UNIV ∧
  domain gt = IMAGE g (domain ft) ⇒
  case check_partial_col f ls t ft of
    NONE => check_partial_col (g o f) ls t gt = NONE
  | SOME (tt,ftt) =>
    ∃gtt. check_partial_col (g o f) ls t gt = SOME(tt,gtt) ∧
    domain gtt = IMAGE g (domain ftt)
Proof
  Induct>>fs[check_partial_col_def]>>rw[]>>
  Cases_on`lookup h t`>>fs[]>>
  drule INJ_IMG_lookup>>rfs[]>>
  FULL_CASE_TAC>>fs[]
QED

Theorem check_col_INJ:
    INJ g UNIV UNIV ==>
  case check_col f (s:num_set) of
    NONE => check_col (g o f) s = NONE
  | SOME (t,ft) =>
    ∃gt. check_col (g o f) s = SOME (t,gt) ∧
    domain gt = IMAGE g (domain ft)
Proof
  fs[check_col_def]>>
  strip_tac>>
  fs[GSYM MAP_MAP_o]>>
  qpat_abbrev_tac`ls = MAP f _`>>
  `ALL_DISTINCT ls ⇔ ALL_DISTINCT (MAP g ls)` by
    (rw[EQ_IMP_THM]>-
      (match_mp_tac ALL_DISTINCT_MAP_INJ>>fs[INJ_DEF])
    >>
    metis_tac[ALL_DISTINCT_MAP])>>
  IF_CASES_TAC>>fs[]>>
  simp[domain_fromAList,MAP_MAP_o]>>
  simp[LIST_TO_SET_MAP,IMAGE_IMAGE]>>
  AP_THM_TAC>>
  AP_TERM_TAC>>
  simp[FUN_EQ_THM]
QED

Theorem check_clash_tree_INJ:
    ∀ct f g live flive glive.
  INJ g UNIV UNIV ∧
  domain glive = IMAGE g (domain flive)
  ==>
  case check_clash_tree f ct live flive of
    NONE => check_clash_tree (g o f) ct live glive = NONE
  | SOME (liveout,fliveout) =>
    ∃gliveout.
    check_clash_tree (g o f) ct live glive = SOME(liveout,gliveout) ∧
    domain gliveout = IMAGE g (domain fliveout)
Proof
  Induct>>fs[check_clash_tree_def]>>rw[]
  >-
    (drule check_partial_col_INJ>> disch_then drule>>
    disch_then(qspecl_then[`l`,`live`] mp_tac)>>
    TOP_CASE_TAC>>
    TOP_CASE_TAC>>rw[]>>simp[]>>
    match_mp_tac check_partial_col_INJ>>simp[domain_numset_list_delete]>>
    simp[LIST_TO_SET_MAP,IMAGE_COMPOSE]>>
    match_mp_tac (GSYM IMAGE_DIFF)>>
    match_mp_tac INJ_SUBSET>>
    asm_exists_tac>>fs[])
  >-
    metis_tac[check_col_INJ]
  >-
    (last_x_assum drule>>
    disch_then drule>>
    disch_then (qspecl_then[`f`,`live`] mp_tac)>>
    TOP_CASE_TAC>>simp[]>>
    TOP_CASE_TAC>>simp[]>>rw[]>>
    simp[]>>
    first_x_assum drule>>
    disch_then(qspecl_then[`f`,`live`,`flive`] mp_tac)>>simp[]>>
    disch_then drule>>
    TOP_CASE_TAC>>simp[]>>
    TOP_CASE_TAC>>simp[]>>rw[]>>
    simp[]>>
    Cases_on`o'`>>simp[]
    >-
      (match_mp_tac check_partial_col_INJ>>fs[])
    >>
      metis_tac[check_col_INJ])
  >>
    first_x_assum drule>>
    disch_then drule>>
    disch_then (qspecl_then[`f`,`live`] mp_tac)>>
    TOP_CASE_TAC>>simp[]>>
    TOP_CASE_TAC>>simp[]>>rw[]>>
    first_x_assum drule>>
    disch_then drule>>
    disch_then (qspecl_then[`f`,`q`] mp_tac)>>
    TOP_CASE_TAC>>simp[]
QED

Theorem neg_first_match_col_correct[local]:
  ∀x ks s.
  ∃res. neg_first_match_col k ks x s = (res,s) ∧
  case res of
    M_failure v => v = Subscript
  | M_success (SOME c) => ¬MEM c ks ∧ k ≤ c
  | _ => T
Proof
  Induct>>fs[neg_first_match_col_def]>>fs msimps>>
  rw[]>>
  TOP_CASE_TAC>>fs[]>>
  IF_CASES_TAC>>fs[]
QED

Theorem good_neg_pref_neg_biased_pref:
  good_neg_pref k (neg_biased_pref k t)
Proof
  rw[good_neg_pref_def,neg_biased_pref_def]>>
  fs[get_dim_def]>>simp msimps>>
  IF_CASES_TAC>>fs[good_ra_state_def]>>
  TOP_CASE_TAC>>fs[handle_Subscript_def]>>
  Cases_on`lookup n t`>>fs[]>>
  qmatch_goalsub_abbrev_tac`neg_first_match_col _ _ ls _`>>
  Q.ISPECL_THEN [`ls`,`bads`,`s`] assume_tac neg_first_match_col_correct>>fs[]>>
  EVERY_CASE_TAC>>fs[]
QED

(* The top-most correctness theorem *)
Theorem do_reg_alloc_correct:
  ∀alg scost k moves ct forced fs st ta fa n.
  mk_bij ct = (ta,fa,n)==>
  st.adj_ls = REPLICATE n [] ==>
  st.node_tag = REPLICATE n Atemp ==>
  st.degrees = REPLICATE n 0 ==>
  st.dim = n ==>
  st.simp_wl = [] ==>
  st.spill_wl = [] ==>
  st.freeze_wl = [] ==>
  st.avail_moves_wl = [] ==>
  st.unavail_moves_wl = [] ==>
  st.coalesced = REPLICATE n 0 ==>
  st.move_related = REPLICATE n F ==>
  (* Needs to be proved in wordLang *)
  EVERY (λx,y.in_clash_tree ct x ∧ in_clash_tree ct y) forced ==>
  ∃spcol st' livein flivein.
    do_reg_alloc alg scost k moves ct forced fs (ta,fa,n) st = (M_success spcol,st') ∧
    check_clash_tree (sp_default spcol) ct LN LN = SOME(livein,flivein) ∧
    (∀x. in_clash_tree ct x ⇒
    x ∈ domain spcol ∧
    if is_phy_var x then
      sp_default spcol x = x DIV 2
    else if is_stack_var x then
      k ≤ (sp_default spcol x)
    else
      T) ∧
    (!x. x ∈ domain spcol ⇒ in_clash_tree ct x) ∧
    EVERY (λ(x,y). (sp_default spcol) x = (sp_default spcol) y ⇒ x=y) forced
Proof
  rw[do_reg_alloc_def,init_ra_state_def,mk_bij_def]>>fs msimps>>
  `(λ(ta,fa,n). (ta,fa,n)) (mk_bij_aux ct (LN,LN,0)) = (mk_bij_aux ct (LN,LN,0))` by
    (Cases_on `mk_bij_aux ct (LN,LN,0)`>>Cases_on `r`>>fs[])>>
  first_x_assum(fn x => fs[x])>>
  drule mk_bij_aux_domain>>rw[]>>
  drule mk_bij_aux_bij>> impl_tac>-
    simp[sp_inverts_def,lookup_def]>>
  strip_tac>>
  fs[set_dim_def,adj_ls_accessor,Marray_alloc_def,node_tag_accessor,degrees_accessor]>>
  `good_ra_state st` by
    (fs[good_ra_state_def,EVERY_REPLICATE,undirected_def,has_edge_def]>>
    rw[]>>
    `EL x (REPLICATE st.dim []) = []:num list` by fs[EL_REPLICATE]>>fs[])>>
  drule mk_graph_succeeds>>
  disch_then(qspecl_then [`ct`,`sp_default ta`,`[]`] mp_tac)>>simp[is_clique_def]>>
  impl_keep_tac>-(
    CONJ_ASM1_TAC>-
      (rw[]>>fs[sp_inverts_def,EXTENSION,domain_lookup,sp_default_def]>>
      TOP_CASE_TAC>>fs[]>>
      metis_tac[option_nchotomy])>>
    rw[INJ_DEF] >>
    fs[sp_default_def]>>
    pop_assum mp_tac>>
    fs[domain_lookup,EXTENSION]>>
    TOP_CASE_TAC>>fs[]>- metis_tac[option_CLAUSES]>>
    TOP_CASE_TAC>>fs[]>- metis_tac[option_CLAUSES]>>
    fs[sp_inverts_def]>>
    metis_tac[SOME_11])>>
  strip_tac>>fs[]>>
  drule extend_graph_succeeds>>
  disch_then(qspecl_then[`forced`,`sp_default ta`] mp_tac)>>
  impl_tac>- (
    fs[EVERY_MEM,sp_inverts_def,FORALL_PROD]>>ntac 3 strip_tac>>
    first_x_assum drule>>fs[EXTENSION,domain_lookup,sp_default_def]>>
    strip_tac>>
    last_assum(qspec_then `p_1` assume_tac)>>
    last_x_assum(qspec_then `p_2` assume_tac)>>
    rfs[]>>
    fs[good_ra_state_def,ra_state_component_equality]>>
    metis_tac[])>>
  rw[]>>simp[]>>
  `is_subgraph s'.adj_ls s''.adj_ls` by
    fs[is_subgraph_def]>>
  qpat_x_assum`!a b. _`(ASSUME_NAMED_TAC "edges")>>
  drule (GEN_ALL mk_tags_succeeds)>>
  disch_then(qspecl_then[`st.dim`,`fs`,`sp_default fa`] mp_tac)>>
  impl_tac>-
    fs[ra_state_component_equality]>>
  rw[]>>simp[]>>
  qpat_abbrev_tac`filmov = coalescable_moves _ _`>>
  Q.ISPECL_THEN [`filmov`] mp_tac st_ex_FILTER_full_consistency_ok>>
  disch_then drule>>
  disch_then (qspec_then `[]` assume_tac)>>fs[]>>
  qmatch_goalsub_abbrev_tac`do_alloc1 ts nodecost k`>>
  drule (GEN_ALL do_alloc1_success)>>
  disch_then(qspecl_then [`nodecost`,`ts`,`k`] mp_tac)>>
  impl_tac>-
    (unabbrev_all_tac>>rw[])>>
  rw[]>>fs[]>>
  `no_clash s''''.adj_ls s''''.node_tag` by
    (fs[no_clash_def,has_edge_def]>>rw[]>>
    rfs[good_ra_state_def,ra_state_component_equality]>>
    res_tac>>
    qpat_x_assum(`!x. _`) kall_tac>>
    ntac 2 (pop_assum mp_tac)>>
    reverse (rpt (IF_CASES_TAC >> simp[]))>>
    rw[]>>
    fs[sp_default_def,sp_inverts_def,domain_lookup,EXTENSION]>>
    pop_assum mp_tac>>
    TOP_CASE_TAC>- metis_tac[option_CLAUSES]>>
    TOP_CASE_TAC>- metis_tac[option_CLAUSES]>>
    fs[is_phy_var_def]>>
    rw[]>>
    `x' = x''` by
      (fs[GSYM EVEN_MOD2,EVEN_EXISTS]>>rw[]>>
      fs[TWOxDIV2])>>
    metis_tac[option_CLAUSES])>>
  drule assign_Atemps_correct>>simp[]>>
  qmatch_goalsub_abbrev_tac`assign_Atemps _ _ (biased_pref mov)`>>
  disch_then (qspecl_then[`k`,`ls`,`biased_pref mov`] assume_tac)>>
  fs[good_pref_biased_pref]>>
  drule (GEN_ALL assign_Stemps_correct)>>
  disch_then(qspecl_then[`neg_biased_pref k mov`,`mov`,`k`] mp_tac)>>
  impl_tac >- simp[good_neg_pref_neg_biased_pref]>>
  rw[]>>simp[]>>
  drule (GEN_ALL extract_color_succeeds)>>
  disch_then(qspec_then`ta` mp_tac)>>
  impl_tac>-
    (rw[]
    >-
      (fs[ra_state_component_equality]>>
      fs[sp_inverts_def,EXTENSION,domain_lookup]>>
      metis_tac[])
    >>
      drule mk_bij_aux_wf>>fs[wf_def,markerTheory.Abbrev_def])>>
  rw[]>>simp[]>>
  drule (GEN_ALL no_clash_colouring_satisfactory) >>
  impl_keep_tac>- (
    fs[good_ra_state_def,EVERY_EL,ra_state_component_equality]>>
    rfs[]>>
    ntac 2 strip_tac>>
    first_x_assum drule>> IF_CASES_TAC>> fs[]>> strip_tac>>
    rfs[])>>
  qmatch_goalsub_abbrev_tac`colouring_satisfactory col _`>>
  rw[]>>
  drule mk_graph_check_clash_tree>>
  disch_then(qspecl_then[`col`,`LN`,`LN`] mp_tac)>>
  impl_tac>-
    (fs[is_clique_def]>>
    fs[ra_state_component_equality]>>
    metis_tac[colouring_satisfactory_subgraph,is_subgraph_trans])>>
  strip_tac>>fs[]>>
  qexists_tac`livein'`>>
  qexists_tac`flivein`>>
  qpat_x_assum`_ = SOME _` sym_sub_tac>>
  CONJ_TAC>-
    (match_mp_tac check_clash_tree_same_dom>>rw[]>>
    simp[sp_default_def,lookup_map,Abbr`col`]>>
    fs[EXTENSION,domain_lookup]>>
    last_x_assum (qspec_then `x` assume_tac)>>rfs[]>>
    fs[sp_inverts_def,ra_state_component_equality,good_ra_state_def]>>
    rfs[]>>
    metis_tac[])>>
  CONJ_TAC>- (
    ntac 2 strip_tac>>
    fs[domain_lookup,EXTENSION]>>
    last_x_assum (qspec_then `x` assume_tac)>>rfs[]>>
    fs[sp_inverts_def]>> first_x_assum drule>>
    simp[sp_default_def,lookup_map]>>
    rfs[ra_state_component_equality,good_ra_state_def]>>
    fs[good_ra_state_def]>>
    strip_tac>>
    (qpat_x_assum`!x. x < n ⇒ if is_phy_var _ then _ else _` (qspec_then`v` assume_tac))>>rfs[]>>
    `sp_default fa v = x` by
      (fs[sp_default_def]>>
      res_tac>>fs[])>>
    fs[]>>
    IF_CASES_TAC>>fs[]
    >-
      (`EL v s'''.node_tag ≠ Atemp ∧ EL v s'''.node_tag ≠ Stemp` by fs[]>>
      res_tac>>fs[]>>
      rfs[extract_tag_def])
    >>
      strip_tac>>fs[]>>
      (`EL v s'''.node_tag ≠ Atemp` by fs[]>>
      res_tac>>fs[]>>
      rfs[extract_tag_def]))>>
  fs[EVERY_MEM,FORALL_PROD]>>rw[]>>
  last_x_assum drule>>
  strip_tac>>
  fs[sp_default_def,lookup_map]>>
  `p_1 ∈ domain ta ∧ p_2 ∈ domain ta` by fs[EXTENSION]>>
  fs[domain_lookup]>>fs[]>>
  fs[no_clash_def]>>
  first_x_assum(qspecl_then [`v`,`v'`] mp_tac)>>
  impl_tac>-
    (fs[markerTheory.Abbrev_def]>>
    `is_subgraph s''.adj_ls s''''''.adj_ls` by
      (fs[ra_state_component_equality]>>
      metis_tac[])>>
    qsuff_tac`has_edge s''.adj_ls v v'`>-
      fs[is_subgraph_def]>>
    LABEL_X_ASSUM "edges" (fn th => simp[th])>>
    DISJ2_TAC>>DISJ1_TAC>>
    qexists_tac`p_1`>>qexists_tac`p_2`>>fs[sp_default_def])>>
  strip_tac>>
  qsuff_tac`v=v'`
  >-
    (qpat_x_assum`INJ _ _ _` mp_tac>>
    simp[INJ_DEF,sp_default_def])
  >>
  pop_assum mp_tac>>
  fs[MEM_EL,PULL_EXISTS]>>
  `LENGTH s''''''.node_tag = st.dim` by
    fs[ra_state_component_equality,good_ra_state_def]>>
  first_assum(qspec_then`v` mp_tac)>>
  impl_tac>-
    (fs[sp_inverts_def]>>
    metis_tac[domain_lookup,IN_COUNT,good_ra_state_def])>>
  first_x_assum(qspec_then`v'` mp_tac)>>
  impl_tac>-
    (fs[sp_inverts_def]>>
    metis_tac[domain_lookup,IN_COUNT,good_ra_state_def])>>
  qpat_x_assum`extract_tag _ = _ ` mp_tac>>
  rpt(pop_assum kall_tac)>>
  fs[extract_tag_def]>>
  every_case_tac>>simp[]
QED

fun first_prove_imp thms =
  (first_assum(fn x => sg `^(fst(dest_imp(concl x)))`) >- (fs thms) >>
  POP_ASSUM(fn x  => fs[x]));

(* The top-most correctness theorem *)
Theorem reg_alloc_correct:
  ∀alg scost k moves ct forced fs.
  (* Needs to be proved in wordLang *)
  EVERY (λx,y.in_clash_tree ct x ∧ in_clash_tree ct y) forced ==>
  ∃spcol livein flivein.
    reg_alloc alg scost k moves ct forced fs = M_success spcol ∧
    check_clash_tree (sp_default spcol) ct LN LN = SOME(livein,flivein) ∧
    (∀x. in_clash_tree ct x ⇒
    x ∈ domain spcol ∧
    if is_phy_var x then
      sp_default spcol x = x DIV 2
    else if is_stack_var x then
      k ≤ (sp_default spcol x)
    else
      T) ∧
    (!x. x ∈ domain spcol ⇒ in_clash_tree ct x) ∧
    EVERY (λ(x,y). (sp_default spcol) x = (sp_default spcol) y ⇒ x=y) forced
Proof
  rw[reg_alloc_def]>>
  Cases_on `mk_bij ct`>>Cases_on`r`>>rw[]>>
  rw[reg_alloc_aux_def,run_ira_state_def,run_def]>>
  qmatch_goalsub_abbrev_tac `do_reg_alloc _ _ _ _ _ _ _ _ st` >>
  qmatch_goalsub_abbrev_tac `(ta,fa,n)` >>
  ASSUME_TAC (Q.SPECL [`alg`,`scost`,`k`,`moves`,`ct`,`forced`,`fs`,`st`,`ta`,`fa`,`n`] do_reg_alloc_correct)>>
  first_x_assum drule >> rw[] >>
  first_prove_imp [Abbr `st`,ra_state_component_equality] >>
  first_prove_imp [Abbr `st`,ra_state_component_equality] >>
  first_prove_imp [Abbr `st`,ra_state_component_equality] >>
  first_prove_imp [Abbr `st`,ra_state_component_equality] >>
  first_x_assum drule
QED
(* --- --- *)
