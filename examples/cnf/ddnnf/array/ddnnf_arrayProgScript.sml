(*
  This refines ddnnf_check to use arrays: checks a circuit file against a CNF
  in one pass over its nodes, and a proof that the circuit has every model of
  the CNF, with the two files read side by side
*)
Theory ddnnf_arrayProg
Ancestors
  misc bit pred_set UnsafeProof fsFFIProps array_ofProof smallnum_bits ccnf_dm
  ccnf_arith ccnf_list ccnf_arrayProg ccnf_parseProg mlint mlvector
  syntax_helper cnf ccnf dimacs ddnnf ddnnf_check ddnnf_parsing
  ddnnf_parseProg basis_ffi
Libs
  preamble basis

val _ = hide_environments true;

val _ = translation_extends "ddnnf_parseProg";

val DDNNF_NODE_TYPE_def = fetch "ddnnf_parseProg" "DDNNF_NODE_TYPE_def";
val DDNNF_PARSING_RDPOS_TYPE_def =
  fetch "ddnnf_parseProg" "DDNNF_PARSING_RDPOS_TYPE_def";
val DDNNF_PARSING_RDNEXT_TYPE_def =
  fetch "ddnnf_parseProg" "DDNNF_PARSING_RDNEXT_TYPE_def";
val DDNNF_CHECK_PSTEP_TYPE_def =
  fetch "ddnnf_parseProg" "DDNNF_CHECK_PSTEP_TYPE_def";

val res = cml_trans all_ones_def;
val res = cml_trans bit_masks_def;
val res = cml_trans_pre "bit_mask_pre" bit_mask_def;

Theorem bit_mask_pre[local]:
  ∀i. bit_mask_pre i
Proof
  simp[fetch "-" "bit_mask_pre_def",bit_masks_def,length_def]
QED

val _ = update_precondition bit_mask_pre;

val res = cml_trans_pre "get_bit_pre"
  (get_bit_def |> REWRITE_RULE [GSYM bit_and_def]);
val res = cml_trans_pre "add_occ_pre"
  (add_occ_def |> REWRITE_RULE [GSYM bit_or_def]);
val res = cml_trans (is_taut_def |> REWRITE_RULE [MEMBER_INTRO]);
val res = cml_trans drop_tauts_def;
val res = cml_trans exp2_def;
val res = cml_trans double_times_def;
val res = cml_trans_pre "num_shown_pre" num_shown_def;
val res = cml_trans_pre "num_missing_pre" num_missing_def;
val res = cml_trans_pre "double_shown_pre" double_shown_def;
val res = cml_trans_pre "double_missing_pre" double_missing_def;
val res = cml_trans_pre "lits_clash_pre" lits_clash_def;
val res = cml_trans_pre "clash_all_pre" clash_all_def;
val res = cml_trans_pre "arcs_clash_pre" arcs_clash_def;
val res = cml_trans_pre "all_set_pre"
  (all_set_def |> REWRITE_RULE [GSYM bit_and_def]);
val res = cml_trans var_ilit_def;

(*** The preconditions of the translated functions ***)

Theorem get_bit_pre_thm:
  row_ok vw w xs V J ∧ i DIV 30 < w ⇒
  get_bit_pre (Vector xs) i
Proof
  strip_tac>>
  `EL (i DIV 30) xs < 2 ** 30 ∧ LENGTH xs = w` by
    metis_tac[row_ok_EL,row_ok_LENGTH]>>
  `bit_mask i < 2 ** 30` by simp_tac bool_ss [bit_mask_lt]>>
  fs[fetch "-" "get_bit_pre_def",length_def,sub_def]
QED

Theorem add_occ_pre_thm:
  occs_ok vw w cs l occs ⇒
  add_occ_pre k (bit_mask i) occs
Proof
  strip_tac>>
  `bit_mask i < 2 ** 30` by simp_tac bool_ss [bit_mask_lt]>>
  rw[fetch "-" "add_occ_pre_def"]>>
  fs[occs_ok_def]
QED

Theorem double_shown_pre_thm:
  (∀v. MEM v vs ⇒ get_bit_pre xm v) ⇒
  double_shown_pre xm vs n
Proof
  simp[fetch "-" "double_shown_pre_def"]>>
  qspec_tac (`0n`,`k`)>>
  Induct_on`vs`>>
  rw[Once (fetch "-" "num_shown_pre_def")]
QED

Theorem double_missing_pre_thm:
  (∀y. 1 ≤ y ∧ y ≤ x ⇒ get_bit_pre xm y ∧ get_bit_pre row y) ⇒
  double_missing_pre xm row x n
Proof
  simp[fetch "-" "double_missing_pre_def"]>>
  qspec_tac (`0n`,`k`)>>
  Induct_on`x`>>
  rw[Once (fetch "-" "num_missing_pre_def")]
QED

Theorem lits_clash_pre_thm:
  ∀xm ls ls'.
  (∀l. MEM l ls ⇒ get_bit_pre xm (var_lit l)) ⇒
  lits_clash_pre xm ls ls'
Proof
  ho_match_mp_tac lits_clash_ind>>
  rpt conj_tac>>
  rpt gen_tac>>
  strip_tac>>
  rw[Once (fetch "-" "lits_clash_pre_def")]>>
  gvs[DISJ_IMP_THM,FORALL_AND_THM]
QED

Theorem arcs_clash_pre_thm:
  ∀arcs.
  (∀ls c l. MEM (ls,c) arcs ∧ MEM l ls ⇒ get_bit_pre xm (var_lit l)) ⇒
  arcs_clash_pre xm arcs
Proof
  `∀ls arcs. (∀l. MEM l ls ⇒ get_bit_pre xm (var_lit l)) ⇒
    clash_all_pre xm ls arcs` by (
    strip_tac>>
    Induct>>
    rw[Once (fetch "-" "clash_all_pre_def")]>>
    irule lits_clash_pre_thm>>
    simp[])>>
  Induct>>
  rw[Once (fetch "-" "arcs_clash_pre_def")]>>
  metis_tac[]
QED

Theorem all_set_pre_thm:
  ∀v k n.
  EVERY (λx. x < 2 ** 30) (toList v) ∧ k + (n + 29) DIV 30 ≤ length v ⇒
  all_set_pre v k n
Proof
  ho_match_mp_tac all_set_ind>>
  rpt strip_tac>>
  Cases_on`v`>>
  fs[length_def,sub_def,toList_thm]>>
  simp[Once (fetch "-" "all_set_pre_def")]>>
  qx_gen_tac`m`>>
  strip_tac>>
  `(SUC m + 29) DIV 30 = m DIV 30 + 1` by intLib.ARITH_TAC>>
  `k < LENGTH l` by (
    gvs[]>>
    simp[])>>
  `EL k l < 1073741824` by fs[EVERY_EL]>>
  `bit_mask n < 2 ** 30 ∧ 1 ≤ bit_mask n` by (
    simp_tac bool_ss [bit_mask_lt]>>
    simp[bit_mask_EXP])>>
  gvs[]>>
  rw[length_def,sub_def]>>
  gvs[]
QED

(*** The index of the clauses and the shown variables ***)

Quote add_cakeml:
  fun index_clause_arr w m ls pos neg =
    case ls of
      [] => ()
    | (l::ls) =>
      let val x = var_ilit l in
        (if 0 < l then Array.update pos x (add_occ w m (Array.sub pos x))
         else Array.update neg x (add_occ w m (Array.sub neg x));
         index_clause_arr w m ls pos neg)
      end
End

Overload OCCS_TYPE = ``LIST_TYPE (PAIR_TYPE NUM NUM)``

Theorem index_clause_arr_spec:
  ∀ls lsv ps qs.
  NUM (vw + j DIV 30) wv ∧ NUM (bit_mask j) mv ∧ LIST_TYPE INT ls lsv ∧
  occ_index vw w cs nv ps qs ∧ j < LENGTH cs ∧ vw + j DIV 30 < w ∧
  EVERY (λl. l ≠ 0 ∧ var_ilit l ≤ nv ∧ MEM l (EL j cs)) ls
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "index_clause_arr" (get_ml_prog_state()))
    [wv; mv; lsv; posv; negv]
    (ARRAY_OF OCCS_TYPE posv ps * ARRAY_OF OCCS_TYPE negv qs)
    (POSTv uv. &UNIT_TYPE () uv * SEP_EXISTS ps' qs'.
      ARRAY_OF OCCS_TYPE posv ps' * ARRAY_OF OCCS_TYPE negv qs' *
      &occ_index vw w cs nv ps' qs')
Proof
  Induct>>
  rw[]>>
  xcf "index_clause_arr" (get_ml_prog_state ())>>
  gvs[LIST_TYPE_def]>>
  xmatch
  >- (
    xcon>>xsimpl>>
    qexistsl_tac [`ps`,`qs`]>>
    xsimpl)>>
  rename1`INT l lv`>>
  xlet_autop>>
  xlet_autop>>
  `LENGTH ps = nv + 1 ∧ LENGTH qs = nv + 1 ∧ var_ilit l < nv + 1` by
    gvs[occ_index_def]>>
  xlet`POSTv uv. &UNIT_TYPE () uv * SEP_EXISTS ps' qs'.
    ARRAY_OF OCCS_TYPE posv ps' * ARRAY_OF OCCS_TYPE negv qs' *
    &occ_index vw w cs nv ps' qs'`
  >- (
    xif
    >- (
      qabbrev_tac`x = var_ilit l`>>
      `occs_ok vw w cs (Pos x) (EL x ps) ∧ to_ilit (Pos x) = l` by (
        fs[occ_index_def,Abbr`x`,to_ilit_def,var_ilit_def]>>
        intLib.ARITH_TAC)>>
      drule add_occ_pre_thm>>
      disch_then (qspecl_then [`vw + j DIV 30`,`j`] assume_tac)>>
      xlet_auto_spec (SOME (Q.ISPEC`OCCS_TYPE` ARRAY_OF_sub_spec))
      >- xsimpl>>
      xlet_autop>>
      xapp_spec (Q.ISPEC`OCCS_TYPE` ARRAY_OF_update_spec)>>
      qmatch_asmsub_abbrev_tac`OCCS_TYPE os _`>>
      qexistsl_tac [`ARRAY_OF OCCS_TYPE negv qs`,`ps`,`os`,`x`]>>
      simp[]>>
      xsimpl>>
      rw[]>>
      qexistsl_tac [`LUPDATE os x ps`,`qs`]>>
      xsimpl>>
      irule occ_index_update_pos>>
      metis_tac[occs_ok_add_occ])>>
    qabbrev_tac`x = var_ilit l`>>
    `occs_ok vw w cs (Neg x) (EL x qs) ∧ to_ilit (Neg x) = l` by (
      fs[occ_index_def,Abbr`x`,to_ilit_def,var_ilit_def]>>
      intLib.ARITH_TAC)>>
    drule add_occ_pre_thm>>
    disch_then (qspecl_then [`vw + j DIV 30`,`j`] assume_tac)>>
    xlet_auto_spec (SOME (Q.ISPEC`OCCS_TYPE` ARRAY_OF_sub_spec))
    >- xsimpl>>
    xlet_autop>>
    xapp_spec (Q.ISPEC`OCCS_TYPE` ARRAY_OF_update_spec)>>
    qmatch_asmsub_abbrev_tac`OCCS_TYPE os _`>>
    qexistsl_tac [`ARRAY_OF OCCS_TYPE posv ps`,`qs`,`os`,`x`]>>
    simp[]>>
    xsimpl>>
    rw[]>>
    qexistsl_tac [`ps`,`LUPDATE os x qs`]>>
    xsimpl>>
    irule occ_index_update_neg>>
    metis_tac[occs_ok_add_occ])>>
  xapp>>
  simp[]
QED

(* The clauses from number i on; vw numbers of a row are for variables *)
Quote add_cakeml:
  fun index_clauses_arr vw i cs pos neg =
    case cs of
      [] => ()
    | (c::cs) =>
      (index_clause_arr (vw + i div 30) (bit_mask i) c pos neg;
       index_clauses_arr vw (i+1) cs pos neg)
End

Theorem index_clauses_arr_spec:
  ∀cs1 csv i iv ps qs.
  NUM vw vwv ∧ NUM i iv ∧ LIST_TYPE (LIST_TYPE INT) cs1 csv ∧
  occ_index vw w cs nv ps qs ∧ cs1 = DROP i cs ∧ i ≤ LENGTH cs ∧
  vw + (LENGTH cs + 29) DIV 30 ≤ w ∧
  EVERY (EVERY (λl. l ≠ 0 ∧ var_ilit l ≤ nv)) cs
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "index_clauses_arr" (get_ml_prog_state()))
    [vwv; iv; csv; posv; negv]
    (ARRAY_OF OCCS_TYPE posv ps * ARRAY_OF OCCS_TYPE negv qs)
    (POSTv uv. &UNIT_TYPE () uv * SEP_EXISTS ps' qs'.
      ARRAY_OF OCCS_TYPE posv ps' * ARRAY_OF OCCS_TYPE negv qs' *
      &occ_index vw w cs nv ps' qs')
Proof
  Induct>>
  rw[]>>
  xcf "index_clauses_arr" (get_ml_prog_state ())>>
  gvs[LIST_TYPE_def]>>
  xmatch
  >- (
    xcon>>xsimpl>>
    qexistsl_tac [`ps`,`qs`]>>
    xsimpl)>>
  rename1`c::cs1 = DROP i cs`>>
  `i < LENGTH cs ∧ EL i cs = c ∧ DROP (i+1) cs = cs1` by (
    `i < LENGTH cs` by (
      CCONTR_TAC>>
      gvs[NOT_LESS,DROP_LENGTH_TOO_LONG])>>
    gvs[DROP_EL_CONS])>>
  `vw + i DIV 30 < w` by (
    `i DIV 30 < (LENGTH cs + 29) DIV 30` by intLib.ARITH_TAC>>
    simp[])>>
  rpt xlet_autop>>
  `EVERY (λl. l ≠ 0 ∧ var_ilit l ≤ nv ∧ MEM l (EL i cs)) c` by (
    gvs[EVERY_EL]>>
    rw[MEM_EL]>>
    metis_tac[])>>
  xlet`POSTv uv. &UNIT_TYPE () uv * SEP_EXISTS ps' qs'.
    ARRAY_OF OCCS_TYPE posv ps' * ARRAY_OF OCCS_TYPE negv qs' *
    &occ_index vw w cs nv ps' qs'`
  >- (
    xapp>>
    simp[]>>
    qexistsl_tac [`i`,`c`]>>
    simp[])>>
  xlet_autop>>
  xapp>>
  simp[]>>
  qexists_tac`i + 1`>>
  simp[]
QED

Quote add_cakeml:
  fun show_vars_arr a vs =
    case vs of
      [] => ()
    | (v::vs) =>
      let val w = v div 30 in
        (Array.update a w (bit_or (Array.sub a w) (bit_mask v));
         show_vars_arr a vs)
      end
End

Theorem show_vars_arr_spec:
  ∀vs vsv xs X.
  LIST_TYPE NUM vs vsv ∧ row_ok vw w xs X J ∧
  EVERY (λv. v DIV 30 < vw) vs
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "show_vars_arr" (get_ml_prog_state()))
    [av; vsv]
    (ARRAY_OF NUM av xs)
    (POSTv uv. &UNIT_TYPE () uv * SEP_EXISTS ys.
      ARRAY_OF NUM av ys * &row_ok vw w ys (X ∪ set vs) J)
Proof
  Induct>>
  rw[]>>
  xcf "show_vars_arr" (get_ml_prog_state ())>>
  gvs[LIST_TYPE_def]>>
  xmatch
  >- (
    xcon>>xsimpl>>
    first_assum (irule_at Any)>>
    xsimpl)>>
  rename1`NUM v vv`>>
  imp_res_tac row_ok_LENGTH>>
  `v DIV 30 < LENGTH xs` by simp[]>>
  `EL (v DIV 30) xs < 2 ** 30 ∧ bit_mask v < 2 ** 30` by
    metis_tac[row_ok_EL,bit_mask_lt]>>
  xlet_autop>>
  xlet_autop>>
  xlet_auto_spec (SOME (Q.ISPEC`NUM` ARRAY_OF_sub_spec))
  >- xsimpl>>
  xlet_autop>>
  xlet_auto_spec (SOME (Q.ISPEC`NUM` ARRAY_OF_update_spec))
  >- xsimpl>>
  drule_all row_ok_var>>
  strip_tac>>
  xapp>>
  qexistsl_tac [`emp`,`LUPDATE (smallnum_or (EL (v DIV 30) xs) (bit_mask v))
    (v DIV 30) xs`,`v INSERT X`]>>
  simp[]>>
  `X ∪ (v INSERT set vs) = v INSERT X ∪ set vs` by (
    simp[EXTENSION]>>
    metis_tac[])>>
  simp[INSERT_UNION_EQ]>>
  xsimpl
QED

(* The variables from 1 to n *)
Quote add_cakeml:
  fun show_all_arr a n =
    if n = 0 then ()
    else
      let val w = n div 30 in
        (Array.update a w (bit_or (Array.sub a w) (bit_mask n));
         show_all_arr a (n-1))
      end
End

Theorem show_all_arr_spec:
  ∀n nnv xs X.
  NUM n nnv ∧ row_ok vw w xs X J ∧ n DIV 30 < vw
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "show_all_arr" (get_ml_prog_state()))
    [av; nnv]
    (ARRAY_OF NUM av xs)
    (POSTv uv. &UNIT_TYPE () uv * SEP_EXISTS ys.
      ARRAY_OF NUM av ys * &row_ok vw w ys (X ∪ {x | 1 ≤ x ∧ x ≤ n}) J)
Proof
  completeInduct_on`n`>>
  rw[]>>
  xcf "show_all_arr" (get_ml_prog_state ())>>
  xlet_autop>>
  xif
  >- (
    xcon>>
    xsimpl>>
    gvs[]>>
    first_assum (irule_at Any)>>
    xsimpl)>>
  imp_res_tac row_ok_LENGTH>>
  `EL (n DIV 30) xs < 2 ** 30 ∧ bit_mask n < 2 ** 30` by
    metis_tac[row_ok_EL,bit_mask_lt,LESS_LESS_EQ_TRANS]>>
  drule_all row_ok_var>>
  strip_tac>>
  xlet_autop>>
  xlet_autop>>
  xlet_auto_spec (SOME (Q.ISPEC`NUM` ARRAY_OF_sub_spec))
  >- xsimpl>>
  xlet_autop>>
  xlet_auto_spec (SOME (Q.ISPEC`NUM` ARRAY_OF_update_spec))
  >- xsimpl>>
  xlet_autop>>
  `(n - 1) DIV 30 < vw` by (
    irule LESS_EQ_LESS_TRANS>>
    first_assum (irule_at Any)>>
    simp[DIV_LE_MONOTONE])>>
  first_x_assum (qspec_then `n - 1` mp_tac)>>
  impl_tac >- simp[]>>
  disch_then drule_all>>
  strip_tac>>
  xapp>>
  `(n INSERT X) ∪ {x | 1 ≤ x ∧ x ≤ n - 1} = X ∪ {x | 1 ≤ x ∧ x ≤ n}` by (
    simp[EXTENSION]>>
    qx_gen_tac`x`>>
    Cases_on`x = n`>>
    Cases_on`x ∈ X`>>
    simp[])>>
  gvs[]>>
  xsimpl
QED

(* The bits of the shown variables *)
Quote add_cakeml:
  fun shown_mask nv d =
    let val vw = nv div 30 + 1
        val a = Array.array vw 0
        val u =
          case d of
            None => show_all_arr a nv
          | Some vs => show_vars_arr a vs in
      Array.subvector a 0 vw
    end
End

Theorem shown_mask_spec:
  NUM nv nvv ∧ OPTION_TYPE (LIST_TYPE NUM) d dv ∧
  data_vars nv d ⊆ count (nv + 1)
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "shown_mask" (get_ml_prog_state()))
    [nvv; dv]
    emp
    (POSTv rv. SEP_EXISTS ms Jx.
      &(VECTOR_TYPE NUM (Vector ms) rv ∧
        row_ok (nv DIV 30 + 1) (nv DIV 30 + 1) ms (data_vars nv d) Jx))
Proof
  rw[]>>
  xcf "shown_mask" (get_ml_prog_state ())>>
  `NUM 0 (Litv (IntLit 0))` by simp[NUM_def,INT_def]>>
  xlet_autop>>
  xlet_autop>>
  qabbrev_tac`vw = nv DIV 30 + 1`>>
  xlet`POSTv av. ARRAY_OF NUM av (REPLICATE vw 0)`
  >- (
    xapp_spec ARRAY_OF_alloc_spec>>
    simp[])>>
  `row_ok vw vw (REPLICATE vw 0) {} {}` by simp[row_ok_zeros]>>
  xlet`POSTv uv. SEP_EXISTS ys.
    ARRAY_OF NUM av ys * &row_ok vw vw ys (data_vars nv d) {}`
  >- (
    Cases_on`d`>>
    gvs[OPTION_TYPE_def]>>
    xmatch
    >- (
      xapp>>
      qexistsl_tac [`emp`,`REPLICATE vw 0`,`vw`,`vw`,`nv`,`{}`,`{}`]>>
      simp[Abbr`vw`]>>
      `count (nv + 1) DELETE 0 = {x | 1 ≤ x ∧ x ≤ nv}` by simp[EXTENSION]>>
      simp[data_vars_def]>>
      xsimpl>>
      rw[]>>
      first_assum (irule_at Any)>>
      xsimpl)>>
    `EVERY (λv. v DIV 30 < vw) x` by (
      fs[data_vars_def,SUBSET_DEF,EVERY_MEM]>>
      rw[]>>
      first_x_assum drule>>
      strip_tac>>
      `v DIV 30 ≤ nv DIV 30` by simp[DIV_LE_MONOTONE]>>
      simp[Abbr`vw`])>>
    xapp>>
    qexistsl_tac [`emp`,`REPLICATE vw 0`,`vw`,`vw`,`x`,`{}`,`{}`]>>
    simp[data_vars_def]>>
    xsimpl>>
    rw[]>>
    first_assum (irule_at Any)>>
    xsimpl)>>
  `LENGTH ys = vw` by metis_tac[row_ok_LENGTH]>>
  xapp_spec (Q.ISPEC`NUM` ARRAY_OF_subvector_spec)>>
  xsimpl>>
  qexistsl_tac [`emp`,`ys`,`vw`]>>
  simp[TAKE_LENGTH_TOO_LONG]>>
  xsimpl>>
  metis_tac[]
QED

(*** The row of a node, in the array a ***)

(* The frozen index of the occurrences *)
Overload INDEX = ``λposv negv ps qs.
  ARRAY_OF (VECTOR_TYPE (PAIR_TYPE NUM NUM)) posv (MAP Vector ps) *
  ARRAY_OF (VECTOR_TYPE (PAIR_TYPE NUM NUM)) negv (MAP Vector qs)``

(* Numbers i to n-1 of a become x *)
Quote add_cakeml:
  fun fill_row a i n x =
    if Unsafe.Arith.eqWitness i n a then ()
    else (Unsafe.update a i x; fill_row a (Unsafe.Arith.addWitness i 1 a) n x)
End

Theorem fill_row_spec:
  ∀i iv xs.
  NUM i iv ∧ NUM n nv ∧ NUM x xv ∧ i ≤ n ∧ n ≤ LENGTH xs
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "fill_row" (get_ml_prog_state()))
    [av; iv; nv; xv]
    (ARRAY_OF NUM av xs)
    (POSTv uv. &UNIT_TYPE () uv *
      ARRAY_OF NUM av (TAKE i xs ++ REPLICATE (n - i) x ++ DROP n xs))
Proof
  completeInduct_on`n - i`>>
  rw[]>>
  xcf "fill_row" (get_ml_prog_state ())>>
  xlet_auto_spec (SOME (Q.ISPEC`NUM` num_eq_arr_spec))
  >- xsimpl>>
  xif
  >- (
    xcon>>
    gvs[]>>
    xsimpl)>>
  xlet_auto_spec (SOME (Q.ISPEC`NUM` ARRAY_OF_unsafe_update_spec))
  >- xsimpl>>
  xlet_auto_spec (SOME (Q.ISPEC`NUM` num_add_arr_spec))
  >- xsimpl>>
  first_x_assum (qspec_then `n - (i + 1)` mp_tac)>>
  impl_tac >- simp[]>>
  disch_then (qspecl_then [`n`,`i + 1`] mp_tac)>>
  simp[]>>
  disch_then drule>>
  disch_then (qspec_then `LUPDATE x i xs` mp_tac)>>
  simp[]>>
  strip_tac>>
  `TAKE (i + 1) (LUPDATE x i xs) ++ REPLICATE (n - (i + 1)) x ++
      DROP n (LUPDATE x i xs) =
    TAKE i xs ++ REPLICATE (n - i) x ++ DROP n xs` by (
    rw[LIST_EQ_REWRITE,EL_APPEND_EQN,EL_TAKE,EL_DROP,EL_LUPDATE,
      EL_REPLICATE]>>
    gvs[])>>
  gvs[]>>
  xapp>>
  xsimpl
QED

Quote add_cakeml:
  fun set_occs a occs i =
    if Unsafe.Arith.leWitness (Vector.length occs) i occs then ()
    else
      case Unsafe.vsub occs i of (w,m) =>
        (Unsafe.update a w (bit_or (Unsafe.sub a w) m);
         set_occs a occs (Unsafe.Arith.addWitness i 1 occs))
End

Theorem set_occs_spec:
  ∀i iv xs J.
  VECTOR_TYPE (PAIR_TYPE NUM NUM) (Vector occs) ov ∧ NUM i iv ∧
  i ≤ LENGTH occs ∧ row_ok vw w xs V J ∧
  EVERY (λ(k,m). vw ≤ k ∧ k < w ∧ m < 2 ** 30) occs
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "set_occs" (get_ml_prog_state()))
    [av; ov; iv]
    (ARRAY_OF NUM av xs)
    (POSTv uv. &UNIT_TYPE () uv * SEP_EXISTS ys.
      ARRAY_OF NUM av ys *
      &row_ok vw w ys V (J ∪ occ_clauses vw (DROP i occs)))
Proof
  completeInduct_on`LENGTH occs - i`>>
  rw[]>>
  xcf "set_occs" (get_ml_prog_state ())>>
  xlet_autop>>
  xlet_auto_spec (SOME num_le_vec_spec)
  >- (
    xsimpl>>
    simp[length_def])>>
  xif
  >- (
    xcon>>
    xsimpl>>
    gvs[length_def,DROP_LENGTH_TOO_LONG,occ_clauses_NIL]>>
    first_assum (irule_at Any)>>
    xsimpl)>>
  `i < length (Vector occs)` by fs[]>>
  xlet_auto
  >- (
    xsimpl>>
    simp[UnsafeProgTheory.vsub_pre_def])>>
  Cases_on`EL i occs`>>
  rename1`EL i occs = (k,m)`>>
  fs[length_def,sub_def,PAIR_TYPE_def]>>
  xmatch>>
  imp_res_tac row_ok_LENGTH>>
  `vw ≤ k ∧ k < w ∧ m < 2 ** 30` by (
    fs[EVERY_EL]>>
    first_x_assum drule>>
    simp[])>>
  `EL k xs < 2 ** 30` by metis_tac[row_ok_EL]>>
  `row_ok vw w (LUPDATE (smallnum_or (EL k xs) m) k xs) V
    (J ∪ occ_clauses vw [(k,m)])` by metis_tac[row_ok_occ]>>
  xlet_auto_spec (SOME (Q.ISPEC`NUM` ARRAY_OF_unsafe_sub_spec))
  >- xsimpl>>
  xlet_autop>>
  xlet_auto_spec (SOME (Q.ISPEC`NUM` ARRAY_OF_unsafe_update_spec))
  >- xsimpl>>
  xlet_auto_spec (SOME num_add_vec_spec)
  >- (
    xsimpl>>
    simp[length_def])>>
  first_x_assum (qspec_then `LENGTH occs - (i + 1)` mp_tac)>>
  impl_tac >- simp[]>>
  disch_then (qspecl_then [`occs`,`i + 1`] mp_tac)>>
  simp[]>>
  disch_then drule>>
  disch_then drule>>
  strip_tac>>
  xapp>>
  `occ_clauses vw (DROP i occs) =
    occ_clauses vw [(k,m)] ∪ occ_clauses vw (DROP (i + 1) occs)` by
    metis_tac[DROP_EL_CONS,occ_clauses_CONS]>>
  simp[UNION_ASSOC]>>
  xsimpl
QED

(* Variable v is bit b of number w. clash collects the bits of variables that
  were already set. *)
Quote add_cakeml:
  fun set_var a v clash =
    let val w = Unsafe.Arith.divWitness v 30 a
        val b = Unsafe.Arith.subWitness v (Unsafe.Arith.mulWitness 30 w a) a
        val m = Unsafe.vsub bit_masks b
        val x = Unsafe.sub a w in
      (Unsafe.update a w (bit_or x m); bit_or clash (bit_and x m))
    end
End

Theorem set_var_spec:
  NUM v vv ∧ NUM clash cv ∧ clash < 2 ** 30 ∧
  row_ok vw w xs V J ∧ v DIV 30 < vw
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "set_var" (get_ml_prog_state()))
    [av; vv; cv]
    (ARRAY_OF NUM av xs)
    (POSTv cv'. SEP_EXISTS ys clash'.
      ARRAY_OF NUM av ys *
      &(NUM clash' cv' ∧ clash' < 2 ** 30 ∧ row_ok vw w ys (v INSERT V) J ∧
        (clash' = 0 ⇔ clash = 0 ∧ v ∉ V)))
Proof
  rw[]>>
  xcf "set_var" (get_ml_prog_state ())>>
  imp_res_tac row_ok_LENGTH>>
  `EL (v DIV 30) xs < 2 ** 30 ∧ bit_mask v < 2 ** 30` by
    metis_tac[row_ok_EL,bit_mask_lt,LESS_LESS_EQ_TRANS]>>
  drule_all row_ok_var>>
  strip_tac>>
  `v < 30 * vw` by gvs[DIV_LT_X]>>
  `30 * (v DIV 30) ≤ v ∧ v - 30 * (v DIV 30) = v MOD 30` by
    intLib.ARITH_TAC>>
  `v MOD 30 < 30` by simp[]>>
  `smallnum_and (EL (v DIV 30) xs) (bit_mask v) < 2 ** 30` by
    metis_tac[smallnum_and_lt]>>
  assume_tac (fetch "-" "bit_masks_v_thm")>>
  xlet_auto_spec (SOME (Q.ISPEC`NUM` num_div_arr_spec))
  >- xsimpl>>
  xlet_auto_spec (SOME (Q.ISPEC`NUM` num_mul_arr_spec))
  >- xsimpl>>
  xlet_auto_spec (SOME (Q.ISPEC`NUM` num_sub_arr_spec))
  >- xsimpl>>
  xlet_auto
  >- (
    xsimpl>>
    simp[UnsafeProgTheory.vsub_pre_def,bit_masks_def,length_def])>>
  fs[GSYM bit_mask_def]>>
  xlet_auto_spec (SOME (Q.ISPEC`NUM` ARRAY_OF_unsafe_sub_spec))
  >- xsimpl>>
  xlet_autop>>
  xlet_auto_spec (SOME (Q.ISPEC`NUM` ARRAY_OF_unsafe_update_spec))
  >- xsimpl>>
  xlet_autop>>
  xapp>>
  xsimpl>>
  qexistsl_tac [`smallnum_and (EL (v DIV 30) xs) (bit_mask v)`,`clash`]>>
  simp[]>>
  rw[]>>
  qexistsl_tac [
    `LUPDATE (smallnum_or (EL (v DIV 30) xs) (bit_mask v)) (v DIV 30) xs`,
    `smallnum_or clash (smallnum_and (EL (v DIV 30) xs) (bit_mask v))`]>>
  xsimpl>>
  metis_tac[smallnum_or_lt,smallnum_or_eq_0,EVAL ``2n ** 30``]
QED

Quote add_cakeml:
  fun set_lits a pos neg ls clash =
    case ls of
      [] => clash
    | (l::ls) =>
      (case l of
        Pos v =>
          (set_occs a (Array.sub pos v) 0;
           set_lits a pos neg ls (set_var a v clash))
      | Neg v =>
          (set_occs a (Array.sub neg v) 0;
           set_lits a pos neg ls (set_var a v clash)))
End

Theorem set_lits_spec:
  ∀ls lsv xs V J clash cv.
  LIST_TYPE (CNF_LIT_TYPE NUM) ls lsv ∧ NUM clash cv ∧ clash < 2 ** 30 ∧
  row_ok vw w xs V J ∧ occ_index vw w cs nv ps qs ∧ lits_ok nv ls ∧
  nv DIV 30 < vw
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "set_lits" (get_ml_prog_state()))
    [av; posv; negv; lsv; cv]
    (ARRAY_OF NUM av xs * INDEX posv negv ps qs)
    (POSTv cv'. SEP_EXISTS ys clash'.
      ARRAY_OF NUM av ys * INDEX posv negv ps qs *
      &(NUM clash' cv' ∧ clash' < 2 ** 30 ∧
        row_ok vw w ys (V ∪ set (MAP var_lit ls))
          (J ∪ BIGUNION (set (MAP (lit_clauses vw ps qs) ls))) ∧
        (clash' = 0 ⇒
          clash = 0 ∧ all_disjoint (MAP (λl. {var_lit l}) ls) ∧
          DISJOINT V (set (MAP var_lit ls)))))
Proof
  Induct>>
  rw[]>>
  xcf "set_lits" (get_ml_prog_state ())>>
  gvs[LIST_TYPE_def]>>
  xmatch
  >- (
    xvar>>
    xsimpl>>
    rpt (first_assum (irule_at Any))>>
    simp[all_disjoint_CONS]>>
    xsimpl)>>
  rename1`lits_ok nv (l::ls)`>>
  `occs_ok vw w cs l (occ_of ps qs l) ∧ var_lit l < LENGTH ps ∧
    var_lit l < LENGTH qs ∧ lits_ok nv ls` by (
    fs[lits_ok_def]>>
    drule_all occ_index_occ_of>>
    fs[occ_index_def])>>
  `var_lit l DIV 30 < vw` by (
    irule LESS_EQ_LESS_TRANS>>
    first_assum (irule_at Any)>>
    irule DIV_LE_MONOTONE>>
    fs[lits_ok_def])>>
  Cases_on`l`>>
  fs[CNF_LIT_TYPE_def,occ_of_def]>>
  xmatch
  >- (
    xlet`POSTv v. INDEX posv negv ps qs * ARRAY_OF NUM av xs *
      &VECTOR_TYPE (PAIR_TYPE NUM NUM) (Vector (EL a ps)) v`
    >- (
      xapp_spec (Q.ISPEC`VECTOR_TYPE (PAIR_TYPE NUM NUM)` ARRAY_OF_sub_spec)>>
      qexistsl_tac [`ARRAY_OF NUM av xs *
        ARRAY_OF (VECTOR_TYPE (PAIR_TYPE NUM NUM)) negv (MAP Vector qs)`,
        `MAP Vector ps`,`a`]>>
      xsimpl>>
      simp[EL_MAP])>>
    xlet`POSTv uv. SEP_EXISTS ys. ARRAY_OF NUM av ys * INDEX posv negv ps qs *
      &row_ok vw w ys V (J ∪ lit_clauses vw ps qs (Pos a))`
    >- (
      xapp>>
      qexistsl_tac [`INDEX posv negv ps qs`,`xs`,`w`,`vw`,`EL a ps`,`0`,
        `V`,`J`]>>
      fs[occs_ok_def,lit_clauses_def,occ_of_def]>>
      xsimpl>>
      rw[]>>
      first_assum (irule_at Any)>>
      xsimpl)>>
    xlet`POSTv cv1. SEP_EXISTS zs clash1.
      ARRAY_OF NUM av zs * INDEX posv negv ps qs *
      &(NUM clash1 cv1 ∧ clash1 < 2 ** 30 ∧
        row_ok vw w zs (a INSERT V) (J ∪ lit_clauses vw ps qs (Pos a)) ∧
        (clash1 = 0 ⇔ clash = 0 ∧ a ∉ V))`
    >- (
      xapp>>
      qexistsl_tac [`INDEX posv negv ps qs`,`ys`,`w`,`vw`,`a`,`clash`,`V`,
        `J ∪ lit_clauses vw ps qs (Pos a)`]>>
      simp[]>>
      xsimpl>>
      rw[]>>
      rpt (first_assum (irule_at Any))>>
      xsimpl)>>
    first_x_assum drule>>
    rpt (disch_then drule)>>
    strip_tac>>
    xapp>>
    qexists_tac`emp`>>
    `(a INSERT V) ∪ set (MAP var_lit ls) =
      V ∪ (a INSERT set (MAP var_lit ls))` by (
      simp[EXTENSION]>>
      metis_tac[])>>
    gvs[UNION_ASSOC]>>
    xsimpl>>
    qx_genl_tac [`rv`,`us`,`c`]>>
    strip_tac>>
    qexistsl_tac [`us`,`c`]>>
    simp[]>>
    xsimpl>>
    rw[]>>
    fs[all_disjoint_CONS,MEM_MAP,PULL_EXISTS]>>
    metis_tac[])>>
  xlet`POSTv v. INDEX posv negv ps qs * ARRAY_OF NUM av xs *
    &VECTOR_TYPE (PAIR_TYPE NUM NUM) (Vector (EL a qs)) v`
  >- (
    xapp_spec (Q.ISPEC`VECTOR_TYPE (PAIR_TYPE NUM NUM)` ARRAY_OF_sub_spec)>>
    qexistsl_tac [`ARRAY_OF NUM av xs *
      ARRAY_OF (VECTOR_TYPE (PAIR_TYPE NUM NUM)) posv (MAP Vector ps)`,
      `MAP Vector qs`,`a`]>>
    xsimpl>>
    simp[EL_MAP])>>
  xlet`POSTv uv. SEP_EXISTS ys. ARRAY_OF NUM av ys * INDEX posv negv ps qs *
    &row_ok vw w ys V (J ∪ lit_clauses vw ps qs (Neg a))`
  >- (
    xapp>>
    qexistsl_tac [`INDEX posv negv ps qs`,`xs`,`w`,`vw`,`EL a qs`,`0`,
      `V`,`J`]>>
    fs[occs_ok_def,lit_clauses_def,occ_of_def]>>
    xsimpl>>
    rw[]>>
    first_assum (irule_at Any)>>
    xsimpl)>>
  xlet`POSTv cv1. SEP_EXISTS zs clash1.
    ARRAY_OF NUM av zs * INDEX posv negv ps qs *
    &(NUM clash1 cv1 ∧ clash1 < 2 ** 30 ∧
      row_ok vw w zs (a INSERT V) (J ∪ lit_clauses vw ps qs (Neg a)) ∧
      (clash1 = 0 ⇔ clash = 0 ∧ a ∉ V))`
  >- (
    xapp>>
    qexistsl_tac [`INDEX posv negv ps qs`,`ys`,`w`,`vw`,`a`,`clash`,`V`,
      `J ∪ lit_clauses vw ps qs (Neg a)`]>>
    simp[]>>
    xsimpl>>
    rw[]>>
    rpt (first_assum (irule_at Any))>>
    xsimpl)>>
  first_x_assum drule>>
  rpt (disch_then drule)>>
  strip_tac>>
  xapp>>
  qexists_tac`emp`>>
  `(a INSERT V) ∪ set (MAP var_lit ls) =
    V ∪ (a INSERT set (MAP var_lit ls))` by (
    simp[EXTENSION]>>
    metis_tac[])>>
  gvs[UNION_ASSOC]>>
  xsimpl>>
  qx_genl_tac [`rv`,`us`,`c`]>>
  strip_tac>>
  qexistsl_tac [`us`,`c`]>>
  simp[]>>
  xsimpl>>
  rw[]>>
  fs[all_disjoint_CONS,MEM_MAP,PULL_EXISTS]>>
  metis_tac[]
QED

Quote add_cakeml:
  fun set_frees a fs clash =
    case fs of
      [] => clash
    | (f::fs) => set_frees a fs (set_var a f clash)
End

Theorem set_frees_spec:
  ∀fs fsv xs V clash cv.
  LIST_TYPE NUM fs fsv ∧ NUM clash cv ∧ clash < 2 ** 30 ∧
  row_ok vw w xs V J ∧ EVERY (λf. f DIV 30 < vw) fs
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "set_frees" (get_ml_prog_state()))
    [av; fsv; cv]
    (ARRAY_OF NUM av xs)
    (POSTv cv'. SEP_EXISTS ys clash'.
      ARRAY_OF NUM av ys *
      &(NUM clash' cv' ∧ clash' < 2 ** 30 ∧ row_ok vw w ys (V ∪ set fs) J ∧
        (clash' = 0 ⇒
          clash = 0 ∧ all_disjoint (MAP (λv. {v}) fs) ∧
          DISJOINT V (set fs))))
Proof
  Induct>>
  rw[]>>
  xcf "set_frees" (get_ml_prog_state ())>>
  gvs[LIST_TYPE_def]>>
  xmatch
  >- (
    xvar>>
    xsimpl>>
    rpt (first_assum (irule_at Any))>>
    simp[all_disjoint_CONS]>>
    xsimpl)>>
  xlet_autop>>
  first_x_assum drule>>
  rpt (disch_then drule)>>
  strip_tac>>
  xapp>>
  xsimpl>>
  rw[]>>
  rename1`row_ok vw w zs (_ ∪ set fs) J`>>
  qexists_tac`zs`>>
  `(h INSERT V) ∪ set fs = V ∪ (h INSERT set fs)` by (
    simp[EXTENSION]>>
    metis_tac[])>>
  gvs[]>>
  xsimpl>>
  rw[]>>
  fs[all_disjoint_CONS,MEM_MAP,PULL_EXISTS]>>
  metis_tac[]
QED

(* The variables of a child *)
Quote add_cakeml:
  fun join_vars a row i vw clash =
    if Unsafe.Arith.eqWitness i vw a then clash
    else
      let val x = Unsafe.sub a i
          val y = Unsafe.vsub row i in
        (Unsafe.update a i (bit_or x y);
         join_vars a row (Unsafe.Arith.addWitness i 1 a) vw
           (bit_or clash (bit_and x y)))
      end
End

Theorem join_vars_spec:
  ∀i iv xs V clash cv.
  VECTOR_TYPE NUM (Vector ys) rv ∧ NUM i iv ∧ NUM vw vwv ∧
  NUM clash cv ∧ clash < 2 ** 30 ∧ i ≤ vw ∧
  row_ok vw w xs V J ∧ row_ok vw w ys Vr Jr
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "join_vars" (get_ml_prog_state()))
    [av; rv; iv; vwv; cv]
    (ARRAY_OF NUM av xs)
    (POSTv cv'. SEP_EXISTS zs c.
      ARRAY_OF NUM av zs *
      &(NUM c cv' ∧ c < 2 ** 30 ∧
        row_ok vw w zs (V ∪ {x | x ∈ Vr ∧ i ≤ x DIV 30}) J ∧
        (c = 0 ⇒ clash = 0 ∧ DISJOINT V {x | x ∈ Vr ∧ i ≤ x DIV 30})))
Proof
  completeInduct_on`vw - i`>>
  rw[]>>
  xcf "join_vars" (get_ml_prog_state ())>>
  xlet_auto_spec (SOME (Q.ISPEC`NUM` num_eq_arr_spec))
  >- (
    imp_res_tac row_ok_LENGTH>>
    xsimpl>>
    simp[])>>
  xif
  >- (
    xvar>>
    gvs[]>>
    `{x | x ∈ Vr ∧ i ≤ x DIV 30} = {}` by (
      simp[EXTENSION]>>
      metis_tac[row_ok_bounds,NOT_LESS])>>
    xsimpl>>
    rpt (first_assum (irule_at Any))>>
    simp[]>>
    xsimpl)>>
  imp_res_tac row_ok_LENGTH>>
  `i < vw` by fs[]>>
  `i < length (Vector ys)` by simp[length_def]>>
  `EL i xs < 2 ** 30 ∧ EL i ys < 2 ** 30` by
    metis_tac[row_ok_EL,LESS_LESS_EQ_TRANS]>>
  `smallnum_and (EL i xs) (EL i ys) < 2 ** 30` by
    metis_tac[smallnum_and_lt]>>
  `smallnum_or clash (smallnum_and (EL i xs) (EL i ys)) < 2 ** 30` by (
    irule smallnum_or_lt>>
    simp[])>>
  `row_ok vw w (LUPDATE (smallnum_or (EL i xs) (EL i ys)) i xs)
      (V ∪ {x | x ∈ Vr ∧ x DIV 30 = i}) J ∧
    (smallnum_and (EL i xs) (EL i ys) = 0 ⇔
      DISJOINT V {x | x ∈ Vr ∧ x DIV 30 = i})` by
    metis_tac[row_ok_join_vars]>>
  xlet_auto_spec (SOME (Q.ISPEC`NUM` ARRAY_OF_unsafe_sub_spec))
  >- xsimpl>>
  xlet_auto
  >- (
    xsimpl>>
    simp[UnsafeProgTheory.vsub_pre_def])>>
  fs[sub_def]>>
  xlet_autop>>
  xlet_auto_spec (SOME (Q.ISPEC`NUM` ARRAY_OF_unsafe_update_spec))
  >- xsimpl>>
  xlet_autop>>
  xlet_autop>>
  xlet_auto_spec (SOME (Q.ISPEC`NUM` num_add_arr_spec))
  >- xsimpl>>
  `V ∪ {x | x ∈ Vr ∧ x DIV 30 = i} ∪ {x | x ∈ Vr ∧ i + 1 ≤ x DIV 30} =
    V ∪ {x | x ∈ Vr ∧ i ≤ x DIV 30}` by (
    rw[EXTENSION]>>
    Cases_on`x ∈ V`>>
    Cases_on`x ∈ Vr`>>
    simp[])>>
  first_x_assum (qspec_then `vw - (i + 1)` mp_tac)>>
  impl_tac >- simp[]>>
  disch_then (qspecl_then [`vw`,`i + 1`] mp_tac)>>
  impl_tac >- simp[]>>
  rename1`NUM (i + 1) iv1`>>
  rename1`NUM (smallnum_or clash _) cv1`>>
  disch_then (qspecl_then [`iv1`,
    `LUPDATE (smallnum_or (EL i xs) (EL i ys)) i xs`,
    `V ∪ {x | x ∈ Vr ∧ x DIV 30 = i}`,
    `smallnum_or clash (smallnum_and (EL i xs) (EL i ys))`,`cv1`] mp_tac)>>
  impl_tac >- simp[]>>
  strip_tac>>
  xapp>>
  xsimpl>>
  qx_genl_tac [`rv'`,`us`,`c`]>>
  strip_tac>>
  qexistsl_tac [`us`,`c`]>>
  gvs[]>>
  xsimpl>>
  strip_tac>>
  gvs[smallnum_or_eq_0]>>
  fs[IN_DISJOINT]>>
  qx_gen_tac`x`>>
  `i ≤ x DIV 30 ⇒ x DIV 30 = i ∨ i + 1 ≤ x DIV 30` by simp[]>>
  metis_tac[]
QED

(* The clauses of a child *)
Quote add_cakeml:
  fun join_clauses a row i w =
    if Unsafe.Arith.eqWitness i w a then ()
    else
      (Unsafe.update a i (bit_or (Unsafe.sub a i) (Unsafe.vsub row i));
       join_clauses a row (Unsafe.Arith.addWitness i 1 a) w)
End

Theorem join_clauses_spec:
  ∀i iv xs J.
  VECTOR_TYPE NUM (Vector ys) rv ∧ NUM i iv ∧ NUM w wv ∧
  vw ≤ i ∧ i ≤ w ∧
  row_ok vw w xs V J ∧ row_ok vw w ys Vr Jr
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "join_clauses" (get_ml_prog_state()))
    [av; rv; iv; wv]
    (ARRAY_OF NUM av xs)
    (POSTv uv. &UNIT_TYPE () uv * SEP_EXISTS zs.
      ARRAY_OF NUM av zs *
      &row_ok vw w zs V (J ∪ {j | j ∈ Jr ∧ i ≤ vw + j DIV 30}))
Proof
  completeInduct_on`w - i`>>
  rw[]>>
  xcf "join_clauses" (get_ml_prog_state ())>>
  xlet_auto_spec (SOME (Q.ISPEC`NUM` num_eq_arr_spec))
  >- (
    imp_res_tac row_ok_LENGTH>>
    xsimpl>>
    simp[])>>
  xif
  >- (
    xcon>>
    gvs[]>>
    `{j | j ∈ Jr ∧ i ≤ vw + j DIV 30} = {}` by (
      simp[EXTENSION]>>
      metis_tac[row_ok_bounds,NOT_LESS])>>
    xsimpl>>
    first_assum (irule_at Any)>>
    xsimpl)>>
  imp_res_tac row_ok_LENGTH>>
  `i < w` by fs[]>>
  `i < length (Vector ys)` by simp[length_def]>>
  `EL i xs < 2 ** 30 ∧ EL i ys < 2 ** 30` by metis_tac[row_ok_EL]>>
  `row_ok vw w (LUPDATE (smallnum_or (EL i xs) (EL i ys)) i xs) V
      (J ∪ {j | j ∈ Jr ∧ vw + j DIV 30 = i})` by
    metis_tac[row_ok_join_clauses]>>
  xlet_auto
  >- (
    xsimpl>>
    simp[UnsafeProgTheory.vsub_pre_def])>>
  xlet_auto_spec (SOME (Q.ISPEC`NUM` ARRAY_OF_unsafe_sub_spec))
  >- xsimpl>>
  fs[sub_def]>>
  xlet_autop>>
  xlet_auto_spec (SOME (Q.ISPEC`NUM` ARRAY_OF_unsafe_update_spec))
  >- xsimpl>>
  xlet_auto_spec (SOME (Q.ISPEC`NUM` num_add_arr_spec))
  >- xsimpl>>
  `J ∪ {j | j ∈ Jr ∧ vw + j DIV 30 = i} ∪
      {j | j ∈ Jr ∧ i + 1 ≤ vw + j DIV 30} =
    J ∪ {j | j ∈ Jr ∧ i ≤ vw + j DIV 30}` by (
    rw[EXTENSION]>>
    Cases_on`x ∈ J`>>
    Cases_on`x ∈ Jr`>>
    simp[])>>
  first_x_assum (qspec_then `w - (i + 1)` mp_tac)>>
  impl_tac >- simp[]>>
  disch_then (qspecl_then [`w`,`i + 1`] mp_tac)>>
  impl_tac >- simp[]>>
  rename1`NUM (i + 1) iv1`>>
  disch_then (qspecl_then [`iv1`,
    `LUPDATE (smallnum_or (EL i xs) (EL i ys)) i xs`,
    `J ∪ {j | j ∈ Jr ∧ vw + j DIV 30 = i}`] mp_tac)>>
  impl_tac >- simp[]>>
  strip_tac>>
  xapp>>
  gvs[]>>
  xsimpl
QED

Definition node_error_def:
  node_error (n:num) s =
  concat [«c Node »; toString (&n:int); « of the circuit »; s; «\n»]
End

val res = cml_trans node_error_def;

Overload VALS = ``ARRAY_OF (PAIR_TYPE (VECTOR_TYPE NUM) NUM)``

(* vals has a row and a count for each node, or an empty row *)
Quote add_cakeml:
  fun join_children self a cs vals vw w clash n =
    case cs of
      [] => (clash,n)
    | (c::cs) =>
      case Array.sub vals c of (row,k) =>
      if Vector.length row = w then
        let val clash = join_vars a row 0 vw clash
            val u = join_clauses a row vw w in
          join_children self a cs vals vw w clash (n * k)
        end
      else raise Fail (node_error self "uses a node that was dropped")
End

Theorem join_children_spec:
  ∀cs csv xs V J clash cv n nv.
  LIST_TYPE NUM cs csv ∧ NUM self selfv ∧ NUM vw vwv ∧ NUM w wv ∧
  NUM clash cv ∧ clash < 2 ** 30 ∧ NUM n nv ∧
  row_ok vw w xs V J ∧ rows_ok vw w vals ∧ EVERY (λc. c < LENGTH vals) cs
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "join_children" (get_ml_prog_state()))
    [selfv; av; csv; valsv; vwv; wv; cv; nv]
    (ARRAY_OF NUM av xs * VALS valsv vals)
    (POSTve
      (λrv. SEP_EXISTS ys c.
        ARRAY_OF NUM av ys * VALS valsv vals *
        &(PAIR_TYPE NUM NUM
            (c, n * FOLDR (λc m. child_count vals c * m) 1 cs) rv ∧
          c < 2 ** 30 ∧
          EVERY (λc. LENGTH (child_row vals c) = w) cs ∧
          row_ok vw w ys
            (V ∪ BIGUNION (set (MAP (child_vars vw vals) cs)))
            (J ∪ BIGUNION (set (MAP (child_clauses vw vals) cs))) ∧
          (c = 0 ⇒
            clash = 0 ∧ all_disjoint (MAP (child_vars vw vals) cs) ∧
            DISJOINT V (BIGUNION (set (MAP (child_vars vw vals) cs))))))
      (λe. SEP_EXISTS ys.
        ARRAY_OF NUM av ys * VALS valsv vals *
        &(Fail_exn e ∧ LENGTH ys = w)))
Proof
  Induct>>
  rw[]>>
  xcf "join_children" (get_ml_prog_state ())>>
  gvs[LIST_TYPE_def]>>
  xmatch
  >- (
    xcon>>
    xsimpl>>
    rpt (first_assum (irule_at Any))>>
    simp[PAIR_TYPE_def,all_disjoint_CONS]>>
    xsimpl)>>
  rename1`c < LENGTH vals`>>
  xlet_auto_spec (SOME (Q.ISPEC`PAIR_TYPE (VECTOR_TYPE NUM) NUM`
    ARRAY_OF_sub_spec))
  >- xsimpl>>
  `∃ys k. EL c vals = (Vector ys,k)` by (
    Cases_on`EL c vals`>>
    rename1`(row,k)`>>
    Cases_on`row`>>
    simp[])>>
  `child_row vals c = ys ∧ child_count vals c = k` by
    simp[child_row_def,child_count_def,toList_thm]>>
  gvs[PAIR_TYPE_def]>>
  xmatch>>
  xlet_autop>>
  xlet_autop>>
  reverse xif
  >- (
    xlet_autop>>
    xlet_autop>>
    xraise>>
    xsimpl>>
    metis_tac[Fail_exn_def,row_ok_LENGTH,ARRAY_OF_refl])>>
  fs[length_def]>>
  `row_ok vw w (child_row vals c) (child_vars vw vals c)
    (child_clauses vw vals c)` by fs[rows_ok_def]>>
  `vw ≤ w` by metis_tac[row_ok_LENGTH]>>
  xlet`POSTv cv1. SEP_EXISTS zs c1.
    ARRAY_OF NUM av zs * VALS valsv vals *
    &(NUM c1 cv1 ∧ c1 < 2 ** 30 ∧
      row_ok vw w zs (V ∪ child_vars vw vals c) J ∧
      (c1 = 0 ⇒ clash = 0 ∧ DISJOINT V (child_vars vw vals c)))`
  >- (
    xapp>>
    qexistsl_tac [`VALS valsv vals`,`xs`,`w`,`vw`,`0`,`clash`,
      `child_vars vw vals c`,`V`,`J`]>>
    simp[]>>
    rpt (first_assum (irule_at Any))>>
    xsimpl>>
    qx_genl_tac [`v`,`zs`,`c1`]>>
    strip_tac>>
    qexistsl_tac [`zs`,`c1`]>>
    simp[]>>
    xsimpl)>>
  xlet`POSTv uv. SEP_EXISTS zs1.
    ARRAY_OF NUM av zs1 * VALS valsv vals *
    &(row_ok vw w zs1 (V ∪ child_vars vw vals c)
      (J ∪ child_clauses vw vals c))`
  >- (
    xapp>>
    qexistsl_tac [`VALS valsv vals`,`zs`,`w`,`vw`,`vw`,
      `V ∪ child_vars vw vals c`,`child_clauses vw vals c`,`J`]>>
    simp[]>>
    rpt (first_assum (irule_at Any))>>
    xsimpl>>
    rw[]>>
    first_assum (irule_at Any)>>
    xsimpl)>>
  xlet_autop>>
  first_x_assum drule>>
  disch_then (qspecl_then [`zs1`,`V ∪ child_vars vw vals c`,
    `J ∪ child_clauses vw vals c`,`c1`,`cv1`,`n * child_count vals c`]
    mp_tac)>>
  simp[]>>
  disch_then drule>>
  strip_tac>>
  xapp>>
  qexists_tac`emp`>>
  xsimpl>>
  qx_genl_tac [`v`,`us`,`c2`]>>
  strip_tac>>
  qexistsl_tac [`us`,`c2`]>>
  gvs[UNION_ASSOC]>>
  xsimpl>>
  rw[]>>
  fs[all_disjoint_CONS,EVERY_MEM]>>
  metis_tac[]
QED

Theorem FOLDR_times_APPEND[local]:
  ∀xs ys.
    FOLDR (λx m. f x * m) 1 (xs ++ ys) =
    FOLDR (λx m. f x * m) 1 xs * FOLDR (λx m. f x * m) (1:num) ys
Proof
  Induct>>
  fs[MULT_ASSOC]
QED

(* Sets a to the row of the first child, or to zeros. Returns the other
  children, and the first child's count or 1. *)
Quote add_cakeml:
  fun first_child self a cs vals w =
    case cs of
      [] => (fill_row a 0 w 0; ([],1))
    | (c::cs) =>
      case Array.sub vals c of (row,k) =>
      if Vector.length row = w then (Array.copyVec row a 0; (cs,k))
      else raise Fail (node_error self "uses a node that was dropped")
End

Theorem first_child_spec:
  NUM self selfv ∧ LIST_TYPE NUM ds dsv ∧ NUM w wv ∧
  LENGTH xs = w ∧ vw ≤ w ∧ rows_ok vw w vals ∧
  EVERY (λc. c < LENGTH vals) ds
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "first_child" (get_ml_prog_state()))
    [selfv; av; dsv; valsv; wv]
    (ARRAY_OF NUM av xs * VALS valsv vals)
    (POSTve
      (λrv. SEP_EXISTS ys ts rs.
        ARRAY_OF NUM av ys * VALS valsv vals *
        &(PAIR_TYPE (LIST_TYPE NUM) NUM
            (rs, FOLDR (λc m. child_count vals c * m) 1 ts) rv ∧
          ts ++ rs = ds ∧
          EVERY (λc. LENGTH (child_row vals c) = w) ts ∧
          all_disjoint (MAP (child_vars vw vals) ts) ∧
          row_ok vw w ys (BIGUNION (set (MAP (child_vars vw vals) ts)))
            (BIGUNION (set (MAP (child_clauses vw vals) ts)))))
      (λe. SEP_EXISTS ys.
        ARRAY_OF NUM av ys * VALS valsv vals *
        &(Fail_exn e ∧ LENGTH ys = w)))
Proof
  rw[]>>
  xcf "first_child" (get_ml_prog_state ())>>
  qabbrev_tac`w = LENGTH xs`>>
  `NUM 0 (Litv (IntLit 0))` by simp[NUM_def,INT_def]>>
  namedCases_on`ds` ["","c rs"]>>
  gvs[LIST_TYPE_def]>>
  xmatch
  >- (
    xlet`POSTv uv. ARRAY_OF NUM av (REPLICATE w 0) * VALS valsv vals`
    >- (
      xapp>>
      qexistsl_tac [`VALS valsv vals`,`xs`,`0`,`w`,`0`]>>
      simp[Abbr`w`,DROP_LENGTH_TOO_LONG]>>
      xsimpl)>>
    xlet_autop>>
    xcon>>
    xsimpl>>
    qexists_tac`REPLICATE w 0`>>
    simp[PAIR_TYPE_def,LIST_TYPE_def,row_ok_zeros]>>
    xsimpl)>>
  xlet_auto_spec (SOME (Q.ISPEC`PAIR_TYPE (VECTOR_TYPE NUM) NUM`
    ARRAY_OF_sub_spec))
  >- xsimpl>>
  `∃ys k. EL c vals = (Vector ys,k)` by (
    Cases_on`EL c vals`>>
    rename1`(row,k)`>>
    Cases_on`row`>>
    simp[])>>
  `child_row vals c = ys ∧ child_count vals c = k` by
    simp[child_row_def,child_count_def,toList_thm]>>
  gvs[PAIR_TYPE_def]>>
  xmatch>>
  xlet_autop>>
  xlet_autop>>
  reverse xif
  >- (
    xlet_autop>>
    xlet_autop>>
    xraise>>
    xsimpl>>
    metis_tac[Fail_exn_def,ARRAY_OF_refl])>>
  fs[length_def]>>
  `row_ok vw w (child_row vals c) (child_vars vw vals c)
    (child_clauses vw vals c)` by fs[rows_ok_def]>>
  xlet`POSTv uv. ARRAY_OF NUM av (child_row vals c) * VALS valsv vals`
  >- (
    xapp_spec (Q.ISPEC`NUM` ARRAY_OF_copyVec_spec)>>
    qexistsl_tac [`VALS valsv vals`,`xs`,`child_row vals c`,`0`]>>
    simp[DROP_LENGTH_TOO_LONG]>>
    xsimpl)>>
  xcon>>
  xsimpl>>
  qexistsl_tac [`child_row vals c`,`[c]`,`rs`]>>
  simp[PAIR_TYPE_def,all_disjoint_CONS]>>
  xsimpl
QED

(* The row of a conjunction of children, literals and free variables; the
  result is its count *)
Quote add_cakeml:
  fun and_row self a cs ls fs xm vals pos neg vw w =
    case first_child self a cs vals w of (rest,k) =>
    case join_children self a rest vals vw w 0 k of (clash,n) =>
    let val clash = set_frees a fs (set_lits a pos neg ls clash) in
      if clash = 0 then double_shown xm fs n
      else raise Fail (node_error self "is not decomposable")
    end
End

Theorem and_row_spec:
  NUM self selfv ∧ LIST_TYPE NUM ds dsv ∧
  LIST_TYPE (CNF_LIT_TYPE NUM) ls lsv ∧ LIST_TYPE NUM fs fsv ∧
  VECTOR_TYPE NUM (Vector ms) xmv ∧ NUM vw vwv ∧ NUM w wv ∧
  row_ok vw vw ms X Jx ∧ rows_ok vw w vals ∧ occ_index vw w cs nv ps qs ∧
  LENGTH xs = w ∧ vw ≤ w ∧ nv DIV 30 < vw ∧
  EVERY (λc. c < LENGTH vals) ds ∧ lits_ok nv ls ∧ EVERY (λf. f ≤ nv) fs
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "and_row" (get_ml_prog_state()))
    [selfv; av; dsv; lsv; fsv; xmv; valsv; posv; negv; vwv; wv]
    (ARRAY_OF NUM av xs * VALS valsv vals * INDEX posv negv ps qs)
    (POSTve
      (λrv. SEP_EXISTS ys V J n.
        ARRAY_OF NUM av ys * VALS valsv vals * INDEX posv negv ps qs *
        &(NUM n rv ∧ row_ok vw w ys V J ∧
          and_row_ok vw w vals ps qs X ds ls fs V J n))
      (λe. SEP_EXISTS ys.
        ARRAY_OF NUM av ys * VALS valsv vals * INDEX posv negv ps qs *
        &(Fail_exn e ∧ LENGTH ys = w)))
Proof
  rw[]>>
  xcf "and_row" (get_ml_prog_state ())>>
  qabbrev_tac`w = LENGTH xs`>>
  `NUM 0 (Litv (IntLit 0))` by simp[NUM_def,INT_def]>>
  xlet`POSTve
    (λrv. SEP_EXISTS ys ts rs.
      ARRAY_OF NUM av ys * VALS valsv vals * INDEX posv negv ps qs *
      &(PAIR_TYPE (LIST_TYPE NUM) NUM
          (rs, FOLDR (λc m. child_count vals c * m) 1 ts) rv ∧
        ts ++ rs = ds ∧
        EVERY (λc. LENGTH (child_row vals c) = w) ts ∧
        all_disjoint (MAP (child_vars vw vals) ts) ∧
        row_ok vw w ys (BIGUNION (set (MAP (child_vars vw vals) ts)))
          (BIGUNION (set (MAP (child_clauses vw vals) ts)))))
    (λe. SEP_EXISTS ys.
      ARRAY_OF NUM av ys * VALS valsv vals * INDEX posv negv ps qs *
      &(Fail_exn e ∧ LENGTH ys = w))`
  >- (
    xapp>>
    qexistsl_tac [`INDEX posv negv ps qs`,`xs`,`w`,`vw`,`vals`,`ds`]>>
    simp[]>>
    rpt (first_assum (irule_at Any))>>
    xsimpl>>
    conj_tac
    >- (
      qx_genl_tac [`res`,`us`,`ts`,`rs`]>>
      strip_tac>>
      qexistsl_tac [`us`,`ts`,`rs`]>>
      simp[]>>
      xsimpl)>>
    metis_tac[ARRAY_OF_refl])
  >- xsimpl>>
  fs[PAIR_TYPE_def]>>
  xmatch>>
  xlet`POSTve
    (λrv. SEP_EXISTS ys1 c1.
      ARRAY_OF NUM av ys1 * VALS valsv vals * INDEX posv negv ps qs *
      &(PAIR_TYPE NUM NUM
          (c1, FOLDR (λc m. child_count vals c * m) 1 ds) rv ∧
        c1 < 2 ** 30 ∧
        EVERY (λc. LENGTH (child_row vals c) = w) ds ∧
        row_ok vw w ys1 (BIGUNION (set (MAP (child_vars vw vals) ds)))
          (BIGUNION (set (MAP (child_clauses vw vals) ds))) ∧
        (c1 = 0 ⇒ all_disjoint (MAP (child_vars vw vals) ds))))
    (λe. SEP_EXISTS ys.
      ARRAY_OF NUM av ys * VALS valsv vals * INDEX posv negv ps qs *
      &(Fail_exn e ∧ LENGTH ys = w))`
  >- (
    gvs[]>>
    `FOLDR (λc m. child_count vals c * m) 1 (ts ++ rs) =
      FOLDR (λc m. child_count vals c * m) 1 ts *
      FOLDR (λc m. child_count vals c * m) 1 rs` by
      rewrite_tac[FOLDR_times_APPEND]>>
    xapp>>
    qexistsl_tac [`INDEX posv negv ps qs`,`ys`,`w`,`vw`,`vals`,
      `FOLDR (λc m. child_count vals c * m) 1 ts`,`rs`,`0`,
      `BIGUNION (set (MAP (child_vars vw vals) ts))`,
      `BIGUNION (set (MAP (child_clauses vw vals) ts))`]>>
    fs[]>>
    rpt (first_assum (irule_at Any))>>
    xsimpl>>
    conj_tac
    >- (
      qx_genl_tac [`res`,`us`,`c1`]>>
      strip_tac>>
      qexistsl_tac [`us`,`c1`]>>
      fs[all_disjoint_APPEND]>>
      xsimpl)>>
    metis_tac[ARRAY_OF_refl])
  >- xsimpl>>
  fs[PAIR_TYPE_def]>>
  xmatch>>
  qabbrev_tac`V = BIGUNION (set (MAP (child_vars vw vals) ds))`>>
  qabbrev_tac`J = BIGUNION (set (MAP (child_clauses vw vals) ds))`>>
  xlet`POSTv cv. SEP_EXISTS ys2 c2.
    ARRAY_OF NUM av ys2 * VALS valsv vals * INDEX posv negv ps qs *
    &(NUM c2 cv ∧ c2 < 2 ** 30 ∧
      row_ok vw w ys2 (V ∪ set (MAP var_lit ls))
        (J ∪ BIGUNION (set (MAP (lit_clauses vw ps qs) ls))) ∧
      (c2 = 0 ⇒
        c1 = 0 ∧ all_disjoint (MAP (λl. {var_lit l}) ls) ∧
        DISJOINT V (set (MAP var_lit ls))))`
  >- (
    xapp>>
    qexistsl_tac [`VALS valsv vals`,`ys1`,`w`,`vw`,`qs`,`ps`,`ls`,
      `c1`,`V`,`J`]>>
    simp[]>>
    rpt (first_assum (irule_at Any))>>
    xsimpl>>
    qx_genl_tac [`res`,`us`,`c2`]>>
    strip_tac>>
    qexistsl_tac [`us`,`c2`]>>
    simp[]>>
    xsimpl)>>
  `EVERY (λf. f DIV 30 < vw) fs` by (
    fs[EVERY_MEM]>>
    rw[]>>
    `f DIV 30 ≤ nv DIV 30` by simp[DIV_LE_MONOTONE]>>
    simp[])>>
  xlet`POSTv cv. SEP_EXISTS ys3 c3.
    ARRAY_OF NUM av ys3 * VALS valsv vals * INDEX posv negv ps qs *
    &(NUM c3 cv ∧ c3 < 2 ** 30 ∧
      row_ok vw w ys3 (V ∪ set (MAP var_lit ls) ∪ set fs)
        (J ∪ BIGUNION (set (MAP (lit_clauses vw ps qs) ls))) ∧
      (c3 = 0 ⇒
        c2 = 0 ∧ all_disjoint (MAP (λv. {v}) fs) ∧
        DISJOINT (V ∪ set (MAP var_lit ls)) (set fs)))`
  >- (
    xapp>>
    qexistsl_tac [`VALS valsv vals * INDEX posv negv ps qs`,`ys2`,`w`,`vw`,
      `fs`,`c2`,`V ∪ set (MAP var_lit ls)`,
      `J ∪ BIGUNION (set (MAP (lit_clauses vw ps qs) ls))`]>>
    simp[]>>
    xsimpl>>
    qx_genl_tac [`res`,`us`,`c3`]>>
    strip_tac>>
    qexistsl_tac [`us`,`c3`]>>
    simp[]>>
    xsimpl)>>
  qpat_x_assum`row_ok vw w ys3 _ _` assume_tac>>
  xlet_autop>>
  reverse xif
  >- (
    rpt xlet_autop>>
    xraise>>
    xsimpl>>
    metis_tac[Fail_exn_def,row_ok_LENGTH,ARRAY_OF_refl])>>
  qabbrev_tac`k = FOLDR (λc m. m * child_count vals c) 1 ds`>>
  `double_shown_pre (Vector ms) fs k` by (
    irule double_shown_pre_thm>>
    fs[EVERY_MEM]>>
    metis_tac[get_bit_pre_thm])>>
  `double_shown (Vector ms) fs k =
    k * FOLDR (λv m. (if v ∈ X then 2 else 1) * m) 1 fs` by (
    irule double_shown_FOLDR>>
    fs[EVERY_MEM]>>
    metis_tac[get_bit_row])>>
  xapp>>
  xsimpl>>
  rpt (first_assum (irule_at Any))>>
  rw[]>>
  qexists_tac`ys3`>>
  xsimpl>>
  rpt (first_assum (irule_at Any))>>
  fs[and_row_ok_def,all_disjoint_APPEND,BIGUNION_singletons,
    Abbr`V`,Abbr`J`,Abbr`k`]>>
  fs[IN_DISJOINT,MEM_MAP,SF DNF_ss]>>
  metis_tac[]
QED

(* Joins the variables of an arc in t to a; both have the same shown ones *)
Quote add_cakeml:
  fun merge_vars self a t xm i vw =
    if Unsafe.Arith.eqWitness i vw a then ()
    else
      let val x = Unsafe.sub a i
          val y = Unsafe.sub t i
          val m = Unsafe.vsub xm i in
        if bit_and x m = bit_and y m then
          (Unsafe.update a i (bit_or x y);
           merge_vars self a t xm (Unsafe.Arith.addWitness i 1 a) vw)
        else raise Fail (node_error self "is not smooth")
      end
End

Theorem merge_vars_spec:
  ∀i iv xs V.
  NUM self selfv ∧ VECTOR_TYPE NUM (Vector ms) xmv ∧ NUM i iv ∧ NUM vw vwv ∧
  i ≤ vw ∧
  row_ok vw w xs V J ∧ row_ok vw w ys Vt Jt ∧ row_ok vw vw ms X Jx
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "merge_vars" (get_ml_prog_state()))
    [selfv; av; tv; xmv; iv; vwv]
    (ARRAY_OF NUM av xs * ARRAY_OF NUM tv ys)
    (POSTve
      (λuv. SEP_EXISTS zs.
        ARRAY_OF NUM av zs * ARRAY_OF NUM tv ys *
        &(UNIT_TYPE () uv ∧
          row_ok vw w zs (V ∪ {x | x ∈ Vt ∧ i ≤ x DIV 30}) J ∧
          ∀x. x ∈ X ∧ i ≤ x DIV 30 ⇒ (x ∈ V ⇔ x ∈ Vt)))
      (λe. SEP_EXISTS zs.
        ARRAY_OF NUM av zs * ARRAY_OF NUM tv ys *
        &(Fail_exn e ∧ LENGTH zs = w)))
Proof
  completeInduct_on`vw - i`>>
  rw[]>>
  xcf "merge_vars" (get_ml_prog_state ())>>
  xlet_auto_spec (SOME (Q.ISPEC`NUM` num_eq_arr_spec))
  >- (
    imp_res_tac row_ok_LENGTH>>
    xsimpl>>
    simp[])>>
  xif
  >- (
    xcon>>
    gvs[]>>
    `{x | x ∈ Vt ∧ i ≤ x DIV 30} = {}` by (
      simp[EXTENSION]>>
      metis_tac[row_ok_bounds,NOT_LESS])>>
    xsimpl>>
    first_assum (irule_at Any)>>
    xsimpl>>
    metis_tac[row_ok_bounds,NOT_LESS])>>
  imp_res_tac row_ok_LENGTH>>
  `i < vw ∧ i < w` by fs[]>>
  `i < length (Vector ms)` by simp[length_def]>>
  `EL i xs < 2 ** 30 ∧ EL i ys < 2 ** 30 ∧ EL i ms < 2 ** 30` by
    metis_tac[row_ok_EL]>>
  `row_ok vw w (LUPDATE (smallnum_or (EL i xs) (EL i ys)) i xs)
      (V ∪ {x | x ∈ Vt ∧ x DIV 30 = i}) J` by
    metis_tac[row_ok_join_vars]>>
  `smallnum_and (EL i xs) (EL i ms) = smallnum_and (EL i ys) (EL i ms) ⇔
    ∀x. x DIV 30 = i ∧ x ∈ X ⇒ (x ∈ V ⇔ x ∈ Vt)` by
    metis_tac[row_ok_same_shown]>>
  xlet_auto_spec (SOME (Q.ISPEC`NUM` ARRAY_OF_unsafe_sub_spec))
  >- xsimpl>>
  xlet_auto_spec (SOME (Q.ISPEC`NUM` ARRAY_OF_unsafe_sub_spec))
  >- xsimpl>>
  xlet_auto
  >- (
    xsimpl>>
    simp[UnsafeProgTheory.vsub_pre_def])>>
  fs[sub_def]>>
  xlet_autop>>
  xlet_autop>>
  xlet_autop>>
  reverse xif
  >- (
    rpt xlet_autop>>
    xraise>>
    xsimpl>>
    metis_tac[Fail_exn_def,ARRAY_OF_refl])>>
  xlet_autop>>
  xlet_auto_spec (SOME (Q.ISPEC`NUM` ARRAY_OF_unsafe_update_spec))
  >- xsimpl>>
  xlet_auto_spec (SOME (Q.ISPEC`NUM` num_add_arr_spec))
  >- xsimpl>>
  `V ∪ {x | x ∈ Vt ∧ x DIV 30 = i} ∪ {x | x ∈ Vt ∧ i + 1 ≤ x DIV 30} =
    V ∪ {x | x ∈ Vt ∧ i ≤ x DIV 30}` by (
    rw[EXTENSION]>>
    Cases_on`x ∈ V`>>
    Cases_on`x ∈ Vt`>>
    simp[])>>
  last_x_assum (qspec_then `vw - (i + 1)` mp_tac)>>
  impl_tac >- simp[]>>
  disch_then (qspecl_then [`vw`,`i + 1`] mp_tac)>>
  impl_tac >- simp[]>>
  rename1`NUM (i + 1) iv1`>>
  disch_then (qspecl_then [`iv1`,
    `LUPDATE (smallnum_or (EL i xs) (EL i ys)) i xs`,
    `V ∪ {x | x ∈ Vt ∧ x DIV 30 = i}`] mp_tac)>>
  impl_tac >- simp[]>>
  strip_tac>>
  xapp>>
  xsimpl>>
  rw[]>>
  first_assum (irule_at Any)>>
  xsimpl>>
  qx_gen_tac`k`>>
  strip_tac>>
  `k DIV 30 = i ∨ i + 1 ≤ k DIV 30` by simp[]>>
  metis_tac[]
QED

Quote add_cakeml:
  fun merge_clauses a t i w =
    if Unsafe.Arith.eqWitness i w a then ()
    else
      (Unsafe.update a i (bit_and (Unsafe.sub a i) (Unsafe.sub t i));
       merge_clauses a t (Unsafe.Arith.addWitness i 1 a) w)
End

Theorem merge_clauses_spec:
  ∀i iv xs J.
  NUM i iv ∧ NUM w wv ∧ vw ≤ i ∧ i ≤ w ∧
  row_ok vw w xs V J ∧ row_ok vw w ys Vt Jt
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "merge_clauses" (get_ml_prog_state()))
    [av; tv; iv; wv]
    (ARRAY_OF NUM av xs * ARRAY_OF NUM tv ys)
    (POSTv uv. &UNIT_TYPE () uv * SEP_EXISTS zs.
      ARRAY_OF NUM av zs * ARRAY_OF NUM tv ys *
      &row_ok vw w zs V {j | j ∈ J ∧ (i ≤ vw + j DIV 30 ⇒ j ∈ Jt)})
Proof
  completeInduct_on`w - i`>>
  rw[]>>
  xcf "merge_clauses" (get_ml_prog_state ())>>
  xlet_auto_spec (SOME (Q.ISPEC`NUM` num_eq_arr_spec))
  >- (
    imp_res_tac row_ok_LENGTH>>
    xsimpl>>
    simp[])>>
  xif
  >- (
    xcon>>
    gvs[]>>
    `{j | j ∈ J ∧ (i ≤ vw + j DIV 30 ⇒ j ∈ Jt)} = J` by (
      simp[EXTENSION]>>
      metis_tac[row_ok_bounds,NOT_LESS])>>
    xsimpl>>
    first_assum (irule_at Any)>>
    xsimpl)>>
  imp_res_tac row_ok_LENGTH>>
  `i < w` by fs[]>>
  `EL i xs < 2 ** 30 ∧ EL i ys < 2 ** 30` by metis_tac[row_ok_EL]>>
  `row_ok vw w (LUPDATE (smallnum_and (EL i xs) (EL i ys)) i xs) V
      {j | j ∈ J ∧ (vw + j DIV 30 = i ⇒ j ∈ Jt)}` by
    metis_tac[row_ok_meet_clauses]>>
  xlet_auto_spec (SOME (Q.ISPEC`NUM` ARRAY_OF_unsafe_sub_spec))
  >- xsimpl>>
  xlet_auto_spec (SOME (Q.ISPEC`NUM` ARRAY_OF_unsafe_sub_spec))
  >- xsimpl>>
  xlet_autop>>
  xlet_auto_spec (SOME (Q.ISPEC`NUM` ARRAY_OF_unsafe_update_spec))
  >- xsimpl>>
  xlet_auto_spec (SOME (Q.ISPEC`NUM` num_add_arr_spec))
  >- xsimpl>>
  `{j | (j ∈ J ∧ (vw + j DIV 30 = i ⇒ j ∈ Jt)) ∧
      (i + 1 ≤ vw + j DIV 30 ⇒ j ∈ Jt)} =
    {j | j ∈ J ∧ (i ≤ vw + j DIV 30 ⇒ j ∈ Jt)}` by (
    rw[EXTENSION]>>
    Cases_on`x ∈ J`>>
    Cases_on`x ∈ Jt`>>
    simp[])>>
  first_x_assum (qspec_then `w - (i + 1)` mp_tac)>>
  impl_tac >- simp[]>>
  disch_then (qspecl_then [`w`,`i + 1`] mp_tac)>>
  impl_tac >- simp[]>>
  rename1`NUM (i + 1) iv1`>>
  disch_then (qspecl_then [`iv1`,
    `LUPDATE (smallnum_and (EL i xs) (EL i ys)) i xs`,
    `{j | j ∈ J ∧ (vw + j DIV 30 = i ⇒ j ∈ Jt)}`] mp_tac)>>
  impl_tac >- simp[]>>
  strip_tac>>
  xapp>>
  gvs[]>>
  xsimpl
QED

Quote add_cakeml:
  fun or_rows self a t arcs xm vals pos neg vw w n =
    case arcs of
      [] => n
    | (arc::arcs) =>
      case arc of (ls,c) =>
      let val k = and_row self t [c] ls [] xm vals pos neg vw w
          val u = merge_vars self a t xm 0 vw
          val u = merge_clauses a t vw w in
        or_rows self a t arcs xm vals pos neg vw w (n + k)
      end
End

Theorem or_rows_spec:
  ∀arcs arcsv xs zs V J n nnv.
  NUM self selfv ∧
  LIST_TYPE (PAIR_TYPE (LIST_TYPE (CNF_LIT_TYPE NUM)) NUM) arcs arcsv ∧
  VECTOR_TYPE NUM (Vector ms) xmv ∧ NUM vw vwv ∧ NUM w wv ∧ NUM n nnv ∧
  row_ok vw vw ms X Jx ∧ rows_ok vw w vals ∧ occ_index vw w cs nv ps qs ∧
  LENGTH zs = LENGTH xs ∧ nv DIV 30 < vw ∧ row_ok vw w xs V J ∧
  EVERY (λ(ls,c). c < LENGTH vals ∧ lits_ok nv ls) arcs
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "or_rows" (get_ml_prog_state()))
    [selfv; av; tv; arcsv; xmv; valsv; posv; negv; vwv; wv; nnv]
    (ARRAY_OF NUM av xs * ARRAY_OF NUM tv zs * VALS valsv vals *
      INDEX posv negv ps qs)
    (POSTve
      (λrv. SEP_EXISTS ys us.
        ARRAY_OF NUM av ys * ARRAY_OF NUM tv us * VALS valsv vals *
        INDEX posv negv ps qs *
        &(NUM (n + SUM (MAP (child_count vals o SND) arcs)) rv ∧
          LENGTH us = w ∧
          row_ok vw w ys (V ∪ BIGUNION (set (MAP (arc_row_vars vw vals) arcs)))
            (J ∩ BIGINTER (set (MAP (arc_row_clauses vw vals ps qs) arcs))) ∧
          arcs_row_ok vw w vals ps qs X (V ∩ X) arcs))
      (λe. SEP_EXISTS ys us.
        ARRAY_OF NUM av ys * ARRAY_OF NUM tv us * VALS valsv vals *
        INDEX posv negv ps qs *
        &(Fail_exn e ∧ LENGTH ys = w ∧ LENGTH us = w)))
Proof
  Induct>>
  rw[]>>
  xcf "or_rows" (get_ml_prog_state ())>>
  gvs[LIST_TYPE_def]>>
  xmatch
  >- (
    xvar>>
    xsimpl>>
    simp[arcs_row_ok_def]>>
    first_assum (irule_at (Pos (el 2)))>>
    qexists_tac`zs`>>
    xsimpl>>
    metis_tac[row_ok_LENGTH])>>
  rename1`LIST_TYPE _ arcs _`>>
  namedCases_on`h` ["ls c"]>>
  fs[PAIR_TYPE_def]>>
  xmatch>>
  xlet_autop>>
  xlet_autop>>
  xlet_autop>>
  `LENGTH xs = w ∧ vw ≤ w` by metis_tac[row_ok_LENGTH]>>
  rename1`csv = Conv _ [_; nilv]`>>
  rename1`nilv = fsv`>>
  `LIST_TYPE NUM [c] csv ∧ LIST_TYPE NUM [] fsv` by simp[LIST_TYPE_def]>>
  xlet`POSTve
    (λkv. SEP_EXISTS us Vt Jt k.
      ARRAY_OF NUM av xs * ARRAY_OF NUM tv us * VALS valsv vals *
      INDEX posv negv ps qs *
      &(NUM k kv ∧ row_ok vw w us Vt Jt ∧
        and_row_ok vw w vals ps qs X [c] ls [] Vt Jt k))
    (λe. SEP_EXISTS us.
      ARRAY_OF NUM av xs * ARRAY_OF NUM tv us * VALS valsv vals *
      INDEX posv negv ps qs * &(Fail_exn e ∧ LENGTH us = w))`
  >- (
    xapp>>
    qexistsl_tac [`ARRAY_OF NUM av xs`,`zs`,`w`,`vw`,`vals`,`qs`,`ps`,`ls`,`[]`,
      `[c]`,`X`]>>
    simp[]>>
    rpt (first_assum (irule_at Any))>>
    xsimpl>>
    conj_tac
    >- (
      rw[]>>
      rpt (first_assum (irule_at Any))>>
      xsimpl)>>
    metis_tac[ARRAY_OF_refl])
  >- (
    xsimpl>>
    qx_genl_tac [`e`,`us`]>>
    strip_tac>>
    qexistsl_tac [`xs`,`us`]>>
    simp[]>>
    xsimpl)>>
  `arc_row_vars vw vals (ls,c) = Vt ∧
    arc_row_clauses vw vals ps qs (ls,c) = Jt ∧ child_count vals c = k` by
    metis_tac[and_row_ok_arc]>>
  xlet`POSTve
    (λuv. SEP_EXISTS ys1.
      ARRAY_OF NUM av ys1 * ARRAY_OF NUM tv us * VALS valsv vals *
      INDEX posv negv ps qs *
      &(row_ok vw w ys1 (V ∪ Vt) J ∧ ∀x. x ∈ X ⇒ (x ∈ V ⇔ x ∈ Vt)))
    (λe. SEP_EXISTS ys1.
      ARRAY_OF NUM av ys1 * ARRAY_OF NUM tv us * VALS valsv vals *
      INDEX posv negv ps qs * &(Fail_exn e ∧ LENGTH ys1 = w))`
  >- (
    xapp>>
    qexistsl_tac [`VALS valsv vals * INDEX posv negv ps qs`,`us`,`xs`,`w`,`vw`,
      `0`,`X`,`Vt`,`V`,`J`]>>
    simp[]>>
    rpt (first_assum (irule_at Any))>>
    xsimpl>>
    metis_tac[ARRAY_OF_refl])
  >- (
    xsimpl>>
    qx_genl_tac [`e`,`ys1`]>>
    strip_tac>>
    qexistsl_tac [`ys1`,`us`]>>
    imp_res_tac row_ok_LENGTH>>
    simp[]>>
    xsimpl)>>
  xlet`POSTv uv. SEP_EXISTS ys2.
    ARRAY_OF NUM av ys2 * ARRAY_OF NUM tv us * VALS valsv vals *
    INDEX posv negv ps qs * &row_ok vw w ys2 (V ∪ Vt) (J ∩ Jt)`
  >- (
    xapp>>
    qexistsl_tac [`VALS valsv vals * INDEX posv negv ps qs`,`us`,`ys1`,`w`,`vw`,
      `vw`,`V ∪ Vt`,`Jt`,`J`]>>
    `{j | j ∈ J ∧ j ∈ Jt} = J ∩ Jt` by simp[INTER_DEF]>>
    simp[]>>
    rpt (first_assum (irule_at Any))>>
    xsimpl>>
    metis_tac[ARRAY_OF_refl])>>
  xlet_autop>>
  imp_res_tac row_ok_LENGTH>>
  rename1`NUM (k + n) nkv`>>
  `(V ∪ Vt) ∩ X = V ∩ X ∧ Vt ∩ X = V ∩ X` by (
    simp[EXTENSION]>>
    metis_tac[])>>
  last_x_assum drule>>
  disch_then (qspecl_then [`ys2`,`us`,`V ∪ Vt`,`J ∩ Jt`,`k + n`,`nkv`]
    mp_tac)>>
  impl_tac
  >- (
    simp[])>>
  strip_tac>>
  xapp>>
  qexists_tac`emp`>>
  xsimpl>>
  qx_genl_tac [`rv`,`ys3`,`us3`]>>
  strip_tac>>
  qexistsl_tac [`ys3`,`us3`]>>
  fs[UNION_ASSOC,INTER_ASSOC,arcs_row_ok_def]>>
  xsimpl
QED

Quote add_cakeml:
  fun node_row self nd a t xm vals pos neg vw w =
    case nd of
      And cs us fs => and_row self a cs us fs xm vals pos neg vw w
    | Or arcs =>
      (case arcs of
        [] => (fill_row a 0 vw 0; fill_row a vw w all_ones; 0)
      | (arc::rest) =>
        case arc of (ls,c) =>
        if arcs_clash xm arcs then
          let val n = and_row self a [c] ls [] xm vals pos neg vw w in
            or_rows self a t rest xm vals pos neg vw w n
          end
        else raise Fail (node_error self "is not deterministic"))
End

Theorem node_row_spec:
  NUM self selfv ∧ DDNNF_NODE_TYPE NUM nd ndv ∧
  VECTOR_TYPE NUM (Vector ms) xmv ∧ NUM vw vwv ∧ NUM w wv ∧
  row_ok vw vw ms X Jx ∧ rows_ok vw w vals ∧ occ_index vw w cs nv ps qs ∧
  LENGTH xs = w ∧ LENGTH zs = w ∧ vw ≤ w ∧ nv DIV 30 < vw ∧
  node_ok nv self nd ∧ self ≤ LENGTH vals
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "node_row" (get_ml_prog_state()))
    [selfv; ndv; av; tv; xmv; valsv; posv; negv; vwv; wv]
    (ARRAY_OF NUM av xs * ARRAY_OF NUM tv zs * VALS valsv vals *
      INDEX posv negv ps qs)
    (POSTve
      (λrv. SEP_EXISTS ys us n.
        ARRAY_OF NUM av ys * ARRAY_OF NUM tv us * VALS valsv vals *
        INDEX posv negv ps qs *
        &(NUM n rv ∧ LENGTH us = w ∧
          node_row_ok vw w vals ps qs X nd ys n))
      (λe. SEP_EXISTS ys us.
        ARRAY_OF NUM av ys * ARRAY_OF NUM tv us * VALS valsv vals *
        INDEX posv negv ps qs *
        &(Fail_exn e ∧ LENGTH ys = w ∧ LENGTH us = w)))
Proof
  rw[]>>
  xcf "node_row" (get_ml_prog_state ())>>
  qabbrev_tac`w = LENGTH xs`>>
  namedCases_on`nd` ["ds ls fs","arcs"]>>
  gvs[DDNNF_NODE_TYPE_def,node_ok_def]>>
  xmatch
  >- (
    xapp>>
    qexistsl_tac [`ARRAY_OF NUM tv zs`,`xs`,`LENGTH zs`,`vw`,`vals`,`qs`,`ps`,
      `ls`,`fs`,`ds`,`X`]>>
    simp[]>>
    rpt (first_assum (irule_at Any))>>
    conj_tac
    >- (
      fs[EVERY_MEM]>>
      metis_tac[LESS_LESS_EQ_TRANS])>>
    xsimpl>>
    simp[node_row_ok_def]>>
    rpt conj_tac
    >- fs[EVERY_MEM]
    >- (
      qx_genl_tac [`v`,`ys`,`V`,`J`,`n`]>>
      strip_tac>>
      qexistsl_tac [`ys`,`zs`,`n`]>>
      simp[]>>
      xsimpl>>
      metis_tac[])>>
    qx_genl_tac [`v`,`ys`]>>
    strip_tac>>
    qexistsl_tac [`ys`,`zs`]>>
    simp[]>>
    xsimpl)>>
  Cases_on`arcs`>>
  gvs[LIST_TYPE_def]>>
  xmatch
  >- (
    `NUM 0 (Litv (IntLit 0))` by simp[NUM_def,INT_def]>>
    xlet`POSTv uv.
      ARRAY_OF NUM av (REPLICATE vw 0 ++ DROP vw xs) * ARRAY_OF NUM tv zs *
      VALS valsv vals * INDEX posv negv ps qs`
    >- (
      xapp>>
      qexistsl_tac [`ARRAY_OF NUM tv zs * VALS valsv vals *
        INDEX posv negv ps qs`,`xs`,`0`,`vw`,`0`]>>
      simp[]>>
      xsimpl)>>
    xlet`POSTv uv.
      ARRAY_OF NUM av (REPLICATE vw 0 ++ REPLICATE (LENGTH zs - vw) all_ones) *
      ARRAY_OF NUM tv zs * VALS valsv vals * INDEX posv negv ps qs`
    >- (
      xapp>>
      qexistsl_tac [`ARRAY_OF NUM tv zs * VALS valsv vals *
        INDEX posv negv ps qs`,`REPLICATE vw 0 ++ DROP vw xs`,`all_ones`,
        `LENGTH zs`,`vw`]>>
      `vw - LENGTH zs = 0 ∧ DROP (LENGTH zs - vw) (DROP vw xs) = []` by
        simp[DROP_LENGTH_TOO_LONG]>>
      simp[fetch "-" "all_ones_v_thm",TAKE_APPEND,DROP_APPEND,
        TAKE_LENGTH_TOO_LONG]>>
      xsimpl)>>
    xlit>>
    xsimpl>>
    qexistsl_tac [`REPLICATE vw 0 ++ REPLICATE (LENGTH zs - vw) all_ones`,`zs`]>>
    simp[node_row_ok_def,row_ok_ones]>>
    xsimpl)>>
  namedCases_on`h` ["ls c"]>>
  fs[PAIR_TYPE_def]>>
  xmatch>>
  `∀ls' c' l. MEM (ls',c') ((ls,c)::t) ∧ MEM l ls' ⇒ var_lit l DIV 30 < vw` by (
    `∀v. v ≤ nv ⇒ v DIV 30 < vw` by (
      rw[]>>
      `v DIV 30 ≤ nv DIV 30` by simp[DIV_LE_MONOTONE]>>
      simp[])>>
    rw[]>>
    first_x_assum irule>>
    fs[EVERY_MEM,lits_ok_def]>>
    first_x_assum drule>>
    simp[])>>
  xlet`POSTv bv.
    ARRAY_OF NUM av xs * ARRAY_OF NUM tv zs * VALS valsv vals *
    INDEX posv negv ps qs *
    &BOOL (arcs_clash (Vector ms) ((ls,c)::t)) bv`
  >- (
    xapp>>
    qexistsl_tac [`ARRAY_OF NUM av xs * ARRAY_OF NUM tv zs * VALS valsv vals *
      INDEX posv negv ps qs`,`(ls,c)::t`,`Vector ms`]>>
    conj_tac
    >- (
      conj_tac
      >- (
        irule arcs_clash_pre_thm>>
        metis_tac[get_bit_pre_thm])>>
      simp[LIST_TYPE_def,PAIR_TYPE_def])>>
    xsimpl)>>
  reverse xif
  >- (
    rpt xlet_autop>>
    xraise>>
    xsimpl>>
    qexistsl_tac [`xs`,`zs`]>>
    simp[Fail_exn_def]>>
    xsimpl>>
    metis_tac[])>>
  xlet_autop>>
  xlet_autop>>
  xlet_autop>>
  rename1`csv = Conv _ [_; nilv]`>>
  rename1`nilv = fsv`>>
  `LIST_TYPE NUM [c] csv ∧ LIST_TYPE NUM [] fsv` by simp[LIST_TYPE_def]>>
  `all_opposite X ((ls,c)::t)` by (
    irule arcs_clash_opposite>>
    first_assum (irule_at Any)>>
    metis_tac[get_bit_row])>>
  qpat_x_assum`∀ls' c' l. _` kall_tac>>
  `EVERY (λ(ls,c). c < LENGTH vals ∧ lits_ok nv ls) t` by (
    irule EVERY_MONOTONIC>>
    qpat_x_assum`EVERY _ t` (irule_at Any)>>
    simp[FORALL_PROD])>>
  xlet`POSTve
    (λkv. SEP_EXISTS ys V J k.
      ARRAY_OF NUM av ys * ARRAY_OF NUM tv zs * VALS valsv vals *
      INDEX posv negv ps qs *
      &(NUM k kv ∧ row_ok vw (LENGTH zs) ys V J ∧
        and_row_ok vw (LENGTH zs) vals ps qs X [c] ls [] V J k))
    (λe. SEP_EXISTS ys.
      ARRAY_OF NUM av ys * ARRAY_OF NUM tv zs * VALS valsv vals *
      INDEX posv negv ps qs * &(Fail_exn e ∧ LENGTH ys = LENGTH zs))`
  >- (
    xapp>>
    qexistsl_tac [`ARRAY_OF NUM tv zs`,`xs`,`LENGTH zs`,`vw`,`vals`,`qs`,`ps`,
      `ls`,`[]`,`[c]`,`X`]>>
    simp[]>>
    rpt (first_assum (irule_at Any))>>
    xsimpl>>
    conj_tac
    >- (
      rw[]>>
      rpt (first_assum (irule_at Any))>>
      xsimpl)>>
    metis_tac[ARRAY_OF_refl])
  >- (
    xsimpl>>
    qx_genl_tac [`e`,`ys`]>>
    strip_tac>>
    qexistsl_tac [`ys`,`zs`]>>
    simp[]>>
    xsimpl)>>
  `arc_row_vars vw vals (ls,c) = V ∧
    arc_row_clauses vw vals ps qs (ls,c) = J ∧ child_count vals c = k` by
    metis_tac[and_row_ok_arc]>>
  imp_res_tac row_ok_LENGTH>>
  xapp>>
  qexistsl_tac [`emp`,`zs`,`ys`,`LENGTH zs`,`vw`,`vals`,`qs`,`ps`,`k`,`t`,`X`,
    `V`,`J`]>>
  simp[]>>
  rpt (first_assum (irule_at Any))>>
  xsimpl>>
  qx_genl_tac [`rv`,`ys1`,`us`]>>
  strip_tac>>
  qexistsl_tac [`ys1`,`us`,`k + SUM (MAP (child_count vals o SND) t)`]>>
  simp[node_row_ok_def]>>
  xsimpl>>
  qexists_tac`V ∩ X`>>
  fs[arcs_row_ok_def]
QED

(*** The rows of all nodes ***)

(* Drops the rows of the nodes c to e *)
Quote add_cakeml:
  fun drop_run c e vals none =
    if e < c then ()
    else
      (Array.update vals c none;
       drop_run (c+1) e vals none)
End

Theorem drop_run_spec:
  ∀n c cv vals.
  n = e + 1 - c ∧
  NUM c cv ∧ NUM e ev ∧ e < LENGTH vals ∧
  PAIR_TYPE (VECTOR_TYPE NUM) NUM (Vector [],0) nonev ∧
  vals_ok X cs vw w vals ns ∧ 0 < w
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "drop_run" (get_ml_prog_state()))
    [cv; ev; valsv; nonev]
    (VALS valsv vals)
    (POSTv uv. SEP_EXISTS vals'.
      VALS valsv vals' *
      &(UNIT_TYPE () uv ∧ LENGTH vals' = LENGTH vals ∧
        vals_ok X cs vw w vals' ns))
Proof
  completeInduct_on`n`>>
  rw[]>>
  xcf "drop_run" (get_ml_prog_state ())>>
  xlet_autop>>
  xif
  >- (
    xcon>>
    xsimpl>>
    qexists_tac`vals`>>
    simp[]>>
    xsimpl)>>
  xlet_auto_spec
    (SOME (Q.ISPEC`PAIR_TYPE (VECTOR_TYPE NUM) NUM` ARRAY_OF_update_spec))
  >- xsimpl>>
  xlet_autop>>
  first_x_assum (qspec_then `e - c` mp_tac)>>
  impl_tac
  >- simp[]>>
  rename1`NUM (c + 1) cv1`>>
  disch_then (qspecl_then [`c + 1`,`cv1`,`LUPDATE (Vector [],0) c vals`]
    mp_tac)>>
  impl_tac
  >- simp[vals_ok_drop]>>
  strip_tac>>
  xapp>>
  xsimpl
QED

(* Drops the rows of k runs of nodes below self, from node m on. A run is given
  by the nodes left out before it, and its length minus 1. *)
Quote add_cakeml:
  fun drop_rows k m self vals none s j =
    if k = 0 then ()
    else
      let val c = m + num_at s j
          val j = num_end s j
          val e = c + num_at s j in
        if 1 < c andalso e < self then
          (drop_run c e vals none;
           drop_rows (k-1) (e+1) self vals none s (num_end s j))
        else raise Fail "c Deleted node out of range in the circuit\n"
      end
End

Theorem drop_rows_spec:
  ∀k kv m mv vals j jv.
  NUM k kv ∧ NUM m mv ∧ NUM self selfv ∧ self ≤ LENGTH vals ∧
  PAIR_TYPE (VECTOR_TYPE NUM) NUM (Vector [],0) nonev ∧
  vals_ok X cs vw w vals ns ∧ 0 < w ∧
  STRING_TYPE s sv ∧ NUM j jv ∧ j ≤ strlen s
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "drop_rows" (get_ml_prog_state()))
    [kv; mv; selfv; valsv; nonev; sv; jv]
    (VALS valsv vals)
    (POSTve
      (λuv. SEP_EXISTS vals'.
        VALS valsv vals' * &(UNIT_TYPE () uv ∧ vals_ok X cs vw w vals' ns))
      (λe. &Fail_exn e))
Proof
  Induct>>
  rw[]>>
  xcf "drop_rows" (get_ml_prog_state ())>>
  xlet_autop>>
  xif>>
  asm_exists_tac>>
  gvs[]
  >- (
    xcon>>
    xsimpl>>
    qexists_tac`vals`>>
    simp[]>>
    xsimpl)>>
  xlet`POSTv v. VALS valsv vals * &NUM (num_at s j) v`
  >- (
    xapp>>
    xsimpl>>
    rpt (first_assum (irule_at Any))>>
    simp[num_at_pre])>>
  xlet_autop>>
  xlet`POSTv v. VALS valsv vals * &NUM (num_end s j) v`
  >- (
    xapp>>
    xsimpl>>
    rpt (first_assum (irule_at Any))>>
    simp[num_end_pre])>>
  `num_end s j ≤ strlen s` by simp[num_end_range]>>
  xlet`POSTv v. VALS valsv vals * &NUM (num_at s (num_end s j)) v`
  >- (
    xapp>>
    xsimpl>>
    rpt (first_assum (irule_at Any))>>
    simp[num_at_pre])>>
  xlet_autop>>
  qabbrev_tac`g = num_at s j`>>
  qabbrev_tac`l = num_at s (num_end s j)`>>
  xlet_autop>>
  xlet`POSTv bb. VALS valsv vals *
    &BOOL (1 < m + g ∧ m + (g + l) < self) bb`
  >- (
    xlog>>
    reverse IF_CASES_TAC>>
    gvs[]
    >- xsimpl>>
    xapp>>
    xsimpl>>
    qexistsl_tac [`&self`,`&(m + (g + l))`]>>
    fs[NUM_def])>>
  reverse xif
  >- (
    xlet_autop>>
    xraise>>
    xsimpl>>
    simp[Fail_exn_def])>>
  xlet`POSTv uv. SEP_EXISTS vals1.
    VALS valsv vals1 *
    &(UNIT_TYPE () uv ∧ LENGTH vals1 = LENGTH vals ∧
      vals_ok X cs vw w vals1 ns)`
  >- (
    xapp>>
    simp[]>>
    qexistsl_tac [`m + g`,`m + (g + l)`]>>
    simp[])>>
  xlet`POSTv v. VALS valsv vals1 * &NUM (num_end s (num_end s j)) v`
  >- (
    xapp>>
    xsimpl>>
    rpt (first_assum (irule_at Any))>>
    simp[num_end_pre])>>
  xlet_autop>>
  xlet_autop>>
  xapp>>
  rpt (first_assum (irule_at Any))>>
  simp[num_end_range]
QED

(* Does a payload of length len hold a number k and 2 * k more numbers? *)
Definition dels_ok_def:
  dels_ok len s j ⇔
  let i = num_end s j in
  i ≠ 0 ∧
  let e = skip_nums (2 * num_at s j) s i in
  e ≠ 0 ∧ e = j + len
End

val res = cml_trans_pre "dels_ok_pre" dels_ok_def;

Theorem dels_ok_pre[local]:
  j ≤ strlen s ⇒ dels_ok_pre len s j
Proof
  rw[fetch "-" "dels_ok_pre_def"]>>
  simp[num_end_pre,num_at_pre,skip_nums_pre,num_end_range]
QED

val _ = update_precondition dels_ok_pre;

(* Drops the rows of the nodes in a delete frame *)
Quote add_cakeml:
  fun drop_dels self pl len vals none is =
    case have len pl is of At s j =>
    if dels_ok len s j then
      (drop_rows (num_at s j) 0 self vals none s (num_end s j);
       skip_dels self (At s j) len is)
    else raise Fail "c Malformed delete frame in the circuit\n"
End

Theorem drop_dels_spec:
  NUM self selfv ∧ DDNNF_PARSING_PLACE_TYPE pl plv ∧ NUM len lenv ∧
  rd_at nv fcs ns (Dels self pl len) t ∧
  PAIR_TYPE (VECTOR_TYPE NUM) NUM (Vector [],0) nonev ∧ 0 < w ∧
  vals_ok X cs vw w vals (ns ++ [(1, And [] [] []); (0, Or [])])
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "drop_dels" (get_ml_prog_state()))
    [selfv; plv; lenv; valsv; nonev; is]
    (VALS valsv vals * READ fs fd is t)
    (POSTve
      (λv. SEP_EXISTS vals' nxt t'.
        VALS valsv vals' * READ fs fd is t' *
        &(DDNNF_PARSING_RDNEXT_TYPE nxt v ∧ rd_at nv fcs ns nxt t' ∧
          rd_left nxt t' < rd_left (Dels self pl len) t ∧
          vals_ok X cs vw w vals' (ns ++ [(1, And [] [] []); (0, Or [])])))
      (λe. SEP_EXISTS t'. READ fs fd is t' * &Fail_exn e))
Proof
  namedCases_on`pl` ["s j"]>>
  rw[rd_at_def]>>
  xcf "drop_dels" (get_ml_prog_state ())>>
  xlet`POSTve
    (λv. SEP_EXISTS s1 j1 t1.
      VALS valsv vals * READ fs fd is t1 *
      &(DDNNF_PARSING_PLACE_TYPE (At s1 j1) v ∧ j1 + len ≤ strlen s1 ∧
        input s1 j1 t1 = input s j t))
    (λe. SEP_EXISTS t1. READ fs fd is t1 * &Fail_exn e)`
  >- (
    xapp>>
    qexistsl_tac [`VALS valsv vals`,`t`,`s`,`len`,`j`,`fs`,`fd`]>>
    simp[]>>
    xsimpl>>
    rpt strip_tac>>
    rpt (first_assum (irule_at Any))>>
    xsimpl)
  >- xsimpl>>
  qpat_x_assum`DDNNF_PARSING_PLACE_TYPE (At s1 _) _`
    (strip_assume_tac o SRULE [DDNNF_PARSING_PLACE_TYPE_def])>>
  xmatch>>
  xlet`POSTv v. VALS valsv vals * READ fs fd is t1 *
    &BOOL (dels_ok len s1 j1) v`
  >- (
    xapp>>
    xsimpl>>
    rpt (first_assum (irule_at Any))>>
    simp[dels_ok_pre])>>
  reverse xif
  >- (
    xlet_autop>>
    xraise>>
    xsimpl>>
    simp[Fail_exn_def]>>
    qexists_tac`t1`>>
    xsimpl)>>
  xlet`POSTv v. VALS valsv vals * READ fs fd is t1 * &NUM (num_end s1 j1) v`
  >- (
    xapp>>
    xsimpl>>
    rpt (first_assum (irule_at Any))>>
    simp[num_end_pre])>>
  xlet`POSTv v. VALS valsv vals * READ fs fd is t1 * &NUM (num_at s1 j1) v`
  >- (
    xapp>>
    xsimpl>>
    rpt (first_assum (irule_at Any))>>
    simp[num_at_pre])>>
  `num_end s1 j1 ≤ strlen s1` by simp[num_end_range]>>
  `LENGTH ns + 2 ≤ LENGTH vals` by fs[vals_ok_def]>>
  `NUM 0 (Litv (IntLit 0))` by simp[NUM_def,INT_def]>>
  xlet`POSTve
    (λuv. SEP_EXISTS vals1.
      VALS valsv vals1 * READ fs fd is t1 *
      &(UNIT_TYPE () uv ∧
        vals_ok X cs vw w vals1 (ns ++ [(1, And [] [] []); (0, Or [])])))
    (λe. READ fs fd is t1 * &Fail_exn e)`
  >- (
    xapp>>
    qexistsl_tac [`READ fs fd is t1`,`w`,`vw`,`vals`,
      `ns ++ [(1, And [] [] []); (0, Or [])]`,`cs`,`X`]>>
    conj_tac
    >- (
      simp[]>>
      metis_tac[])>>
    xsimpl>>
    rpt strip_tac>>
    first_assum (irule_at Any)>>
    xsimpl)
  >- (
    xsimpl>>
    metis_tac[SEP_IMP_REFL])>>
  xlet`POSTv plv1. VALS valsv vals1 * READ fs fd is t1 *
    &DDNNF_PARSING_PLACE_TYPE (At s1 j1) plv1`
  >- (
    xcon>>
    xsimpl>>
    simp[DDNNF_PARSING_PLACE_TYPE_def])>>
  `rd_at nv fcs ns (Dels (LENGTH ns + 2) (At s1 j1) len) t1 ∧
    rd_left (Dels (LENGTH ns + 2) (At s1 j1) len) t1 =
      rd_left (Dels (LENGTH ns + 2) (At s j) len) t` by
    asm_simp_tac arith_ss [rd_at_def,rd_left_def]>>
  xapp>>
  qexistsl_tac [`VALS valsv vals1`,`t1`,`LENGTH ns + 2`,`At s1 j1`,`nv`,`ns`,
    `len`,`fs`,`fd`,`fcs`]>>
  asm_simp_tac std_ss []>>
  xsimpl>>
  rpt strip_tac>>
  rpt (first_assum (irule_at Any))>>
  xsimpl
QED

(* The rows of the circuit, and its root *)
Quote add_cakeml:
  fun sweep_loop nv nxt none a t xm vals pos neg vw w is =
    case nxt of
      More rp =>
      (case rp of Rdpos self left j fr =>
       case rd_next nv rp is of (nd,nxt) =>
       let val n = node_row self nd a t xm vals pos neg vw w
           val vals =
             Array.updateResize vals none self (Array.subvector a 0 w, n) in
         sweep_loop nv nxt none a t xm vals pos neg vw w is
       end)
    | Dels self pl len =>
      let val nxt = drop_dels self pl len vals none is in
        sweep_loop nv nxt none a t xm vals pos neg vw w is
      end
    | Done r top => (vals,r)
End

Theorem sweep_loop_spec:
  ∀k nxt nxtv valsv vals xs zs ns s.
  k = rd_left nxt s ∧
  NUM nv nvv ∧ DDNNF_PARSING_RDNEXT_TYPE nxt nxtv ∧
  PAIR_TYPE (VECTOR_TYPE NUM) NUM (Vector [],0) nonev ∧
  VECTOR_TYPE NUM (Vector ms) xmv ∧ NUM vw vwv ∧ NUM w wv ∧
  row_ok vw vw ms X Jx ∧ occ_index vw w cs nv ps qs ∧
  LENGTH xs = w ∧ LENGTH zs = w ∧ vw ≤ w ∧ 0 < w ∧ nv DIV 30 < vw ∧
  rd_at nv fcs ns nxt s ∧
  vals_ok X cs vw w vals (ns ++ [(1, And [] [] []); (0, Or [])])
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "sweep_loop" (get_ml_prog_state()))
    [nvv; nxtv; nonev; av; tv; xmv; valsv; posv; negv; vwv; wv; is]
    (ARRAY_OF NUM av xs * ARRAY_OF NUM tv zs *
      VALS valsv vals * INDEX posv negv ps qs * READ fs fd is s)
    (POSTve
      (λv. SEP_EXISTS valsv' vals' rootv b s'.
        VALS valsv' vals' * READ fs fd is s' *
        &(v = Conv NONE [valsv'; rootv] ∧
          parse_bdnnf fcs = SOME b ∧ b.nvars = nv ∧ NUM b.root rootv ∧
          vals_ok X cs vw w vals' (bdnnf_dag b)))
      (λe. SEP_EXISTS s'. READ fs fd is s' * &Fail_exn e))
Proof
  completeInduct_on`k`>>
  rw[]>>
  xcf "sweep_loop" (get_ml_prog_state ())>>
  reverse (namedCases_on`nxt` ["rp","self pl len","root tp"])>>
  gvs[DDNNF_PARSING_RDNEXT_TYPE_def]>>
  xmatch
  >- (
    gvs[rd_at_def]>>
    xcon>>
    xsimpl>>
    simp[bdnnf_dag_def]>>
    qexistsl_tac [`vals`,`s`]>>
    xsimpl)
  >- (
    xlet`POSTve
      (λv. SEP_EXISTS vals1 nxt s1.
        ARRAY_OF NUM av xs * ARRAY_OF NUM tv zs * VALS valsv vals1 *
        INDEX posv negv ps qs * READ fs fd is s1 *
        &(DDNNF_PARSING_RDNEXT_TYPE nxt v ∧ rd_at nv fcs ns nxt s1 ∧
          rd_left nxt s1 < rd_left (Dels self pl len) s ∧
          vals_ok X cs vw (LENGTH zs) vals1
            (ns ++ [(1, And [] [] []); (0, Or [])])))
      (λe. SEP_EXISTS s'. READ fs fd is s' * &Fail_exn e)`
    >- (
      xapp>>
      qexistsl_tac [`ARRAY_OF NUM av xs * ARRAY_OF NUM tv zs *
        INDEX posv negv ps qs`,`LENGTH zs`,`vw`,`vals`,`s`,`self`,`pl`,`nv`,
        `ns`,`len`,`fs`,`fd`,`fcs`,`cs`,`X`]>>
      conj_tac
      >- (
        simp[]>>
        metis_tac[])>>
      xsimpl>>
      qx_genl_tac [`rv`,`vals1`,`nxt`,`s1`]>>
      strip_tac>>
      qexistsl_tac [`vals1`,`nxt`,`s1`]>>
      simp[]>>
      xsimpl)
    >- xsimpl>>
    rename1`DDNNF_PARSING_RDNEXT_TYPE nxt nxtv`>>
    first_x_assum (qspec_then `rd_left nxt s1` mp_tac)>>
    impl_tac
    >- simp[]>>
    disch_then (qspecl_then [`nxt`,`nxtv`,`valsv`,`vals1`,`xs`,`zs`,`ns`,`s1`]
      mp_tac)>>
    simp[]>>
    strip_tac>>
    xapp>>
    xsimpl)>>
  qabbrev_tac`bound = rd_left (More rp) s`>>
  namedCases_on`rp` ["self left j fr"]>>
  `self = LENGTH ns + 2` by (
    Cases_on`fr`>>
    fs[rd_at_def])>>
  qpat_x_assum`self = _` SUBST_ALL_TAC>>
  qpat_assum`DDNNF_PARSING_RDPOS_TYPE _ _` (strip_assume_tac o
    SRULE [DDNNF_PARSING_RDPOS_TYPE_def])>>
  xmatch>>
  qmatch_goalsub_abbrev_tac`arrs * READ fs fd is s`>>
  xlet`POSTve
    (λv. SEP_EXISTS nd nxt s'.
      arrs * READ fs fd is s' *
      &(PAIR_TYPE (DDNNF_NODE_TYPE NUM) DDNNF_PARSING_RDNEXT_TYPE
          (nd,nxt) v ∧ node_ok nv (LENGTH ns + 2) nd ∧
        rd_at nv fcs ((LENGTH ns + 2,nd)::ns) nxt s' ∧
        rd_left nxt s' < bound))
    (λe. SEP_EXISTS s'. READ fs fd is s' * &Fail_exn e)`
  >- (
    xapp>>
    qexistsl_tac [`arrs`,`s`,`Rdpos (LENGTH ns + 2) left j fr`,
      `nv`,`ns`,`fs`,`fd`,`fcs`]>>
    conj_tac
    >- gvs[]>>
    xsimpl>>
    rw[]>>
    rpt (first_assum (irule_at Any))>>
    simp[SEP_IMP_REFL_gc])
  >- xsimpl>>
  fs[PAIR_TYPE_def]>>
  xmatch>>
  qmatch_asmsub_abbrev_tac`vals_ok X cs vw _ vals ns1`>>
  `LENGTH ns1 = LENGTH ns + 2` by simp[Abbr`ns1`]>>
  rename1`DDNNF_NODE_TYPE NUM nd ndv`>>
  rename1`DDNNF_PARSING_RDNEXT_TYPE nxt nxtv`>>
  drule vals_ok_rows_ok>>
  strip_tac>>
  qunabbrev_tac`arrs`>>
  xlet`POSTve
    (λrv. SEP_EXISTS ys us n.
      ARRAY_OF NUM av ys * ARRAY_OF NUM tv us * VALS valsv vals *
      INDEX posv negv ps qs * READ fs fd is s' *
      &(NUM n rv ∧ LENGTH us = LENGTH zs ∧
        node_row_ok vw (LENGTH zs) vals ps qs X nd ys n))
    (λe. READ fs fd is s' * &Fail_exn e)`
  >- (
    xapp>>
    qexistsl_tac [`READ fs fd is s'`,`zs`,`xs`,`LENGTH zs`,`vw`,`vals`,`qs`,
      `ps`,`nd`,`X`]>>
    conj_tac
    >- (
      simp[]>>
      conj_tac
      >- metis_tac[]>>
      qexistsl_tac [`cs`,`nv`,`LENGTH ns1`]>>
      fs[vals_ok_def])>>
    xsimpl>>
    qx_genl_tac [`rv`,`ys`,`us`,`n`]>>
    strip_tac>>
    qexistsl_tac [`ys`,`us`,`n`]>>
    simp[]>>
    xsimpl)
  >- (
    xsimpl>>
    metis_tac[SEP_IMP_REFL])>>
  `LENGTH ys = LENGTH zs` by fs[node_row_ok_def,row_ok_def]>>
  `NUM 0 (Litv (IntLit 0))` by simp[NUM_def,INT_def]>>
  xlet`POSTv rowv.
    ARRAY_OF NUM av ys * ARRAY_OF NUM tv us * VALS valsv vals *
    INDEX posv negv ps qs *
    READ fs fd is s' * &VECTOR_TYPE NUM (Vector ys) rowv`
  >- (
    xapp_spec (Q.ISPEC`NUM` ARRAY_OF_subvector_spec)>>
    qexistsl_tac [`ARRAY_OF NUM tv us * VALS valsv vals *
      INDEX posv negv ps qs * READ fs fd is s'`,`ys`,`0`,`LENGTH zs`]>>
    simp[TAKE_LENGTH_TOO_LONG]>>
    xsimpl)>>
  xlet_autop>>
  qabbrev_tac`vals1 =
    update_resize vals (Vector [],0) (Vector ys,n) (LENGTH ns1)`>>
  xlet`POSTv valsv1.
    ARRAY_OF NUM av ys * ARRAY_OF NUM tv us * VALS valsv1 vals1 *
    INDEX posv negv ps qs * READ fs fd is s'`
  >- (
    xapp_spec (Q.ISPEC`PAIR_TYPE (VECTOR_TYPE NUM) NUM`
      ARRAY_OF_updateResize_spec)>>
    qexistsl_tac [`ARRAY_OF NUM av ys * ARRAY_OF NUM tv us *
      INDEX posv negv ps qs * READ fs fd is s'`,`vals`,`(Vector ys,n)`,
      `LENGTH ns1`,`(Vector [],0)`]>>
    simp[PAIR_TYPE_def]>>
    xsimpl)>>
  `vals_ok X cs vw (LENGTH zs) vals1 ((LENGTH ns1,nd)::ns1)` by (
    qunabbrev_tac`vals1`>>
    irule vals_ok_resize>>
    rpt (first_assum (irule_at Any))>>
    simp[])>>
  first_x_assum (qspec_then `rd_left nxt s'` mp_tac)>>
  impl_tac
  >- simp[]>>
  disch_then (qspecl_then [`nxt`,`nxtv`,`valsv1`,`vals1`,`ys`,`us`,
    `(LENGTH ns + 2,nd)::ns`,`s'`] mp_tac)>>
  impl_tac
  >- (
    simp[]>>
    fs[Abbr`ns1`])>>
  simp[]>>
  strip_tac>>
  xapp>>
  xsimpl
QED

(* The count of the circuit. cs are the clauses, d the shown variables. *)
Quote add_cakeml:
  fun sweep_stream nv d cs is =
    let
      val cs = drop_tauts cs
      val m = List.length cs
      val vw = nv div 30 + 1
      val w = vw + (m + 29) div 30
      val posl = Array.array (nv+1) []
      val negl = Array.array (nv+1) []
      val u = index_clauses_arr vw 0 cs posl negl
      val pos = Array.array (nv+1) (Vector.fromList [])
      val neg = Array.array (nv+1) (Vector.fromList [])
      val u = freeze_arr posl pos (nv+1)
      val u = freeze_arr negl neg (nv+1)
      val xm = shown_mask nv d
      val none = (Vector.fromList [], 0)
      val vals = Array.array 1024 none
      val a = Array.array w 0
      val t = Array.array w 0
      val u = Array.update vals 1 (Array.subvector a 0 w, 1)
      val u = fill_row a vw w all_ones
      val u = Array.update vals 0 (Array.subvector a 0 w, 0)
      val nxt = rd_start nv is
    in
      case sweep_loop nv nxt none a t xm vals pos neg vw w is of
        (vals,root) =>
      case Array.sub vals root of (row,n) =>
      if Vector.length row = w then
        if all_set row vw m then double_missing xm row nv n
        else raise Fail "c The circuit does not imply the formula\n"
      else raise Fail "c The root of the circuit has no row\n"
    end
End

Theorem sweep_stream_spec:
  NUM nv nvv ∧ OPTION_TYPE (LIST_TYPE NUM) d dv ∧
  LIST_TYPE (VECTOR_TYPE INT) fml fmlv ∧
  data_vars nv d ⊆ count (nv + 1) ∧ 0 ∉ data_vars nv d ∧
  EVERY (λc. EVERY (λl. l ≠ 0 ∧ var_ilit l ≤ nv) (toList c)) fml
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "sweep_stream" (get_ml_prog_state()))
    [nvv; dv; fmlv; is]
    (READ fs fd is fcs)
    (POSTve
      (λrv. SEP_EXISTS s' b. READ fs fd is s' *
        &(parse_bdnnf fcs = SOME b ∧ b.nvars = nv ∧
          NUM (CARD (models (data_vars nv d)
              {w | sat w (bdnnf_dag b) b.root})) rv ∧
          ddnnf (data_vars nv d) (bdnnf_dag b) b.root ∧
          ∀w. sat w (bdnnf_dag b) b.root ⇒ EVERY (satisfies_vcclause w) fml))
      (λe. SEP_EXISTS s'. READ fs fd is s' * &Fail_exn e))
Proof
  rw[]>>
  xcf "sweep_stream" (get_ml_prog_state ())>>
  `NUM 0 (Litv (IntLit 0))` by simp[NUM_def,INT_def]>>
  ntac 7 xlet_autop>>
  qabbrev_tac`cs = drop_tauts fml`>>
  qabbrev_tac`vw = nv DIV 30 + 1`>>
  qabbrev_tac`w = vw + (LENGTH cs + 29) DIV 30`>>
  qabbrev_tac`R = READ fs fd is fcs`>>
  rename1`LIST_TYPE (LIST_TYPE INT) cs csv`>>
  rename1`NUM vw vwv`>>
  rename1`NUM (nv DIV 30 + _) wv`>>
  rename1`NUM (LENGTH cs) mv`>>
  `NUM w wv` by fs[Abbr`w`,Abbr`vw`]>>
  qpat_x_assum`NUM (nv DIV 30 + _) wv` kall_tac>>
  xlet_autop>>
  xlet_autop>>
  qabbrev_tac`es = REPLICATE (nv + 1) ([]:(num # num) list)`>>
  qabbrev_tac`vs = REPLICATE (nv + 1) (Vector []:(num # num) vector)`>>
  xlet`POSTv plv. R * ARRAY_OF OCCS_TYPE plv es`
  >- (
    xapp_spec (Q.ISPEC`OCCS_TYPE` ARRAY_OF_alloc_spec)>>
    qexistsl_tac [`R`,`[]`,`nv + 1`]>>
    simp[LIST_TYPE_def,Abbr`es`]>>
    xsimpl)>>
  xlet_autop>>
  xlet_autop>>
  xlet`POSTv nlv. R * ARRAY_OF OCCS_TYPE plv es * ARRAY_OF OCCS_TYPE nlv es`
  >- (
    xapp_spec (Q.ISPEC`OCCS_TYPE` ARRAY_OF_alloc_spec)>>
    qexistsl_tac [`R * ARRAY_OF OCCS_TYPE plv es`,`[]`,`nv + 1`]>>
    simp[LIST_TYPE_def,Abbr`es`]>>
    xsimpl)>>
  `EVERY (EVERY (λl. l ≠ 0 ∧ var_ilit l ≤ nv)) cs` by (
    simp[Abbr`cs`]>>
    irule drop_tauts_EVERY>>
    simp[])>>
  `occ_index vw w cs nv es es` by simp[Abbr`es`,occ_index_start]>>
  xlet`POSTv uv. SEP_EXISTS ps qs.
    R * ARRAY_OF OCCS_TYPE plv ps * ARRAY_OF OCCS_TYPE nlv qs *
    &occ_index vw w cs nv ps qs`
  >- (
    xapp>>
    qexistsl_tac [`R`,`w`,`vw`,`es`,`es`,`nv`,`cs`]>>
    conj_tac
    >- (
      simp[Abbr`w`]>>
      qexists_tac`0`>>
      simp[])>>
    xsimpl>>
    metis_tac[SEP_IMP_REFL_gc])>>
  `LENGTH ps = nv + 1 ∧ LENGTH qs = nv + 1` by
    fs[occ_index_def]>>
  qabbrev_tac`LISTS = R * ARRAY_OF OCCS_TYPE plv ps * ARRAY_OF OCCS_TYPE nlv qs`>>
  xlet_autop>>
  xlet`POSTv ev. LISTS * &VECTOR_TYPE (PAIR_TYPE NUM NUM) (Vector []) ev`
  >- (
    xapp_spec (INST_TYPE [alpha |-> ``:num # num``]
      VectorProgTheory.vector_fromlist_v_thm)>>
    xsimpl>>
    qexistsl_tac [`[]`,`PAIR_TYPE NUM NUM`]>>
    simp[LIST_TYPE_def])>>
  xlet_autop>>
  xlet`POSTv posv. LISTS * ARRAY_OF (VECTOR_TYPE (PAIR_TYPE NUM NUM)) posv vs`
  >- (
    xapp_spec (Q.ISPEC`VECTOR_TYPE (PAIR_TYPE NUM NUM)` ARRAY_OF_alloc_spec)>>
    qexistsl_tac [`LISTS`,`Vector []`,`nv + 1`]>>
    simp[Abbr`vs`]>>
    xsimpl)>>
  xlet_autop>>
  xlet`POSTv ev.
    LISTS * ARRAY_OF (VECTOR_TYPE (PAIR_TYPE NUM NUM)) posv vs *
    &VECTOR_TYPE (PAIR_TYPE NUM NUM) (Vector []) ev`
  >- (
    xapp_spec (INST_TYPE [alpha |-> ``:num # num``]
      VectorProgTheory.vector_fromlist_v_thm)>>
    xsimpl>>
    qexistsl_tac [`[]`,`PAIR_TYPE NUM NUM`]>>
    simp[LIST_TYPE_def])>>
  xlet_autop>>
  xlet`POSTv negv.
    LISTS * ARRAY_OF (VECTOR_TYPE (PAIR_TYPE NUM NUM)) posv vs *
    ARRAY_OF (VECTOR_TYPE (PAIR_TYPE NUM NUM)) negv vs`
  >- (
    xapp_spec (Q.ISPEC`VECTOR_TYPE (PAIR_TYPE NUM NUM)` ARRAY_OF_alloc_spec)>>
    qexistsl_tac [`LISTS * ARRAY_OF (VECTOR_TYPE (PAIR_TYPE NUM NUM)) posv vs`,
      `Vector []`,`nv + 1`]>>
    simp[Abbr`vs`]>>
    xsimpl)>>
  simp[Abbr`LISTS`]>>
  xlet_autop>>
  xlet`POSTv uv.
    R * ARRAY_OF OCCS_TYPE nlv qs *
    ARRAY_OF (VECTOR_TYPE (PAIR_TYPE NUM NUM)) posv (MAP Vector ps) *
    ARRAY_OF (VECTOR_TYPE (PAIR_TYPE NUM NUM)) negv vs`
  >- (
    xapp_spec (Q.ISPEC`PAIR_TYPE NUM NUM` freeze_arr_spec)>>
    qexistsl_tac [`R * ARRAY_OF OCCS_TYPE nlv qs *
      ARRAY_OF (VECTOR_TYPE (PAIR_TYPE NUM NUM)) negv vs`,`vs`,`ps`,
      `nv + 1`]>>
    simp[Abbr`vs`,TAKE_LENGTH_TOO_LONG,DROP_LENGTH_TOO_LONG]>>
    xsimpl)>>
  xlet_autop>>
  xlet`POSTv uv. R * INDEX posv negv ps qs`
  >- (
    xapp_spec (Q.ISPEC`PAIR_TYPE NUM NUM` freeze_arr_spec)>>
    qexistsl_tac [`R *
      ARRAY_OF (VECTOR_TYPE (PAIR_TYPE NUM NUM)) posv (MAP Vector ps)`,`vs`,
      `qs`,`nv + 1`]>>
    simp[Abbr`vs`,TAKE_LENGTH_TOO_LONG,DROP_LENGTH_TOO_LONG]>>
    xsimpl)>>
  qabbrev_tac`C = R * INDEX posv negv ps qs`>>
  qabbrev_tac`X = data_vars nv d`>>
  xlet`POSTv xmv. SEP_EXISTS ms Jx. C *
    &(VECTOR_TYPE NUM (Vector ms) xmv ∧ row_ok vw vw ms X Jx)`
  >- (
    xapp>>
    qexistsl_tac [`C`,`nv`,`d`]>>
    simp[Abbr`X`]>>
    xsimpl>>
    rw[]>>
    metis_tac[SEP_IMP_REFL_gc])>>
  xlet_autop>>
  xlet`POSTv ev. C * &VECTOR_TYPE NUM (Vector []) ev`
  >- (
    xapp_spec (INST_TYPE [alpha |-> ``:num``]
      VectorProgTheory.vector_fromlist_v_thm)>>
    xsimpl>>
    qexistsl_tac [`[]`,`NUM`]>>
    simp[LIST_TYPE_def])>>
  xlet`POSTv nonev. C *
    &PAIR_TYPE (VECTOR_TYPE NUM) NUM (Vector [],0) nonev`
  >- (
    xcon>>
    xsimpl>>
    simp[PAIR_TYPE_def])>>
  qabbrev_tac`vals0 = REPLICATE 1024 (Vector ([]:num list),0n)`>>
  xlet`POSTv valsv. C * VALS valsv vals0`
  >- (
    xapp_spec (Q.ISPEC`PAIR_TYPE (VECTOR_TYPE NUM) NUM` ARRAY_OF_alloc_spec)>>
    qexistsl_tac [`C`,`(Vector [],0)`,`1024`]>>
    simp[Abbr`vals0`]>>
    xsimpl)>>
  xlet`POSTv av. C * VALS valsv vals0 * ARRAY_OF NUM av (REPLICATE w 0)`
  >- (
    xapp_spec (Q.ISPEC`NUM` ARRAY_OF_alloc_spec)>>
    qexistsl_tac [`C * VALS valsv vals0`,`0`,`w`]>>
    simp[]>>
    xsimpl)>>
  xlet`POSTv tv. C * VALS valsv vals0 * ARRAY_OF NUM av (REPLICATE w 0) *
    ARRAY_OF NUM tv (REPLICATE w 0)`
  >- (
    xapp_spec (Q.ISPEC`NUM` ARRAY_OF_alloc_spec)>>
    qexistsl_tac [`C * VALS valsv vals0 * ARRAY_OF NUM av (REPLICATE w 0)`,`0`,
      `w`]>>
    simp[]>>
    xsimpl)>>
  qabbrev_tac`D = C * ARRAY_OF NUM tv (REPLICATE w 0)`>>
  xlet`POSTv rowv. D * VALS valsv vals0 * ARRAY_OF NUM av (REPLICATE w 0) *
    &VECTOR_TYPE NUM (Vector (REPLICATE w 0)) rowv`
  >- (
    xapp_spec (Q.ISPEC`NUM` ARRAY_OF_subvector_spec)>>
    qexistsl_tac [`D * VALS valsv vals0`,`REPLICATE w 0`,`0`,`w`]>>
    simp[TAKE_LENGTH_TOO_LONG,Abbr`D`]>>
    xsimpl)>>
  xlet`POSTv pv. D * VALS valsv vals0 * ARRAY_OF NUM av (REPLICATE w 0) *
    &PAIR_TYPE (VECTOR_TYPE NUM) NUM (Vector (REPLICATE w 0),1) pv`
  >- (
    xcon>>
    xsimpl>>
    simp[PAIR_TYPE_def])>>
  qabbrev_tac`vals1 = LUPDATE (Vector (REPLICATE w 0),1) 1 vals0`>>
  xlet`POSTv uv. D * VALS valsv vals1 * ARRAY_OF NUM av (REPLICATE w 0)`
  >- (
    xapp_spec (Q.ISPEC`PAIR_TYPE (VECTOR_TYPE NUM) NUM` ARRAY_OF_update_spec)>>
    qexistsl_tac [`D * ARRAY_OF NUM av (REPLICATE w 0)`,`vals0`,
      `(Vector (REPLICATE w 0),1)`,`1`]>>
    simp[Abbr`vals0`,Abbr`vals1`]>>
    xsimpl)>>
  qabbrev_tac`ones = REPLICATE vw 0 ++ REPLICATE (w - vw) all_ones`>>
  `vw ≤ w` by simp[Abbr`w`]>>
  xlet`POSTv uv. D * VALS valsv vals1 * ARRAY_OF NUM av ones`
  >- (
    xapp>>
    qexistsl_tac [`D * VALS valsv vals1`,`REPLICATE w 0`,`all_ones`,`w`,`vw`]>>
    `TAKE vw (REPLICATE w 0) = REPLICATE vw (0:num)` by
      simp[LIST_EQ_REWRITE,EL_TAKE,EL_REPLICATE]>>
    simp[fetch "-" "all_ones_v_thm",DROP_LENGTH_TOO_LONG,Abbr`ones`]>>
    xsimpl)>>
  `LENGTH ones = w` by simp[Abbr`ones`]>>
  xlet`POSTv rowv. D * VALS valsv vals1 * ARRAY_OF NUM av ones *
    &VECTOR_TYPE NUM (Vector ones) rowv`
  >- (
    xapp_spec (Q.ISPEC`NUM` ARRAY_OF_subvector_spec)>>
    qexistsl_tac [`D * VALS valsv vals1`,`ones`,`0`,`w`]>>
    simp[TAKE_LENGTH_TOO_LONG]>>
    xsimpl)>>
  xlet`POSTv pv. D * VALS valsv vals1 * ARRAY_OF NUM av ones *
    &PAIR_TYPE (VECTOR_TYPE NUM) NUM (Vector ones,0) pv`
  >- (
    xcon>>
    xsimpl>>
    simp[PAIR_TYPE_def])>>
  qabbrev_tac`vals2 = LUPDATE (Vector ones,0) 0 vals1`>>
  xlet`POSTv uv. D * VALS valsv vals2 * ARRAY_OF NUM av ones`
  >- (
    xapp_spec (Q.ISPEC`PAIR_TYPE (VECTOR_TYPE NUM) NUM` ARRAY_OF_update_spec)>>
    qexistsl_tac [`D * ARRAY_OF NUM av ones`,`vals1`,`(Vector ones,0)`,`0`]>>
    simp[Abbr`vals0`,Abbr`vals1`,Abbr`vals2`]>>
    xsimpl)>>
  `0 < w` by simp[Abbr`w`,Abbr`vw`]>>
  `vals_ok X cs vw w vals2 [(1, And [] [] []); (0, Or [])]` by (
    simp[Abbr`vals0`,Abbr`vals1`,Abbr`vals2`,Abbr`ones`]>>
    irule vals_ok_start>>
    simp[]>>
    metis_tac[])>>
  qabbrev_tac`E = INDEX posv negv ps qs *
    ARRAY_OF NUM tv (REPLICATE w 0) * VALS valsv vals2 *
    ARRAY_OF NUM av ones`>>
  xlet`POSTve
    (λv. SEP_EXISTS nxt s'. E * READ fs fd is s' *
      &(DDNNF_PARSING_RDNEXT_TYPE nxt v ∧ rd_at nv fcs [] nxt s'))
    (λe. SEP_EXISTS s'. READ fs fd is s' * &Fail_exn e)`
  >- (
    xapp>>
    qexistsl_tac [`E`,`nv`,`fs`,`fd`,`fcs`]>>
    simp[Abbr`E`,Abbr`D`,Abbr`C`,Abbr`R`]>>
    xsimpl>>
    rw[]>>
    rpt (first_assum (irule_at Any))>>
    simp[SEP_IMP_REFL_gc])
  >- xsimpl>>
  xlet`POSTve
    (λv. SEP_EXISTS valsv1 vals rootv b s1.
      VALS valsv1 vals * READ fs fd is s1 *
      &(v = Conv NONE [valsv1; rootv] ∧
        parse_bdnnf fcs = SOME b ∧ b.nvars = nv ∧ NUM b.root rootv ∧
        vals_ok X cs vw w vals (bdnnf_dag b)))
    (λe. SEP_EXISTS s'. READ fs fd is s' * &Fail_exn e)`
  >- (
    simp[Abbr`E`]>>
    xapp>>
    qexistsl_tac [`emp`,`REPLICATE w 0`,`ones`,`w`,`vw`,`vals2`,`s'`,`qs`,
      `ps`,`nv`,`fs`,`fd`,`fcs`,`cs`,`X`]>>
    conj_tac
    >- (
      simp[]>>
      conj_tac
      >- simp[Abbr`vw`]>>
      conj_tac
      >- metis_tac[]>>
      qexistsl_tac [`[]`,`nxt`]>>
      simp[])>>
    xsimpl>>
    rw[]>>
    first_assum (irule_at Any)>>
    irule_at Any SEP_IMP_REFL_gc)
  >- xsimpl>>
  xmatch>>
  drule parse_bdnnf_nodes_ok>>
  strip_tac>>
  `b.root < LENGTH vals` by fs[vals_ok_def]>>
  xlet`POSTv pv. VALS valsv1 vals * READ fs fd is s1 *
    &PAIR_TYPE (VECTOR_TYPE NUM) NUM (EL b.root vals) pv`
  >- (
    xapp_spec (Q.ISPEC`PAIR_TYPE (VECTOR_TYPE NUM) NUM` ARRAY_OF_sub_spec)>>
    qexistsl_tac [`READ fs fd is s1`,`vals`,`b.root`]>>
    simp[]>>
    xsimpl)>>
  Cases_on`EL b.root vals`>>
  rename1`EL b.root vals = (row,n)`>>
  Cases_on`row`>>
  rename1`EL b.root vals = (Vector xs,n)`>>
  `child_row vals b.root = xs ∧ child_count vals b.root = n` by
    simp[child_row_def,child_count_def,toList_thm]>>
  fs[PAIR_TYPE_def]>>
  xmatch>>
  xlet_autop>>
  xlet_autop>>
  reverse xif
  >- (
    xlet_autop>>
    xraise>>
    xsimpl>>
    simp[Fail_exn_def]>>
    qexists_tac`s1`>>
    xsimpl)>>
  `LENGTH xs = w` by fs[length_def,Abbr`w`,Abbr`vw`]>>
  `row_ok vw w xs (child_vars vw vals b.root)
    (child_clauses vw vals b.root)` by (
    `rows_ok vw w vals` by metis_tac[vals_ok_rows_ok]>>
    pop_assum mp_tac>>
    simp[rows_ok_def]>>
    disch_then (qspec_then `b.root` mp_tac)>>
    simp[])>>
  xlet`POSTv bv. VALS valsv1 vals * READ fs fd is s1 *
    &BOOL (all_set (Vector xs) vw (LENGTH cs)) bv`
  >- (
    xapp>>
    qexistsl_tac [`VALS valsv1 vals * READ fs fd is s1`,`vw`,`Vector xs`,
      `LENGTH cs`]>>
    conj_tac
    >- (
      simp[]>>
      irule all_set_pre_thm>>
      fs[row_ok_def,toList_thm]>>
      simp[Abbr`w`,Abbr`vw`])>>
    xsimpl)>>
  reverse xif
  >- (
    xlet_autop>>
    xraise>>
    xsimpl>>
    simp[Fail_exn_def]>>
    qexists_tac`s1`>>
    xsimpl)>>
  `ddnnf X (bdnnf_dag b) b.root ∧
    (∀a. sat a (bdnnf_dag b) b.root ⇒ EVERY (satisfies_cclause a) cs) ∧
    double_missing (Vector ms) (Vector xs) nv n =
      CARD (models X {a | sat a (bdnnf_dag b) b.root})` by (
    drule root_ok>>
    disch_then (qspecl_then [`xs`,`b.root`,`nv`,`ms`,`Jx`] mp_tac)>>
    simp[Abbr`w`,Abbr`vw`])>>
  xapp>>
  qexistsl_tac [`VALS valsv1 vals * READ fs fd is s1`,`Vector ms`,`nv`,
    `Vector xs`,`n`]>>
  conj_tac
  >- (
    simp[]>>
    irule double_missing_pre_thm>>
    qx_gen_tac`y`>>
    strip_tac>>
    `y DIV 30 ≤ nv DIV 30` by simp[DIV_LE_MONOTONE]>>
    `y DIV 30 < vw ∧ y DIV 30 < w` by simp[Abbr`w`,Abbr`vw`]>>
    metis_tac[get_bit_pre_thm])>>
  `∀a. EVERY (satisfies_vcclause a) fml ⇔ EVERY (satisfies_cclause a) cs` by (
    gen_tac>>
    simp[Abbr`cs`]>>
    irule drop_tauts_thm>>
    qpat_x_assum`EVERY _ fml` mp_tac>>
    simp[EVERY_MEM]>>
    metis_tac[])>>
  xsimpl>>
  rw[]>>
  qexists_tac`s1`>>
  xsimpl
QED

(*** The clauses of a proof step ***)

val res = cml_trans_pre "neg_shown_pre" neg_shown_def;
val res = cml_trans neg_children_def;
val res = cml_trans LLOOKUP_def;
val res = cml_trans_pre "arc_clause_pre"
  (arc_clause_def |> REWRITE_RULE [MEMBER_INTRO]);

Theorem neg_shown_pre_thm:
  ∀ls acc.
  lits_ok nv ls ∧ row_ok vw w xs X V ∧ nv DIV 30 < vw ⇒
  neg_shown_pre (Vector xs) ls acc
Proof
  Induct>>
  rw[Once (fetch "-" "neg_shown_pre_def")]>>
  fs[lits_ok_def]>>
  drule_then irule get_bit_pre_thm>>
  irule LESS_EQ_LESS_TRANS>>
  qexists_tac`nv DIV 30`>>
  fs[row_ok_def]>>
  irule DIV_LE_MONOTONE>>
  simp[]
QED

Theorem arc_clause_pre_thm:
  node_ok nv i nd ∧ row_ok vw w xs X V ∧ nv DIV 30 < vw ⇒
  arc_clause_pre (Vector xs) nv i nd k
Proof
  rw[fetch "-" "arc_clause_pre_def"]>>
  gvs[node_ok_def,LLOOKUP_THM]>>
  irule neg_shown_pre_thm>>
  rpt (first_assum (irule_at Any))>>
  fs[EVERY_EL]>>
  first_x_assum drule>>
  simp[]
QED

(*** The stored clauses ***)

(* The array fmlls holds clauses that every assignment in M satisfies, and
  dml and b are fit for checking a clause against them *)
Definition store_ok_def:
  store_ok M fmlls dml b ⇔
  dm_ok fmlls dml b ∧
  (∃dm. dm_rel dm dml b) ∧
  ∃fm. fml_rel fm fmlls ∧ ∀a c. a ∈ M ∧ c ∈ FRANGE fm ⇒ satisfies_vcclause a c
End

Theorem store_ok_start:
  EVERY (λc. bnd_clause c sz) cs ∧ (∀a. a ∈ M ⇒ EVERY (satisfies_vcclause a) cs) ⇒
  store_ok M (build_cfml_list k cs n) (REPLICATE sz 0) 1
Proof
  rw[store_ok_def]
  >- metis_tac[dm_ok_REPLICATE,bnd_fml_build_cfml_list]
  >- metis_tac[dm_rel_FEMPTY_REPLICATE]>>
  irule_at Any fml_rel_build_cfml_list>>
  fs[range_build_cfml,EVERY_MEM]
QED

Theorem store_ok_rup:
  store_ok M fmlls dml b ∧
  is_rup_list fmlls dml b c hs = (T,dml',b') ⇒
  store_ok M fmlls dml' b' ∧ LENGTH dml ≤ LENGTH dml' ∧
  bnd_clause c (LENGTH dml') ∧
  ∀a. a ∈ M ⇒ satisfies_vcclause a c
Proof
  strip_tac>>
  fs[store_ok_def]>>
  drule_all dm_ok_is_rup_list>>
  strip_tac>>
  drule_all is_rup_list>>
  strip_tac>>
  fs[dm_ok_def]>>
  drule_all bnd_fml_is_rup_list>>
  strip_tac>>
  rw[]
  >- metis_tac[]
  >- metis_tac[]>>
  drule_then irule is_rup_sound>>
  simp[satisfies_vcfml_def,satisfies_fml_gen_def]
QED

Theorem store_ok_insert:
  store_ok M fmlls dml b ∧ bnd_clause c (LENGTH dml) ∧
  (∀a. a ∈ M ⇒ satisfies_vcclause a c) ⇒
  store_ok M (insert_vcc_list fmlls n c) dml b
Proof
  rw[store_ok_def]
  >- (
    fs[dm_ok_def]>>
    irule bnd_fml_insert_vcc_list>>
    simp[])>>
  drule fml_rel_insert_vcc_list>>
  disch_then (irule_at Any)>>
  simp[insert_vcc_def,FRANGE_FUPDATE,GSYM fmap_domsub]>>
  metis_tac[FRANGE_DOMSUB_SUBSET,SUBSET_DEF]
QED

Theorem store_ok_delete:
  store_ok M fmlls dml b ⇒ store_ok M (delete_list vcc_none fmlls i) dml b
Proof
  rw[store_ok_def]
  >- (
    fs[dm_ok_def,bnd_fml_def,any_el_delete_list]>>
    rw[]>>
    metis_tac[])>>
  drule fml_rel_delete_list>>
  disch_then (irule_at Any)>>
  metis_tac[FRANGE_DOMSUB_SUBSET,SUBSET_DEF]
QED

Theorem store_ok_delete_ids:
  ∀hs fmlls.
  store_ok M fmlls dml b ⇒ store_ok M (delete_ids_list vcc_none fmlls hs) dml b
Proof
  fs[delete_ids_list_def]>>
  Induct>>
  rw[]>>
  first_x_assum irule>>
  simp[store_ok_delete]
QED

(* An empty clause *)
Theorem no_assignments:
  (∀a. a ∈ M ⇒ satisfies_vcclause a (Vector [])) ⇒ M = {}
Proof
  simp[satisfies_vcclause_def,satisfies_cclause_def,toList_thm,EXTENSION]
QED

Theorem store_ok_resize:
  store_ok M fmlls dml b ∧ resize_dm dml b c = (dml',b') ∧
  (∀a. a ∈ M ⇒ satisfies_vcclause a c) ⇒
  store_ok M (insert_vcc_list fmlls n c) dml' b'
Proof
  strip_tac>>
  irule store_ok_insert>>
  drule bnd_clause_resize_dm>>
  drule resize_dm_LENGTH>>
  fs[store_ok_def,dm_ok_def]>>
  drule_all stamps_ok_resize_dm>>
  fs[resize_dm_def]>>
  drule_all dm_rel_reset_dm_list>>
  metis_tac[bnd_fml_le]
QED

(*** The assignments for which a proof derives a contradiction ***)

(* missing for the circuit in the file fcs, or none if fcs is not a circuit
  file for nv variables *)
Definition file_missing_def:
  file_missing nv X fcs fml =
  {a | ∃bd. parse_bdnnf fcs = SOME bd ∧ bd.nvars = nv ∧
    a ∈ missing nv X (bdnnf_dag bd) bd.root fml}
End

(* The clauses of the formula hold for every missing assignment *)
Theorem store_ok_formula:
  EVERY (λc. EVERY (λl. l ≠ 0 ∧ var_ilit l ≤ nv) (toList c)) fml ∧ nv < sz ⇒
  store_ok (file_missing nv X fcs fml) (build_cfml_list k fml n)
    (REPLICATE sz 0) 1
Proof
  strip_tac>>
  irule store_ok_start>>
  conj_tac
  >- (
    rw[file_missing_def]>>
    drule_then irule formula_clauses_missing>>
    fs[EVERY_MEM]>>
    metis_tac[])>>
  fs[EVERY_MEM,bnd_clause_EVERY,GSYM var_ilit_def]>>
  rw[]>>
  first_x_assum drule_all>>
  simp[]
QED

(* What a finished proof shows about the circuit file fcs *)
Definition proof_ok_def:
  proof_ok nv X fcs fml ⇔
  ∃bd. parse_bdnnf fcs = SOME bd ∧ bd.nvars = nv ∧
    ∀w. EVERY (satisfies_vcclause w) fml ⇒
      shown_sat X w (bdnnf_dag bd) bd.root
End

Theorem shown_sat_true:
  nodes_ok nv (bdnnf_dag bd) ⇒ shown_sat X w (bdnnf_dag bd) 1
Proof
  rw[bdnnf_dag_def]>>
  drule nodes_ok_dag_ok>>
  strip_tac>>
  drule shown_sat_node>>
  simp[node_val_lit_alg]
QED

Theorem rd_at_Done:
  rd_at nv fcs ns (Done root tp) s ⇒
  ∃bd. parse_bdnnf fcs = SOME bd ∧ bd.nvars = nv ∧ bd.root = root
Proof
  rw[rd_at_def]>>
  simp[]
QED

Theorem proof_ok_empty:
  file_missing nv X fcs fml = {} ∧ rd_at nv fcs ns (Done root tp) s ⇒
  proof_ok nv X fcs fml
Proof
  strip_tac>>
  drule rd_at_Done>>
  rw[proof_ok_def]>>
  `missing bd.nvars X (bdnnf_dag bd) bd.root fml = {}` by
    fs[file_missing_def,EXTENSION]>>
  fs[missing_empty]
QED

(* The root of a circuit that is always true is node 1 *)
Theorem proof_ok_true:
  rd_at nv fcs ns (Done 1 tp) s ⇒ proof_ok nv X fcs fml
Proof
  strip_tac>>
  drule rd_at_Done>>
  rw[proof_ok_def]>>
  drule parse_bdnnf_nodes_ok>>
  simp[]>>
  metis_tac[shown_sat_true]
QED

(*** The nodes that a step can name ***)

(* The nodes ns of the circuit file fcs have been read, up to the position nxt
  with s left to read. Node n is the last one read; it is nd1, and node n - 1
  is nd2. With n = 0 the file has been read to its end, and no node can be
  named any more. *)
Definition held_def:
  held nv fcs ns nxt n nd1 nd2 s ⇔
  rd_at nv fcs ns nxt s ∧
  if n = 0 then ∃root tp. nxt = Done root tp
  else
    n = LENGTH ns + 1 ∧
    nodes_ok nv (ns ++ [(1,And [] [] []); (0,Or [])]) ∧
    ∃rest. ns ++ [(1,And [] [] []); (0,Or [])] = (n,nd1)::(n-1,nd2)::rest
End

Theorem held_start:
  rd_at nv fcs [] nxt s ⇒ held nv fcs [] nxt 1 (And [] [] []) (Or []) s
Proof
  rw[held_def]>>
  simp[nodes_ok_def,node_ok_def,lits_ok_def]
QED

Theorem held_end:
  rd_at nv fcs ns (Done root tp) s ⇒ held nv fcs ns (Done root tp) 0 nd1 nd2 s
Proof
  rw[held_def]
QED

Theorem held_next:
  held nv fcs ns (More rp) n nd1 nd2 s ∧ node_ok nv (LENGTH ns + 2) nd ∧
  rd_at nv fcs ((LENGTH ns + 2,nd)::ns) nxt s' ⇒
  held nv fcs ((LENGTH ns + 2,nd)::ns) nxt (n + 1) nd nd1 s'
Proof
  rw[held_def]>>
  simp[nodes_ok_def]
QED

Theorem held_dels:
  held nv fcs ns (Dels self pl len) n nd1 nd2 s ∧ rd_at nv fcs ns nxt s' ⇒
  held nv fcs ns nxt n nd1 nd2 s'
Proof
  rw[held_def]>>
  fs[]
QED

(* Node j is nd *)
Definition is_held_def:
  is_held n nd1 nd2 j nd ⇔ j = n ∧ nd = nd1 ∨ j + 1 = n:num ∧ nd = nd2
End

Theorem held_node:
  held nv fcs ns nxt n nd1 nd2 s ∧ 2 ≤ j ∧ is_held n nd1 nd2 j nd ⇒
  node_ok nv j nd ∧
  ∀bd. parse_bdnnf fcs = SOME bd ⇒
    ∃ms ns'. bdnnf_dag bd = ms ++ (j,nd)::ns'
Proof
  strip_tac>>
  `rd_at nv fcs ns nxt s ∧
    nodes_ok nv (ns ++ [(1,And [] [] []); (0,Or [])]) ∧
    ∃ps rs. ns ++ [(1,And [] [] []); (0,Or [])] = ps ++ (j,nd)::rs` by (
    fs[held_def,is_held_def]>>
    gvs[]>>
    metis_tac[APPEND])>>
  conj_tac
  >- metis_tac[nodes_ok_append,nodes_ok_def]>>
  rw[]>>
  drule_all rd_at_nodes>>
  strip_tac>>
  fs[bdnnf_dag_def]>>
  metis_tac[APPEND_ASSOC,APPEND]
QED

Theorem arc_step_pre:
  held nv fcs ns nxt n nd1 nd2 s ∧ 2 ≤ j ∧ is_held n nd1 nd2 j nd ∧
  row_ok (nv DIV 30 + 1) w xs X Jx ⇒
  arc_clause_pre (Vector xs) nv j nd k
Proof
  strip_tac>>
  irule arc_clause_pre_thm>>
  first_assum (irule_at (Pos last))>>
  simp[]>>
  metis_tac[held_node]
QED

Theorem arc_step_ok:
  held nv fcs ns nxt n nd1 nd2 s ∧ 2 ≤ j ∧ is_held n nd1 nd2 j nd ∧
  row_ok (nv DIV 30 + 1) w xs X Jx ∧
  arc_clause (Vector xs) nv j nd k = SOME c ∧
  a ∈ file_missing nv X fcs fml ⇒
  satisfies_vcclause a (Vector c)
Proof
  rewrite_tac[file_missing_def]>>
  simp[]>>
  strip_tac>>
  `∃ms ns'. bdnnf_dag bd = ms ++ (j,nd)::ns'` by metis_tac[held_node]>>
  drule parse_bdnnf_nodes_ok>>
  strip_tac>>
  simp[satisfies_vcclause_def,toList_thm]>>
  irule arc_clause_missing>>
  qexistsl_tac [`X`,`fml`,`j`,`k`,`ms`,`nd`,`ns'`,`nv`,`bd.root`,`Vector xs`]>>
  qpat_x_assum`bdnnf_dag bd = _` (assume_tac o SYM)>>
  simp[]>>
  rpt conj_tac
  >- metis_tac[shown_sat_true]
  >- (
    rw[]>>
    drule_then irule get_bit_row>>
    `v DIV 30 ≤ bd.nvars DIV 30` by simp[DIV_LE_MONOTONE]>>
    simp[])>>
  metis_tac[]
QED

Theorem notroot_step_ok:
  rd_at nv fcs ns (Done root tp) s ∧ root ≠ 0 ∧
  a ∈ file_missing nv X fcs fml ⇒
  satisfies_vcclause a (Vector (notroot_clause nv root))
Proof
  strip_tac>>
  drule rd_at_Done>>
  strip_tac>>
  gvs[file_missing_def]>>
  simp[satisfies_vcclause_def,toList_thm]>>
  metis_tac[notroot_clause_missing]
QED

(*** The forward pass: checks the proof, with the circuit read as far as
  needed ***)

Quote add_cakeml:
  fun step_error id s =
    "c The step for clause " ^ Int.toString id ^ " of the proof: " ^ s ^ "\n"
End

Theorem step_error_spec:
  NUM id idv ∧ STRING_TYPE s sv
  ⇒
  app (p : 'ffi ffi_proj) ^(fetch_v "step_error" (get_ml_prog_state()))
    [idv; sv]
    emp
    (POSTv v. &(∃s'. STRING_TYPE s' v))
Proof
  rw[]>>
  xcf "step_error" (get_ml_prog_state ())>>
  rpt xlet_autop>>
  xapp>>
  xsimpl>>
  metis_tac[]
QED

(* Reads the circuit up to node j, for the step for clause id *)
Quote add_cakeml:
  fun fetch_node id nv j nxt i nd1 nd2 cis =
    if j <= i then (nxt,(i,(nd1,nd2)))
    else
      case nxt of
        More rp =>
        (case rd_next nv rp cis of (nd,nxt) =>
          fetch_node id nv j nxt (i+1) nd nd1 cis)
      | Dels self pl len =>
        fetch_node id nv j (skip_dels self pl len cis) i nd1 nd2 cis
      | Done r top => raise Fail (step_error id "the circuit has no such node")
End

Theorem fetch_node_spec:
  ∀k ns nxt nxtv n nnv nd1 nd1v nd2 nd2v s.
  k = rd_left nxt s ∧ NUM id idv ∧
  NUM nv nvv ∧ NUM j jv ∧ NUM n nnv ∧ DDNNF_PARSING_RDNEXT_TYPE nxt nxtv ∧
  DDNNF_NODE_TYPE NUM nd1 nd1v ∧ DDNNF_NODE_TYPE NUM nd2 nd2v ∧
  held nv cs ns nxt n nd1 nd2 s
  ⇒
  app (p : 'ffi ffi_proj) ^(fetch_v "fetch_node" (get_ml_prog_state()))
    [idv; nvv; jv; nxtv; nnv; nd1v; nd2v; cis]
    (READ fs fd cis s)
    (POSTve
      (λv. SEP_EXISTS ns' nxt' n' nd1' nd2' s'.
        READ fs fd cis s' *
        &(PAIR_TYPE DDNNF_PARSING_RDNEXT_TYPE (PAIR_TYPE NUM
            (PAIR_TYPE (DDNNF_NODE_TYPE NUM) (DDNNF_NODE_TYPE NUM)))
            (nxt',(n',(nd1',nd2'))) v ∧
          held nv cs ns' nxt' n' nd1' nd2' s'))
      (λe. SEP_EXISTS s'. READ fs fd cis s' * &Fail_exn e))
Proof
  completeInduct_on`k`>>
  rw[]>>
  xcf "fetch_node" (get_ml_prog_state ())>>
  xlet_autop>>
  xif
  >- (
    rpt xlet_autop>>
    xcon>>
    xsimpl>>
    simp[PAIR_TYPE_def]>>
    rpt (first_assum (irule_at Any))>>
    simp[SEP_IMP_REFL_gc])>>
  reverse (namedCases_on`nxt` ["rp","self pl len","root tp"])>>
  gvs[DDNNF_PARSING_RDNEXT_TYPE_def]>>
  xmatch
  >- (
    xlet_autop>>
    xlet_autop>>
    xraise>>
    xsimpl>>
    simp[Fail_exn_def]>>
    irule_at Any SEP_IMP_REFL_gc>>
    metis_tac[])
  >- (
    xlet`POSTve
      (λv. SEP_EXISTS nxt s'.
        READ fs fd cis s' *
        &(DDNNF_PARSING_RDNEXT_TYPE nxt v ∧ rd_at nv cs ns nxt s' ∧
          rd_left nxt s' < rd_left (Dels self pl len) s))
      (λe. SEP_EXISTS s'. READ fs fd cis s' * &Fail_exn e)`
    >- (
      xapp>>
      fs[held_def]>>
      metis_tac[])
    >- xsimpl>>
    rename1`DDNNF_PARSING_RDNEXT_TYPE nxt nxtv`>>
    drule_all held_dels>>
    strip_tac>>
    first_x_assum (qspec_then `rd_left nxt s'` mp_tac)>>
    impl_tac
    >- simp[]>>
    disch_then (qspecl_then [`ns`,`nxt`,`nxtv`,`n`,`nnv`,`nd1`,`nd1v`,`nd2`,
      `nd2v`,`s'`] mp_tac)>>
    impl_tac
    >- simp[]>>
    strip_tac>>
    xapp)>>
  xlet`POSTve
    (λv. SEP_EXISTS nd nxt s'.
      READ fs fd cis s' *
      &(PAIR_TYPE (DDNNF_NODE_TYPE NUM) DDNNF_PARSING_RDNEXT_TYPE
          (nd,nxt) v ∧ node_ok nv (LENGTH ns + 2) nd ∧
        rd_at nv cs ((LENGTH ns + 2,nd)::ns) nxt s' ∧
        rd_left nxt s' < rd_left (More rp) s))
    (λe. SEP_EXISTS s'. READ fs fd cis s' * &Fail_exn e)`
  >- (
    xapp>>
    fs[held_def]>>
    metis_tac[])
  >- xsimpl>>
  qpat_x_assum`PAIR_TYPE _ _ _ _`
    (strip_assume_tac o SRULE [PAIR_TYPE_def])>>
  xmatch>>
  xlet_autop>>
  rename1`DDNNF_NODE_TYPE NUM nd ndv`>>
  rename1`DDNNF_PARSING_RDNEXT_TYPE nxt nxtv`>>
  rename1`NUM (n + 1) nnv1`>>
  drule_all held_next>>
  strip_tac>>
  first_x_assum (qspec_then `rd_left nxt s'` mp_tac)>>
  impl_tac
  >- simp[]>>
  disch_then (qspecl_then [`(LENGTH ns + 2,nd)::ns`,`nxt`,`nxtv`,`n + 1`,
    `nnv1`,`nd`,`ndv`,`nd1`,`nd1v`,`s'`] mp_tac)>>
  impl_tac
  >- simp[]>>
  strip_tac>>
  xapp
QED

(* Stores the clause v, which holds without a check, under id *)
Quote add_cakeml:
  fun add_clause id v fml carr b =
    case resize_dm carr b v of (carr,b) =>
      (insert_clause_arr fml id v,(carr,b))
End

Theorem add_clause_spec:
  NUM id idv ∧ vcclause_TYPE c cv ∧ NUM b bv ∧ store_ok M fmlls dml b ∧
  (∀a. a ∈ M ⇒ satisfies_vcclause a c)
  ⇒
  app (p : 'ffi ffi_proj) ^(fetch_v "add_clause" (get_ml_prog_state()))
    [idv; cv; fmlv; carrv; bv]
    (ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF NUM carrv dml)
    (POSTv v. SEP_EXISTS fmlv' fmlls' carrv' dml' b' bv'.
      ARRAY_OF vcclause_TYPE fmlv' fmlls' * ARRAY_OF NUM carrv' dml' *
      &(v = Conv NONE [fmlv'; Conv NONE [carrv'; bv']] ∧ NUM b' bv' ∧
        store_ok M fmlls' dml' b'))
Proof
  rw[]>>
  xcf "add_clause" (get_ml_prog_state ())>>
  xlet`POSTv v. SEP_EXISTS carrv' dml' b' bv'.
    ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF NUM carrv' dml' *
    &(v = Conv NONE [carrv'; bv'] ∧ NUM b' bv' ∧
      resize_dm dml b c = (dml',b'))`
  >- (
    xapp>>
    qexistsl_tac [`ARRAY_OF vcclause_TYPE fmlv fmlls`,`c`,`b`,`dml`]>>
    fs[store_ok_def,dm_ok_def]>>
    xsimpl>>
    rw[PAIR_TYPE_def]>>
    simp[SEP_IMP_REFL_gc])>>
  gvs[]>>
  xmatch>>
  drule_all store_ok_resize>>
  disch_then (qspec_then `id` assume_tac)>>
  rpt xlet_autop>>
  xcon>>
  xsimpl>>
  metis_tac[SEP_IMP_REFL_gc]
QED

val res = cml_trans notroot_clause_def;

(* Node j, which is node n or the one before it *)
Quote add_cakeml:
  fun held_nd id j n nd1 nd2 =
    if j = n then nd1
    else if j + 1 = n then nd2
    else raise Fail (step_error id
      "it goes back in the circuit by more than one node")
End

Theorem held_nd_spec:
  NUM id idv ∧ NUM j jv ∧ NUM n nnv ∧
  DDNNF_NODE_TYPE NUM nd1 nd1v ∧ DDNNF_NODE_TYPE NUM nd2 nd2v
  ⇒
  app (p : 'ffi ffi_proj) ^(fetch_v "held_nd" (get_ml_prog_state()))
    [idv; jv; nnv; nd1v; nd2v]
    emp
    (POSTve
      (λv. &(∃nd. DDNNF_NODE_TYPE NUM nd v ∧ is_held n nd1 nd2 j nd))
      (λe. &Fail_exn e))
Proof
  rw[is_held_def]>>
  xcf "held_nd" (get_ml_prog_state ())>>
  xlet_autop>>
  xif
  >- (
    xvar>>
    xsimpl>>
    metis_tac[])>>
  xlet_autop>>
  xlet_autop>>
  xif
  >- (
    xvar>>
    xsimpl>>
    metis_tac[])>>
  xlet_autop>>
  xlet_autop>>
  xraise>>
  xsimpl>>
  simp[Fail_exn_def]>>
  metis_tac[]
QED

(* Checks the steps from the next one on. nxt, n, nd1 and nd2 are the position
  in the circuit file, i is the node mentioned last, next the next new clause
  id, and fml, carr and b are the clauses and the assignment of the RUP check.
  The steps are in s from position j on, and then in the rest of the file. *)
Quote add_cakeml:
  fun check_steps nv xm nxt n nd1 nd2 i next fml carr b cis is s j =
    case step_at nv i next s j of
      Cut =>
      (case next_chunk is s j of
        Some s =>
          check_steps nv xm nxt n nd1 nd2 i next fml carr b cis is s 0
      | None =>
        case rd_to_end nv nxt cis of (root,nxt) =>
          if root = 1 then ()
          else raise Fail "c The proof ends without the empty clause\n")
    | Next step id i next j =>
    case step of
      Lemma ls hs =>
        let val v = Vector.fromList ls in
          case is_rup_arr id fml carr b v hs of (carr,b) =>
          if List.null ls then
            (case rd_to_end nv nxt cis of (root,nxt) => ())
          else
            check_steps nv xm nxt n nd1 nd2 i next
              (insert_clause_arr fml id v) carr b cis is s j
        end
    | Arc nd k =>
      if nd < 2 then
        raise Fail (step_error id "the circuit has no such node")
      else
      (case fetch_node id nv nd nxt n nd1 nd2 cis of (nxt,(n,(nd1,nd2))) =>
        case arc_clause xm nv nd (held_nd id nd n nd1 nd2) k of
          None => raise Fail (step_error id "the node has no such arc")
        | Some c =>
          case add_clause id (Vector.fromList c) fml carr b of (fml,(carr,b)) =>
            check_steps nv xm nxt n nd1 nd2 i next fml carr b
              cis is s j)
    | Notroot =>
      (case rd_to_end nv nxt cis of (root,nxt) =>
        if root = 1 then ()
        else if root = 0 then
          check_steps nv xm nxt 0 nd1 nd2 i next fml carr b cis is s j
        else
          case add_clause id (Vector.fromList (notroot_clause nv root))
              fml carr b of (fml,(carr,b)) =>
            check_steps nv xm nxt 0 nd1 nd2 i next fml carr b
              cis is s j)
    | Delete hs =>
        (delete_ids_arr vcc_none fml hs;
         check_steps nv xm nxt n nd1 nd2 i next fml carr b cis is s j)
End

Theorem rd_to_end_READ2:
  NUM nv nvv ∧ DDNNF_PARSING_RDNEXT_TYPE nxt nxtv ∧ rd_at nv cs ns nxt s2 ∧
  fd1 ≠ fd2
  ⇒
  app (p : 'ffi ffi_proj) ^(fetch_v "rd_to_end" (get_ml_prog_state()))
    [nvv; nxtv; cis]
    (READ2 fs fd1 is s1 fd2 cis s2)
    (POSTve
      (λv. SEP_EXISTS root rootv nxtv' tp ns' s2'.
        READ2 fs fd1 is s1 fd2 cis s2' *
        &(v = Conv NONE [rootv; nxtv'] ∧ NUM root rootv ∧
          DDNNF_PARSING_RDNEXT_TYPE (Done root tp) nxtv' ∧
          rd_at nv cs ns' (Done root tp) s2'))
      (λe. SEP_EXISTS s1' s2'.
        READ2 fs fd1 is s1' fd2 cis s2' *
        &Fail_exn e))
Proof
  rw[READ2_snd]>>
  xpull>>
  xapp>>
  qexistsl_tac [`HELD fs k fd1 is s1`,`s2`,`nv`,`forwardFD fs fd1 k`,
    `fd2`,`cs`]>>
  conj_tac
  >- metis_tac[]>>
  xsimpl>>
  conj_tac
  >- (
    rw[PAIR_TYPE_def]>>
    rpt (first_assum (irule_at Any))>>
    qexists_tac`k`>>
    xsimpl)>>
  qx_genl_tac [`e`,`s2'`]>>
  strip_tac>>
  qexistsl_tac [`s1`,`s2'`,`k`]>>
  xsimpl
QED

Theorem check_steps_spec:
  ∀l ns nxt nxtv n nnv nd1 nd1v nd2 nd2v i iv next nextv fmlv fmlls carrv dml
    b bv cs1 s sv j jv t1.
  2 * LENGTH t1 + (strlen s - j) = l ∧ j ≤ strlen s ∧
  STRING_TYPE s sv ∧ NUM j jv ∧
  NUM nv nvv ∧ VECTOR_TYPE NUM (Vector ms) xmv ∧
  DDNNF_PARSING_RDNEXT_TYPE nxt nxtv ∧ NUM n nnv ∧
  DDNNF_NODE_TYPE NUM nd1 nd1v ∧ DDNNF_NODE_TYPE NUM nd2 nd2v ∧
  NUM i iv ∧ NUM next nextv ∧ NUM b bv ∧
  fd1 ≠ fd2 ∧ row_ok (nv DIV 30 + 1) w ms X Jx ∧
  held nv fcs ns nxt n nd1 nd2 cs1 ∧
  store_ok (file_missing nv X fcs fml) fmlls dml b
  ⇒
  app (p : 'ffi ffi_proj) ^(fetch_v "check_steps" (get_ml_prog_state()))
    [nvv; xmv; nxtv; nnv; nd1v; nd2v; iv; nextv; fmlv; carrv; bv; cis; is;
     sv; jv]
    (ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF NUM carrv dml *
      READ2 fs fd1 is t1 fd2 cis cs1)
    (POSTve
      (λv. SEP_EXISTS t1' cs1'.
        READ2 fs fd1 is t1' fd2 cis cs1' *
        &(UNIT_TYPE () v ∧ proof_ok nv X fcs fml))
      (λe. SEP_EXISTS t1' cs1'.
        READ2 fs fd1 is t1' fd2 cis cs1' * &Fail_exn e))
Proof
  completeInduct_on`l`>>
  rw[]>>
  xcf "check_steps" (get_ml_prog_state ())>>
  `rd_at nv fcs ns nxt cs1` by fs[held_def]>>
  xlet`POSTv v.
    ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF NUM carrv dml *
    READ2 fs fd1 is t1 fd2 cis cs1 *
    &DDNNF_CHECK_STEP_RESULT_TYPE (step_at nv i next s j) v`
  >- (
    xapp>>
    qexistsl_tac [`ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF NUM carrv dml *
      READ2 fs fd1 is t1 fd2 cis cs1`,`s`,`nv`,`next`,`j`,`i`]>>
    simp[step_at_pre]>>
    xsimpl)>>
  Cases_on`step_at nv i next s j`>>
  fs[DDNNF_CHECK_STEP_RESULT_TYPE_def]
  >- suspend "Cut">>
  xmatch>>
  drule step_at_range>>
  simp[]>>
  strip_tac>>
  rename1`step_at nv i next s j = Next step id1 i1 next1 j1`>>
  first_x_assum (qspec_then `2 * LENGTH t1 + (strlen s - j1)` mp_tac)>>
  impl_tac
  >- simp[]>>
  strip_tac>>
  namedCases_on`step` ["cl hs","jd kd","","hs"]>>
  gvs[DDNNF_CHECK_PSTEP_TYPE_def]
  >- suspend "Lemma"
  >- suspend "Arc"
  >- suspend "Notroot"
  >- suspend "Delete"
QED

Resume check_steps_spec[Cut]:
  xmatch>>
  xlet`POSTve
    (λv. SEP_EXISTS res rest.
      ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF NUM carrv dml *
      READ2 fs fd1 is rest fd2 cis cs1 *
      &(OPTION_TYPE STRING_TYPE res v ∧
        DROP j (explode s) ++ t1 =
          (case res of NONE => "" | SOME s' => explode s') ++ rest ∧
        (res ≠ NONE ⇒ LENGTH rest < LENGTH t1)))
    (λe. SEP_EXISTS t1' cs1'.
      READ2 fs fd1 is t1' fd2 cis cs1' *
      &Fail_exn e)`
  >- (
    simp[READ2_fst]>>
    xpull>>
    xapp>>
    qexistsl_tac [`ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF NUM carrv dml *
      HELD fs k fd2 cis cs1`,`t1`,`s`,`j`,`forwardFD fs fd2 k`,
      `fd1`]>>
    simp[]>>
    xsimpl>>
    conj_tac
    >- (
      qx_genl_tac [`v`,`res`,`rest`]>>
      strip_tac>>
      qexistsl_tac [`res`,`rest`,`k`]>>
      simp[]>>
      xsimpl)>>
    qx_genl_tac [`e`,`t2`]>>
    strip_tac>>
    qexistsl_tac [`t2`,`cs1`,`k`]>>
    xsimpl)
  >- xsimpl>>
  Cases_on`res`>>
  gvs[OPTION_TYPE_def]>>
  xmatch
  >- (
    qabbrev_tac`rest = DROP j (explode s) ++ t1`>>
    xlet`POSTve
      (λv. SEP_EXISTS root rootv nxtv' tp ns' cs2.
        READ2 fs fd1 is rest fd2 cis cs2 *
        &(v = Conv NONE [rootv; nxtv'] ∧ NUM root rootv ∧
          DDNNF_PARSING_RDNEXT_TYPE (Done root tp) nxtv' ∧
          rd_at nv fcs ns' (Done root tp) cs2))
      (λe. SEP_EXISTS t1' cs1'.
        READ2 fs fd1 is t1' fd2 cis cs1' *
        &Fail_exn e)`
    >- (
      xapp_spec rd_to_end_READ2>>
      qexistsl_tac [`ARRAY_OF vcclause_TYPE fmlv fmlls *
        ARRAY_OF NUM carrv dml`,`cs1`,`rest`,`nv`,`is`,
        `fs`,`fd2`,`fd1`,`fcs`]>>
      conj_tac
      >- (
        simp[]>>
        metis_tac[])>>
      xsimpl)
    >- xsimpl>>
    gvs[]>>
    xmatch>>
    xlet_autop>>
    xif
    >- (
      gvs[]>>
      drule proof_ok_true>>
      strip_tac>>
      xcon>>
      xsimpl>>
      qexistsl_tac [`rest`,`cs2`]>>
      xsimpl)>>
    xlet_autop>>
    xraise>>
    xsimpl>>
    simp[Fail_exn_def]>>
    qexistsl_tac [`rest`,`cs2`]>>
    xsimpl)>>
  rename1`STRING_TYPE s1 sv1`>>
  first_x_assum (qspec_then `2 * LENGTH rest + strlen s1` mp_tac)>>
  impl_tac
  >- (
    qpat_x_assum`STRCAT _ _ = _` (mp_tac o Q.AP_TERM`LENGTH`)>>
    simp[])>>
  strip_tac>>
  `NUM 0 (Litv (IntLit 0))` by simp[NUM_def,INT_def]>>
  xapp>>
  rpt (first_assum (irule_at Any))>>
  simp[]
QED

Resume check_steps_spec[Lemma]:
  xmatch>>
  rename1`LIST_TYPE INT cl clv`>>
  rename1`LIST_TYPE NUM hs hsv`>>
  xlet_autop>>
  rename1`VECTOR_TYPE INT (Vector cl) vv`>>
  xlet`POSTve
    (λv. SEP_EXISTS carrv' dml' bv' b'.
      ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF NUM carrv' dml' *
      READ2 fs fd1 is t1 fd2 cis cs1 *
      &(v = Conv NONE [carrv'; bv'] ∧ NUM b' bv' ∧
        is_rup_list fmlls dml b (Vector cl) hs = (T,dml',b')))
    (λe. SEP_EXISTS t1' cs1'.
      READ2 fs fd1 is t1' fd2 cis cs1' *
      &Fail_exn e)`
  >- (
    xapp>>
    qexistsl_tac [`READ2 fs fd1 is t1 fd2 cis cs1`,
      `Vector cl`,`hs`,`fmlls`,`b`,`dml`]>>
    conj_tac
    >- (
      qpat_x_assum`store_ok _ _ _ _` mp_tac>>
      simp[store_ok_def]>>
      rw[]>>
      qexists_tac`id1`>>
      simp[])>>
    xsimpl>>
    conj_tac
    >- (
      rw[]>>
      gvs[PAIR_TYPE_def]>>
      rpt (first_assum (irule_at Any))>>
      xsimpl)>>
    rw[]>>
    qexistsl_tac [`t1`,`cs1`]>>
    xsimpl)
  >- xsimpl>>
  xmatch>>
  drule_all store_ok_rup>>
  strip_tac>>
  xlet_autop>>
  xif
  >- (
    xlet`POSTve
      (λv. SEP_EXISTS root rootv nxtv' tp ns' cs2.
        READ2 fs fd1 is t1 fd2 cis cs2 *
        &(v = Conv NONE [rootv; nxtv'] ∧ NUM root rootv ∧
          DDNNF_PARSING_RDNEXT_TYPE (Done root tp) nxtv' ∧
          rd_at nv fcs ns' (Done root tp) cs2))
      (λe. SEP_EXISTS t1' cs1'.
        READ2 fs fd1 is t1' fd2 cis cs1' *
        &Fail_exn e)`
    >- (
      xapp_spec rd_to_end_READ2>>
      qexistsl_tac [`ARRAY_OF vcclause_TYPE fmlv fmlls *
        ARRAY_OF NUM carrv' dml'`,`cs1`,`t1`,`nv`,`is`,
        `fs`,`fd2`,`fd1`,`fcs`]>>
      conj_tac
      >- (
        simp[]>>
        metis_tac[])>>
      xsimpl)
    >- xsimpl>>
    gvs[NULL_EQ]>>
    xmatch>>
    drule no_assignments>>
    strip_tac>>
    drule_all proof_ok_empty>>
    strip_tac>>
    xcon>>
    xsimpl>>
    qexistsl_tac [`t1`,`cs2`]>>
    xsimpl)>>
  xlet_autop>>
  drule_all store_ok_insert>>
  disch_then (qspec_then `id1` assume_tac)>>
  xapp>>
  rpt (first_assum (irule_at Any))>>
  simp[]
QED

Resume check_steps_spec[Arc]:
  xmatch>>
  xlet_autop>>
  xif
  >- (
    xlet_autop>>
    xlet_autop>>
    xraise>>
    xsimpl>>
    simp[Fail_exn_def]>>
    qexistsl_tac [`t1`,`cs1`]>>
    xsimpl>>
    metis_tac[])>>
  xlet`POSTve
    (λv. SEP_EXISTS ns1 nxt1 nxt1v n1 n1v nda ndav ndb ndbv cs2.
      ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF NUM carrv dml *
      READ2 fs fd1 is t1 fd2 cis cs2 *
      &(v = Conv NONE [nxt1v; Conv NONE [n1v; Conv NONE [ndav; ndbv]]] ∧
        DDNNF_PARSING_RDNEXT_TYPE nxt1 nxt1v ∧ NUM n1 n1v ∧
        DDNNF_NODE_TYPE NUM nda ndav ∧ DDNNF_NODE_TYPE NUM ndb ndbv ∧
        held nv fcs ns1 nxt1 n1 nda ndb cs2))
    (λe. SEP_EXISTS t1' cs1'.
      READ2 fs fd1 is t1' fd2 cis cs1' *
      &Fail_exn e)`
  >- (
    simp[READ2_snd]>>
    xpull>>
    xapp>>
    qexistsl_tac [`ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF NUM carrv dml *
      HELD fs k fd1 is t1`,`cs1`,`nv`,`forwardFD fs fd1 k`,`fd2`,
      `fcs`]>>
    conj_tac
    >- (
      simp[]>>
      metis_tac[])>>
    xsimpl>>
    conj_tac
    >- (
      rw[PAIR_TYPE_def]>>
      rpt (first_assum (irule_at Any))>>
      qexists_tac`k`>>
      xsimpl)>>
    qx_genl_tac [`e`,`cs2`]>>
    strip_tac>>
    qexistsl_tac [`t1`,`cs2`,`k`]>>
    xsimpl)
  >- xsimpl>>
  gvs[]>>
  xmatch>>
  xlet`POSTve
    (λv. SEP_EXISTS nd.
      ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF NUM carrv dml *
      READ2 fs fd1 is t1 fd2 cis cs2 *
      &(DDNNF_NODE_TYPE NUM nd v ∧ is_held n1 nda ndb jd nd))
    (λe. SEP_EXISTS t1' cs1'.
      READ2 fs fd1 is t1' fd2 cis cs1' *
      &Fail_exn e)`
  >- (
    xapp>>
    xsimpl>>
    rpt (first_assum (irule_at Any))>>
    rw[]>>
    qexistsl_tac [`t1`,`cs2`]>>
    xsimpl)
  >- xsimpl>>
  rename1`DDNNF_NODE_TYPE NUM nd ndv`>>
  `2 ≤ jd` by simp[]>>
  drule_all_then (qspec_then `kd` assume_tac) arc_step_pre>>
  `∀c a. arc_clause (Vector ms) nv jd nd kd = SOME c ∧
    a ∈ file_missing nv X fcs fml ⇒ satisfies_vcclause a (Vector c)` by
    metis_tac[arc_step_ok]>>
  xlet_autop>>
  qpat_x_assum`OPTION_TYPE _ _ _` mp_tac>>
  Cases_on`arc_clause (Vector ms) nv jd nd kd`>>
  simp[OPTION_TYPE_def]>>
  rpt strip_tac>>
  xmatch
  >- (
    xlet_autop>>
    xlet_autop>>
    xraise>>
    xsimpl>>
    simp[Fail_exn_def]>>
    qexistsl_tac [`t1`,`cs2`]>>
    xsimpl>>
    metis_tac[])>>
  rename1`arc_clause _ _ _ _ _ = SOME c`>>
  xlet_autop>>
  fs[]>>
  xlet`POSTv v. SEP_EXISTS fmlv' fmlls' carrv' dml' b' bv'.
    ARRAY_OF vcclause_TYPE fmlv' fmlls' * ARRAY_OF NUM carrv' dml' *
    READ2 fs fd1 is t1 fd2 cis cs2 *
    &(v = Conv NONE [fmlv'; Conv NONE [carrv'; bv']] ∧ NUM b' bv' ∧
      store_ok (file_missing nv X fcs fml) fmlls' dml' b')`
  >- (
    xapp>>
    qexistsl_tac [`READ2 fs fd1 is t1 fd2 cis cs2`,`fmlls`,
      `dml`,`file_missing nv X fcs fml`]>>
    conj_tac
    >- (
      simp[]>>
      metis_tac[])>>
    xsimpl>>
    rw[]>>
    rpt (first_assum (irule_at Any))>>
    xsimpl)>>
  gvs[]>>
  xmatch>>
  xapp>>
  rpt (first_assum (irule_at Any))>>
  simp[]
QED

Resume check_steps_spec[Notroot]:
  xmatch>>
  xlet`POSTve
    (λv. SEP_EXISTS root rootv nxtv' tp ns' cs2.
      ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF NUM carrv dml *
      READ2 fs fd1 is t1 fd2 cis cs2 *
      &(v = Conv NONE [rootv; nxtv'] ∧ NUM root rootv ∧
        DDNNF_PARSING_RDNEXT_TYPE (Done root tp) nxtv' ∧
        rd_at nv fcs ns' (Done root tp) cs2))
    (λe. SEP_EXISTS t1' cs1'.
      READ2 fs fd1 is t1' fd2 cis cs1' *
      &Fail_exn e)`
  >- (
    xapp_spec rd_to_end_READ2>>
    qexistsl_tac [`ARRAY_OF vcclause_TYPE fmlv fmlls *
      ARRAY_OF NUM carrv dml`,`cs1`,`t1`,`nv`,`is`,
      `fs`,`fd2`,`fd1`,`fcs`]>>
    conj_tac
    >- (
      simp[]>>
      metis_tac[])>>
    xsimpl>>
    rw[]>>
    rpt (first_assum (irule_at Any))>>
    xsimpl)
  >- xsimpl>>
  gvs[]>>
  xmatch>>
  drule held_end>>
  disch_then (qspecl_then [`nd2`,`nd1`] assume_tac)>>
  xlet_autop>>
  xif
  >- (
    gvs[]>>
    drule proof_ok_true>>
    strip_tac>>
    xcon>>
    xsimpl>>
    qexistsl_tac [`t1`,`cs2`]>>
    xsimpl)>>
  `NUM 0 (Litv (IntLit 0))` by simp[NUM_def,INT_def]>>
  xlet_autop>>
  xif
  >- (
    xapp>>
    rpt (first_assum (irule_at Any))>>
    simp[])>>
  xlet_autop>>
  xlet_autop>>
  xlet`POSTv v. SEP_EXISTS fmlv' fmlls' carrv' dml' b' bv'.
    ARRAY_OF vcclause_TYPE fmlv' fmlls' * ARRAY_OF NUM carrv' dml' *
    READ2 fs fd1 is t1 fd2 cis cs2 *
    &(v = Conv NONE [fmlv'; Conv NONE [carrv'; bv']] ∧ NUM b' bv' ∧
      store_ok (file_missing nv X fcs fml) fmlls' dml' b')`
  >- (
    xapp>>
    qexistsl_tac [`READ2 fs fd1 is t1 fd2 cis cs2`,`fmlls`,
      `dml`,`file_missing nv X fcs fml`]>>
    conj_tac
    >- (
      simp[]>>
      metis_tac[notroot_step_ok])>>
    xsimpl>>
    rw[]>>
    rpt (first_assum (irule_at Any))>>
    xsimpl)>>
  gvs[]>>
  xmatch>>
  xapp>>
  rpt (first_assum (irule_at Any))>>
  simp[]
QED

Resume check_steps_spec[Delete]:
  xmatch>>
  rename1`LIST_TYPE NUM hs hsv`>>
  xlet`POSTv uv. SEP_EXISTS fmlls2.
    ARRAY_OF vcclause_TYPE fmlv fmlls2 * ARRAY_OF NUM carrv dml *
    READ2 fs fd1 is t1 fd2 cis cs1 *
    &store_ok (file_missing nv X fcs fml) fmlls2 dml b`
  >- (
    xapp_spec (Q.ISPEC`vcclause_TYPE` (Q.GEN`A` delete_ids_arr_spec))>>
    qexistsl_tac [`ARRAY_OF NUM carrv dml *
      READ2 fs fd1 is t1 fd2 cis cs1`,`hs`,`fmlls`,
      `vcc_none`]>>
    simp[vcc_none_v_thm]>>
    xsimpl>>
    rw[]>>
    qexists_tac`delete_ids_list vcc_none fmlls hs`>>
    simp[store_ok_delete_ids]>>
    xsimpl)>>
  xapp>>
  rpt (first_assum (irule_at Any))>>
  simp[]
QED

Finalise check_steps_spec;

(* cs are the m clauses of the formula and d the shown variables *)
Quote add_cakeml:
  fun check_streams nv m d cs cis is =
    let
      val xm = shown_mask nv d
      val fml = build_cfml_arr (m+1) 1 cs
      val carr = Array.array (nv+1) 0
      val pl = rd_proof_start nv m is
      val nxt = rd_start nv cis
    in
      case pl of At s j =>
      check_steps nv xm nxt 1 (And [] [] []) (Or []) 0 (m+1) fml carr 1
        cis is s j
    end
End

Theorem check_streams_spec:
  NUM nv nvv ∧ NUM (LENGTH fml) mv ∧ OPTION_TYPE (LIST_TYPE NUM) d dv ∧
  LIST_TYPE vcclause_TYPE fml fmlv ∧
  data_vars nv d ⊆ count (nv + 1) ∧
  EVERY (λc. EVERY (λl. l ≠ 0 ∧ var_ilit l ≤ nv) (toList c)) fml ∧
  fd1 ≠ fd2
  ⇒
  app (p : 'ffi ffi_proj) ^(fetch_v "check_streams" (get_ml_prog_state()))
    [nvv; mv; dv; fmlv; cis; is]
    (READ2 fs fd1 is s1 fd2 cis fcs)
    (POSTve
      (λv. SEP_EXISTS s1' cs1'. READ2 fs fd1 is s1' fd2 cis cs1' *
        &(UNIT_TYPE () v ∧ proof_ok nv (data_vars nv d) fcs fml))
      (λe. SEP_EXISTS s1' cs1'.
        READ2 fs fd1 is s1' fd2 cis cs1' * &Fail_exn e))
Proof
  rw[]>>
  xcf "check_streams" (get_ml_prog_state ())>>
  qabbrev_tac`X = data_vars nv d`>>
  xlet`POSTv xmv. SEP_EXISTS ms Jx.
    READ2 fs fd1 is s1 fd2 cis fcs *
    &(VECTOR_TYPE NUM (Vector ms) xmv ∧
      row_ok (nv DIV 30 + 1) (nv DIV 30 + 1) ms X Jx)`
  >- (
    xapp>>
    qexistsl_tac [`READ2 fs fd1 is s1 fd2 cis fcs`,`nv`,`d`]>>
    simp[Abbr`X`]>>
    xsimpl>>
    metis_tac[])>>
  xlet_autop>>
  `NUM 1 (Litv (IntLit 1))` by simp[NUM_def,INT_def]>>
  xlet_autop>>
  rename1`ARRAY_OF vcclause_TYPE fmlv2 _`>>
  xlet_autop>>
  `NUM 0 (Litv (IntLit 0))` by simp[NUM_def,INT_def]>>
  xlet`POSTv carrv.
    ARRAY_OF vcclause_TYPE fmlv2 (build_cfml_list 1 fml (LENGTH fml + 1)) *
    ARRAY_OF NUM carrv (REPLICATE (nv + 1) 0) *
    READ2 fs fd1 is s1 fd2 cis fcs`
  >- (
    xapp_spec (Q.ISPEC`NUM` ARRAY_OF_alloc_spec)>>
    qexistsl_tac [
      `ARRAY_OF vcclause_TYPE fmlv2 (build_cfml_list 1 fml (LENGTH fml + 1)) *
      READ2 fs fd1 is s1 fd2 cis fcs`,`0`,`nv + 1`]>>
    simp[]>>
    xsimpl)>>
  xlet`POSTve
    (λv. SEP_EXISTS s j s2.
      ARRAY_OF vcclause_TYPE fmlv2 (build_cfml_list 1 fml (LENGTH fml + 1)) *
      ARRAY_OF NUM carrv (REPLICATE (nv + 1) 0) *
      READ2 fs fd1 is s2 fd2 cis fcs *
      &(DDNNF_PARSING_PLACE_TYPE (At s j) v ∧ j ≤ strlen s))
    (λe. SEP_EXISTS s1' cs1'. READ2 fs fd1 is s1' fd2 cis cs1' *
      &Fail_exn e)`
  >- (
    simp[READ2_fst]>>
    xpull>>
    xapp>>
    qexistsl_tac [
      `ARRAY_OF vcclause_TYPE fmlv2 (build_cfml_list 1 fml (LENGTH fml + 1)) *
      ARRAY_OF NUM carrv (REPLICATE (nv + 1) 0) *
      HELD fs k fd2 cis fcs`,`s1`,`forwardFD fs fd2 k`,`fd1`]>>
    conj_tac
    >- metis_tac[]>>
    xsimpl>>
    conj_tac
    >- (
      qx_genl_tac [`v`,`s`,`j`,`s2`]>>
      strip_tac>>
      qexistsl_tac [`s`,`j`,`s2`,`k`]>>
      simp[]>>
      xsimpl)>>
    qx_genl_tac [`e`,`s2`]>>
    strip_tac>>
    qexistsl_tac [`s2`,`fcs`,`k`]>>
    xsimpl)
  >- xsimpl>>
  xlet`POSTve
    (λv. SEP_EXISTS nxt cs2.
      ARRAY_OF vcclause_TYPE fmlv2 (build_cfml_list 1 fml (LENGTH fml + 1)) *
      ARRAY_OF NUM carrv (REPLICATE (nv + 1) 0) *
      READ2 fs fd1 is s2 fd2 cis cs2 *
      &(DDNNF_PARSING_RDNEXT_TYPE nxt v ∧ rd_at nv fcs [] nxt cs2))
    (λe. SEP_EXISTS s1' cs1'. READ2 fs fd1 is s1' fd2 cis cs1' *
      &Fail_exn e)`
  >- (
    simp[READ2_snd]>>
    xpull>>
    xapp>>
    qexistsl_tac [
      `ARRAY_OF vcclause_TYPE fmlv2 (build_cfml_list 1 fml (LENGTH fml + 1)) *
      ARRAY_OF NUM carrv (REPLICATE (nv + 1) 0) *
      HELD fs k fd1 is s2`,`nv`,`forwardFD fs fd1 k`,`fd2`,`fcs`]>>
    simp[]>>
    xsimpl>>
    conj_tac
    >- (
      qx_genl_tac [`rv`,`nxt`,`cs2`]>>
      strip_tac>>
      qexistsl_tac [`nxt`,`cs2`,`k`]>>
      simp[]>>
      xsimpl)>>
    qx_genl_tac [`e`,`cs2`]>>
    strip_tac>>
    qexistsl_tac [`s2`,`cs2`,`k`]>>
    xsimpl)
  >- xsimpl>>
  `store_ok (file_missing nv X fcs fml)
    (build_cfml_list 1 fml (LENGTH fml + 1)) (REPLICATE (nv + 1) 0) 1` by (
    irule store_ok_formula>>
    simp[])>>
  drule held_start>>
  strip_tac>>
  qpat_x_assum`DDNNF_PARSING_PLACE_TYPE _ _`
    (strip_assume_tac o SRULE [DDNNF_PARSING_PLACE_TYPE_def])>>
  xmatch>>
  rpt xlet_autop>>
  xapp>>
  simp[]>>
  conj_tac
  >- metis_tac[]>>
  conj_tac
  >- metis_tac[]>>
  conj_tac
  >- metis_tac[]>>
  qexistsl_tac [`And [] [] []`,`Or []`,`[]`,`nxt`]>>
  simp[DDNNF_NODE_TYPE_def,LIST_TYPE_def]
QED
