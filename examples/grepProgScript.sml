(*
  grep example: search for file lines matching a regular expression.
*)
Theory grepProg
Libs
  preamble basis
Ancestors
  charset regexp regexp_parser regexp_compiler mlvector
  cfApp basis_ffi

val _ = temp_delsimps ["NORMEQ_CONV"]

val _ = translation_extends"basisProg";

fun def_of_const tm = let
  val res = dest_thy_const tm handle HOL_ERR _ =>
              failwith ("Unable to translate: " ^ term_to_string tm)
  val name = (#Name res)
  fun def_from_thy thy name =
    DB.fetch thy (name ^ "_def") handle HOL_ERR _ =>
    DB.fetch thy (name ^ "_DEF") handle HOL_ERR _ =>
    DB.fetch thy (name ^ "_thm") handle HOL_ERR _ =>
    DB.fetch thy name
  val def = def_from_thy (#Thy res) name handle HOL_ERR _ =>
            failwith ("Unable to find definition of " ^ name)
  in def end

val _ = find_def_for_const := def_of_const;

(* TODO: translate balanced_map module separately? *)
val _ = ml_translatorLib.pick_name :=
  let val default = !ml_translatorLib.pick_name in
    fn c =>
    if same_const c ``balanced_map$member`` then "balanced_map_member" else
    if same_const c ``balanced_map$empty`` then "balanced_map_empty" else
      default c
  end

val spec64 = INST_TYPE[alpha|->``:64``]
val _ = cml_trans(word_bit_test |> spec64);

val _ = cml_trans (charsetTheory.charset_full_def |> CONV_RULE (RHS_CONV EVAL));
val _ = cml_auto_trans charset_mem_def;

val _ = register_type``:regexp``;

(* check regexp is known to be an EqualityType *)
val EqualityType_regexp = EqualityType_rule [] ``:regexp``;

(* The following is a translation of balanced_map. The translation of
   balanced_map from basis cannot be used here beause the basis only
   exposes the mlmapTheory functions which provide a neater -- but
   different -- interface. The duplication doesn't matter due to
   source_dce removing all the unused functions during compilation. *)

val _ = cml_trans balanced_mapTheory.size_def;
val _ = cml_trans balanced_mapTheory.singleton_def;
val _ = cml_trans balanced_mapTheory.ratio_def;
val _ = cml_trans balanced_mapTheory.delta_def;
val _ = cml_trans balanced_mapTheory.balanceL_def;
val _ = cml_trans balanced_mapTheory.balanceR_def;

val _ = cml_trans_pre "deletefindmax_pre" balanced_mapTheory.deleteFindMax_def;

val deleteFindmax_pre_thm = Q.prove (
  `!m. m ≠ Tip ⇒ deletefindmax_pre m`,
  ho_match_mp_tac balanced_mapTheory.deleteFindMax_ind >>
  ONCE_REWRITE_TAC [theorem "deletefindmax_pre_def"] >>
  rw [] >>
  ONCE_REWRITE_TAC [theorem "deletefindmax_pre_def"] >>
  rw [] >>
  metis_tac []) |> update_precondition;

val _ = cml_trans_pre "deletefindmin_pre" balanced_mapTheory.deleteFindMin_def;

val deleteFindmin_pre_thm = Q.prove (
  `!m. m ≠ Tip ⇒ deletefindmin_pre m`,
  ho_match_mp_tac balanced_mapTheory.deleteFindMin_ind >>
  ONCE_REWRITE_TAC [theorem "deletefindmin_pre_def"] >>
  rw [] >>
  ONCE_REWRITE_TAC [theorem "deletefindmin_pre_def"] >>
  rw [] >>
  metis_tac []) |> update_precondition;

val _ = cml_trans_pre "glue_pre" balanced_mapTheory.glue_def;

val glue_pre_thm = Q.prove (
  `!m n. glue_pre m n`,
  rw [fetch "-" "glue_pre_def"] >>
  metis_tac [deleteFindmin_pre_thm, deleteFindmax_pre_thm,
    balanced_mapTheory.balanced_map_distinct])
  |> update_precondition;

val _ = cml_trans balanced_mapTheory.trim_help_greater_def;
val _ = cml_trans balanced_mapTheory.trim_help_lesser_def;
val _ = cml_trans balanced_mapTheory.trim_help_middle_def;
val _ = cml_trans balanced_mapTheory.trim_def;
val _ = cml_trans balanced_mapTheory.insertMin_def;
val _ = cml_trans balanced_mapTheory.insertMax_def;
val _ = cml_trans balanced_mapTheory.bin_def;
val _ = cml_trans balanced_mapTheory.link_def;
val _ = cml_trans balanced_mapTheory.filterLt_help_def;
val _ = cml_trans balanced_mapTheory.filterLt_def;
val _ = cml_trans balanced_mapTheory.filterGt_help_def;
val _ = cml_trans balanced_mapTheory.filterGt_def;
val _ = cml_trans balanced_mapTheory.insertR_def;
val _ = cml_trans balanced_mapTheory.hedgeUnion_def;
val _ = cml_trans balanced_mapTheory.splitLookup_def;
val _ = cml_trans balanced_mapTheory.submap'_def;

val _ = cml_trans balanced_mapTheory.null_def;
val _ = cml_trans balanced_mapTheory.lookup_def;
val _ = cml_trans balanced_mapTheory.member_def;
val _ = cml_trans balanced_mapTheory.empty_def;
val _ = cml_trans balanced_mapTheory.insert_def;
val _ = cml_trans balanced_mapTheory.delete_def;
val _ = cml_trans balanced_mapTheory.union_def;
val _ = cml_trans balanced_mapTheory.foldrWithKey_def;
val _ = cml_trans balanced_mapTheory.toAscList_def;
val _ = cml_trans balanced_mapTheory.compare_def;
val _ = cml_auto_trans balanced_mapTheory.map_def;
val _ = cml_trans balanced_mapTheory.isSubmapOfBy_def;
val _ = cml_trans balanced_mapTheory.isSubmapOf_def;
val _ = cml_trans balanced_mapTheory.fromList_def;

(* -- end of translation of balanced_map -- *)

val r = cml_auto_trans regexp_compareW_def;

val _ = add_preferred_thy "-";
Theorem mergesortN_ind =
  mergesortTheory.mergesortN_ind |> REWRITE_RULE[GSYM mllistTheory.drop_def]
val r = cml_auto_trans_pre "mergesortn_pre"
          (mergesortTheory.mergesortN_def
           |> REWRITE_RULE[GSYM mllistTheory.drop_def,GSYM mllistTheory.take_def]);

Theorem mergesortn_pre[local]:
  ∀x y z.
  mergesortn_pre x y z
Proof
  completeInduct_on`y`>>
  rw[Once (fetch "-" "mergesortn_pre_def")]>>
  simp[arithmeticTheory.DIV2_def]
  >- (
    first_x_assum match_mp_tac>>
    simp[]>>
    match_mp_tac dividesTheory.DIV_POS>>
    simp[])
  >>
    match_mp_tac DIV_LESS_EQ>>
    simp[]
QED
val _ = mergesortn_pre |> update_precondition;

val _ = use_mem_intro := true;
val r = cml_auto_trans build_or_def;
val _ = use_mem_intro := false;

val r = cml_auto_trans normalize_def;

val r = cml_trans mem_regexp_def;
val r = cml_trans_pre "exec_dfa_pre" exec_dfa_def;

val r = cml_auto_trans_pre "brz_pre" Brz_def;

(* Version of compile_regexp that avoids dom_Brz and Brzozo.
   The latter functions are probably untranslatable. *)

Definition compile_regexp_with_limit_def:
  compile_regexp_with_limit r =
      let r' = normalize r in
      case Brz balanced_map$empty
               (balanced_map$singleton r' ())
               (1n, balanced_map$singleton r' 0n, []) MAXNUM_32 of
          NONE => NONE
        | SOME(states,last_state,state_numbering,table) =>
      (let delta_vecs = table_to_vectors table in
      let accepts_vec = accepts_to_vector (get_accepts state_numbering) last_state
      in
         SOME(state_numbering,
          delta_vecs,
          accepts_vec))
End

Theorem Brz_sound_wrt_Brzozo:
   Brz seen worklist acc d = SOME result ==> Brzozo seen worklist acc = result
Proof
  rpt strip_tac
  >> `IS_SOME (Brz seen worklist acc d)`
       by rw[optionTheory.IS_SOME_DEF]
  >> `IS_SOME (Brz seen worklist acc (rdepth seen worklist acc))`
       by (rw[optionTheory.IS_SOME_DEF] >> metis_tac [rdepth_thm])
  >> `Brz seen worklist acc d = Brz seen worklist acc (rdepth seen worklist acc)`
       by metis_tac [Brz_determ]
  >> fs[Brzozo_def]
QED

Theorem Brz_sound_wrt_Brzozowski:
   Brz seen worklist acc d = SOME result ==> Brzozowski seen worklist acc = result
Proof
  rpt strip_tac
  >> `IS_SOME (Brz seen worklist acc d)`
       by rw[optionTheory.IS_SOME_DEF]
  >> rw[Brzozowski_def,dom_Brz_def]
  >> metis_tac[Brz_sound_wrt_Brzozo]
QED

Theorem compile_regexp_with_limit_sound:
   compile_regexp_with_limit r = SOME result ==> compile_regexp r = result
Proof
  fs[compile_regexp_with_limit_def,compile_regexp_def]
  >> every_case_tac
  >> IMP_RES_TAC Brz_sound_wrt_Brzozowski
  >> rw[pairTheory.ELIM_UNCURRY]
QED

val r = cml_auto_trans_pre "compile_regexp_with_limit_pre" compile_regexp_with_limit_def;

Definition regexp_matcher_with_limit_def:
  regexp_matcher_with_limit r s =
    case compile_regexp_with_limit r of
           NONE => NONE
         | SOME (state_numbering,deltaL,accepts) =>
   (let start_state = THE (balanced_map$lookup regexp_compare
                               (normalize r) state_numbering) in
    let acceptsV = fromList accepts in
    let deltaV = fromList (MAP fromList deltaL)
    in
      SOME(exec_dfa acceptsV deltaV start_state s))
End

Theorem regexp_matcher_with_limit_sound:
   regexp_matcher_with_limit r s = SOME result ==> regexp_matcher r s = result
Proof
  fs[regexp_matcher_with_limit_def,regexp_matcher_def]
  >> every_case_tac
  >> IMP_RES_TAC compile_regexp_with_limit_sound
  >> rw[pairTheory.ELIM_UNCURRY]
QED

val r = cml_auto_trans_pre "regexp_matcher_with_limit_pre" regexp_matcher_with_limit_def;

Theorem mem_tolist[local]:
  MEM (toList l) (MAP toList ll) = MEM l ll
Proof
  Induct_on `ll` >> fs[]
QED

Theorem EL_map_toList[local]:
  !n. n < LENGTH l ==> EL n' (EL n (MAP toList l)) = sub (EL n l) n'
Proof
  Induct_on `l`
  >> fs[]
  >> rpt strip_tac
  >> Cases_on `n`
  >> fs[mlvectorTheory.EL_toList]
QED

Theorem length_tolist_cancel[local]:
  !n. n < LENGTH l ==> LENGTH (EL n (MAP mlvector$toList l)) = length (EL n l)
Proof
  Induct_on `l`
  >> fs[]
  >> rpt strip_tac
  >> Cases_on `n`
  >> fs[mlvectorTheory.length_toList]
QED

Theorem exec_dfa_pre_imp[local]:
  !finals table n s.
   good_vec (MAP toList (toList table)) (toList finals)
    /\ EVERY (λc. MEM (ORD c) ALPHABET) (EXPLODE s)
    /\ n < length finals
   ==> exec_dfa_pre finals table n s
Proof
  Induct_on `s`
  >- fs[fetch "-" "exec_dfa_pre_def"]
  >> PURE_ONCE_REWRITE_TAC [fetch "-" "exec_dfa_pre_def"]
  >> fs[good_vec_def,mlvectorTheory.length_toList]
  >> rpt GEN_TAC
  >> Induct_on `table`
   >> rpt strip_tac
   >> fs[sub_def,length_def,mlvectorTheory.toList_thm]
   >> `MEM (toList (EL n l)) (MAP toList l)`
        by fs[EL_MEM,mem_tolist,mlvectorTheory.toList_thm]
   >- metis_tac[mlvectorTheory.length_toList]
   >> first_x_assum(MATCH_MP_TAC o Q.SPECL [`finals`,`Vector l`, `x1`])
    >> rpt strip_tac
    >> fs[mlvectorTheory.toList_thm, length_def, mem_tolist]
    >- metis_tac[]
    >> first_x_assum(ASSUME_TAC o Q.SPECL [`toList (EL n l)`,`ORD h`])
    >> first_x_assum(MATCH_MP_TAC o Q.SPECL [`n`,`ORD h`,`x1`])
    >> rfs[mlvectorTheory.length_toList,mem_tolist,EL_map_toList,length_tolist_cancel]
QED

Theorem compile_regexp_with_limit_dom_brz[local]:
  !r result.
    compile_regexp_with_limit r = SOME result
    ==> dom_Brz empty (singleton (normalize r) ())
                (1,singleton (normalize r) 0, [])
Proof
  rw[compile_regexp_with_limit_def, dom_Brz_def, MAXNUM_32_def]
  >> every_case_tac
  >> metis_tac [IS_SOME_EXISTS]
QED

Theorem compile_regexp_with_limit_lookup[local]:
  !r state_numbering delta accepts.
   compile_regexp_with_limit r = SOME(state_numbering,delta,accepts)
   ==> IS_SOME(lookup regexp_compare (normalize r) state_numbering)
Proof
  rpt strip_tac
  >> `normalize r ∈ fdom regexp_compare state_numbering`
       by(metis_tac[compile_regexp_with_limit_dom_brz,
                    compile_regexp_good_vec,
                    compile_regexp_with_limit_sound])
  >> fs[regexp_mapTheory.fdom_def]
QED

Theorem tolist_fromlist_map_cancel:
   MAP mlvector$toList (MAP fromList ll) = ll
Proof
  Induct_on `ll` >> fs[]
QED


val compile_regexp_with_limit_pre_def =
    fetch"-" "compile_regexp_with_limit_pre_def"

Theorem lem[local]:
  !bst. balanced_map$null bst <=> (bst = Tip)
Proof
  Cases >> rw[balanced_mapTheory.null_def]
QED

val brz_pre_def =
  fetch "-" "brz_pre_def"
    |> simp_rule [deleteFindmin_pre_thm,lem]

Theorem brz_pre_thm[local]:
  !a b c d. brz_pre a b c d
Proof
  Induct_on `d` >> rw[Once brz_pre_def]
QED

val regexp_matcher_with_limit_pre_def = Q.prove
(`!r s. regexp_matcher_with_limit_pre r s ⇔ T`,
  rw[fetch "-" "regexp_matcher_with_limit_pre_def"]
  >> rpt strip_tac
  >- simp[compile_regexp_with_limit_pre_def, brz_pre_thm]
  >- (match_mp_tac exec_dfa_pre_imp
      >> rpt strip_tac
      >- (rw[tolist_fromlist_map_cancel]
       >> metis_tac[compile_regexp_with_limit_dom_brz,
                    compile_regexp_good_vec,
                    compile_regexp_with_limit_sound])
      >- simp_tac list_ss [mem_alphabet_iff,ORD_BOUND,alphabet_size_def]
      >- (first_assum(ASSUME_TAC o MATCH_MP compile_regexp_with_limit_lookup)
          >> fs[IS_SOME_EXISTS,length_def,fromList_def]
          >> first_assum(fn thm =>
                         ASSUME_TAC(CONJ (MATCH_MP compile_regexp_with_limit_dom_brz thm)
                                         (MATCH_MP compile_regexp_with_limit_sound thm)))
          >> first_assum (ASSUME_TAC o MATCH_MP compile_regexp_good_vec)
          >> fs[good_vec_def] >> metis_tac []))
  >- metis_tac [compile_regexp_with_limit_lookup]) |> update_precondition;


(* -- *)

(* TODO: translate PEG machinery as separate module?
         n.b. INTRO_FLOOKUP is copied from parserProgScript.sml
*)

Theorem locnle:
  locnle x y =
    case (x,y) of
    | (UNKNOWNpt,_) => T
    | (_,EOFpt) => T
    | (POSN x1 x2,POSN y1 y2) => ((x1 < y1) ∨ (x1 = y1) ∧ (x2 ≤ y2))
    | _ => F
Proof
  Cases_on ‘x’ \\ Cases_on ‘y’ \\ fs []
  \\ fs [locationTheory.locnle_def] \\ EVAL_TAC \\ fs []
QED

val _ = cml_trans locnle;

Theorem INTRO_FLOOKUP:
   (if n ∈ FDOM G.rules then
      pegexec$EV (G.rules ' n) i r eo errs (appf1 tf3 k) fk
    else Looped) =
   (case FLOOKUP G.rules n of
      NONE => Looped
    | SOME x => pegexec$EV x i r eo errs (appf1 tf3 k) fk)
Proof
  SRW_TAC [] [finite_mapTheory.FLOOKUP_DEF]
QED

val coreloop_def' =
  pegexecTheory.coreloop_def
    |> REWRITE_RULE [INTRO_FLOOKUP]
    |> SPEC_ALL |> ONCE_REWRITE_RULE [FUN_EQ_THM]
    |> INST_TYPE [beta |-> “:reNT”];

(* -- *)

Definition all_charsets_def:
  all_charsets = Vector (GENLIST (\n. charset_sing (CHR n)) 256)
End

val all_charsets_eq = EVAL ``all_charsets``;

Theorem charset_sing_eq[local]:
    !c. charset_sing c = sub all_charsets (ORD c)
Proof
  Cases
  \\ `ORD (CHR n) = n` by fs [ORD_CHR]
  \\ asm_rewrite_tac [sub_def,all_charsets_def]
  \\ fs [EL_GENLIST]
QED

val r = cml_trans all_charsets_eq;
val r = cml_trans_pre "charset_sing_pre" charset_sing_eq;

val charset_sing_pre = prove(
  ``!c. charset_sing_pre c = T``,
  fs [fetch "-" "charset_sing_pre_def"] \\ rw []
  \\ match_mp_tac LESS_LESS_EQ_TRANS
  \\ qexists_tac `256` \\ fs [ORD_BOUND] \\ EVAL_TAC)
  |> update_precondition

val _ = use_mem_intro := true;
val r = cml_trans EscapableChar_def;
val _ = use_mem_intro := false;

val r = cml_trans_pre "uncharset_char_pre" uncharset_char_def
val uncharset_char_pre = Q.prove(
  `!x. uncharset_char_pre x = T`,
    rw[definition"uncharset_char_pre_def"]
    \\ once_rewrite_tac[WORD_AND_COMM]
    \\ `255n = 2 ** 8 - 1` by simp[] \\ pop_assum SUBST1_TAC
    \\ rename1`w  && _` \\ Cases_on`w`
    \\ simp[WORD_AND_EXP_SUB1]
    \\ `n MOD 256 < 256` by simp[]
    \\ simp[]) |> update_precondition;

Theorem option_CASE_FLOOKUP_SIMP:
  option_CASE (FLOOKUP FEMPTY n) f h = f ∧
  option_CASE (FLOOKUP (m |+ (a,b)) n) f h =
  if n = a then h b else option_CASE (FLOOKUP m n) f h
Proof
  rw [] \\ gvs [FLOOKUP_SIMP]
QED

val termination_lemma =
  MATCH_MP pegexecTheory.coreloop_total wfG_rePEG
  |> SIMP_RULE(srw_ss())[coreloop_def', rePEG_def,
       FUPDATE_LIST, option_CASE_FLOOKUP_SIMP]
  |> GEN_ALL;

(* top-level vals must not call functions (no_ptr_eq), so DigitSet is
   evaluated to a charset literal *)
val _ = cml_trans (DigitSet_def |> CONV_RULE (RHS_CONV EVAL));

val _ = cml_auto_trans_pre "parse_regexp_pre"
  (parse_regexp_def |> SRULE [pegexecTheory.peg_exec_def,coreloop_def', rePEG_def,
       FUPDATE_LIST, option_CASE_FLOOKUP_SIMP]);

val parse_regexp_pre = Q.prove(
  `∀x. parse_regexp_pre x = T`,
  rw[definition"parse_regexp_pre_def"] \\
  qspec_then`MAP add_loc x`strip_assume_tac (GEN_ALL termination_lemma) \\
  qmatch_abbrev_tac`IS_SOME (OWHILE f g h)` \\
  qmatch_assum_abbrev_tac`OWHILE f g' h = SOME _` \\
  qsuff_tac `g' = g` THEN1 (rw [] \\ fs [])
  \\ unabbrev_all_tac
  \\ simp[FUN_EQ_THM]
  \\ Cases \\ simp[]
  \\ TOP_CASE_TAC \\ simp[]
  \\ TOP_CASE_TAC \\ simp[]
  \\ TOP_CASE_TAC \\ simp[]) |> update_precondition;

(* -- *)

Quote add_cakeml:
  fun print_matching_lines match prefix fd =
    case TextIO.inputLineWith #"\n" fd of None => ()
    | Some ln => (if match ln then (TextIO.print prefix; TextIO.print ln) else ();
                  print_matching_lines match prefix fd)
End

Theorem print_matching_lines_spec:
  ∀fs.
  (STRING_TYPE --> BOOL) m mv ∧ STRING_TYPE pfx pfxv
  ⇒
  app (p:'ffi ffi_proj)
    print_matching_lines_v [mv; pfxv; fdv]
      (STDIO fs * INSTREAM_LINES #"\n" fd fdv lines fs)
      (POSTv uv.
         &UNIT_TYPE () uv *
         STDIO (add_stdout (fastForwardFD fs fd)
                  (concat (MAP (strcat pfx) (FILTER m lines)))) *
         INSTREAM_LINES #"\n" fd fdv [] (fastForwardFD fs fd))
Proof
  Induct_on ‘lines’
  \\ rpt strip_tac
  \\ simp [Once STDIO_STD_streams] \\ xpull
  \\ simp [Once INSTREAM_LINES_fd_neq] \\ xpull
  \\ ‘CHAR #"\n" (Litv (Char #"\n"))’ by simp [CHAR_def]
  >-
   (xcf_with_def $ definition "print_matching_lines_v_def"
    \\ xlet ‘POSTv v. SEP_EXISTS k.
         STDIO (forwardFD fs fd k) *
         INSTREAM_LINES #"\n" fd fdv [] (forwardFD fs fd k) *
         &OPTION_TYPE STRING_TYPE NONE v’
    >- (xapp \\ qexistsl [‘emp’, ‘[]’, ‘fs’, ‘fd’, ‘#"\n"’] \\ xsimpl)
    \\ gvs [OPTION_TYPE_def] \\ xmatch \\ xcon
    \\ DEP_REWRITE_TAC [add_stdout_nil, STD_streams_fastForwardFD]
    \\ simp [] \\ xsimpl
    \\ rewrite_tac [Once STDIO_STD_streams] \\ xpull
    \\ simp [Req0 add_stdout_nil]
    \\ xsimpl
    \\ simp [INSTREAM_LINES_fastForwardFD])
  \\ xcf_with_def $ definition "print_matching_lines_v_def"
  \\ rename [‘INSTREAM_LINES _ _ _ (line::lines) _’]
  \\ xlet ‘(POSTv v. SEP_EXISTS k.
         STDIO (forwardFD fs fd k) *
         INSTREAM_LINES #"\n" fd fdv lines (forwardFD fs fd k) *
         & (OPTION_TYPE STRING_TYPE (SOME line) v))’
  >- (xapp \\ qexistsl [‘emp’, ‘line::lines’, ‘fs’, ‘fd’, ‘#"\n"’] \\ xsimpl)
  \\ simp [Once INSTREAM_LINES_get_fd_content] \\ xpull
  \\ gvs [OPTION_TYPE_def] \\ xmatch
  \\ xlet_auto >- xsimpl
  \\ qmatch_goalsub_abbrev_tac ‘STDIO (forwardFD _ _ _) * INSTREAM_LINES₁’
  \\ reverse $ Cases_on ‘m line’ \\ simp []
  >-
   (xlet ‘POSTv uv.
             &UNIT_TYPE () uv *
             STDIO (forwardFD fs fd k) *
             INSTREAM_LINES₁’
    >- (xif \\ instantiate \\ xcon \\ xsimpl)
    \\ xapp \\ qexistsl [‘emp’, ‘forwardFD fs fd k’] \\ xsimpl
    \\ DEP_REWRITE_TAC [fastForwardFD_forwardFD] \\ xsimpl)
  \\ ‘STD_streams (forwardFD fs fd k)’ by (simp [STD_streams_forwardFD])
  \\ xlet ‘POSTv uv.
             &UNIT_TYPE () uv *
             STDIO (add_stdout (forwardFD fs fd k) (pfx ^ line)) *
             INSTREAM_LINES₁’
  >-
   (xif \\ instantiate
    \\ xlet_auto >- xsimpl
    \\ xapp
    \\ instantiate \\ xsimpl
    \\ qexistsl [‘INSTREAM_LINES₁’, ‘add_stdout (forwardFD fs fd k) pfx’]
    \\ xsimpl
    \\ drule STD_streams_stdout \\ strip_tac
    \\ drule add_stdo_o \\ simp [] \\ xsimpl)
  \\ xapp
  \\ qexistsl [‘emp’, ‘add_stdout (forwardFD fs fd k) (pfx ^ line)’]
  \\ xsimpl
  \\ conj_tac
  >-
   (unabbrev_all_tac
    \\ DEP_REWRITE_TAC [INSTREAM_LINES_add_stdout]
    \\ simp [] \\ xsimpl)
  \\ DEP_REWRITE_TAC [GSYM add_stdout_fastForwardFD]
  \\ conj_tac >- simp []
  \\ DEP_REWRITE_TAC [INSTREAM_LINES_add_stdout]
  \\ conj_tac >- (DEP_REWRITE_TAC [STD_streams_fastForwardFD] \\ simp [])
  \\ DEP_REWRITE_TAC [fastForwardFD_forwardFD]
  \\ conj_tac >- simp []
  \\ ‘STD_streams (fastForwardFD fs fd)’ by (simp [STD_streams_fastForwardFD])
  \\ drule STD_streams_stdout \\ strip_tac
  \\ drule_then assume_tac add_stdo_o \\ simp [concat_cons]
  \\ xsimpl
QED

Definition notfound_string_def:
  notfound_string f = concat[«cake_grep: »;f;«: No such file or directory\n»]
End

val r = cml_trans notfound_string_def;

Quote add_cakeml:
  fun print_matching_lines_in_file m file =
    let val fd = TextIO.openIn file
    in (print_matching_lines m (String.concat[file,":"]) fd;
        TextIO.closeIn fd)
    end handle TextIO.BadFileName =>
        TextIO.output TextIO.stdErr (notfound_string file)
End

Theorem print_matching_lines_in_file_spec:
   FILENAME f fv ∧ hasFreeFD fs ∧
   (STRING_TYPE --> BOOL) m mv
   ⇒
   app (p:'ffi ffi_proj) print_matching_lines_in_file_v
     [mv; fv]
     (STDIO fs)
     (POSTv uv. &UNIT_TYPE () uv *
                STDIO (if inFS_fname fs f
                   then add_stdout fs
                      (concat
                          (MAP (strcat f o strcat «:»)
                            (FILTER m (all_lines_file fs f))))
                   else add_stderr fs (notfound_string f)))
Proof
  rpt strip_tac
  \\ xcf_with_def $ definition "print_matching_lines_in_file_v_def"
  \\ rewrite_tac [Once STDIO_STD_streams] \\ xpull
  \\ drule_then assume_tac STD_streams_nextFD
  \\ rewrite_tac [Once STDIO_consistentFS] \\ xpull
  \\ reverse $ Cases_on ‘inFS_fname fs f’ \\ simp []
  >-
   (reverse $
      xhandle ‘POSTe e. &(BadFileName_exn e ∧ ¬inFS_fname fs f) * STDIO fs’
    >-
     (fs [BadFileName_exn_def]
      \\ xcases
      \\ xlet_auto >- xsimpl
      \\ xapp_spec output_stderr_spec \\ simp [])
    \\ xlet_auto_spec (SOME openIn_STDIO_spec) >- xsimpl
    \\ xsimpl)
  \\ qmatch_goalsub_abbrev_tac ‘_ * STDIO fs'’
  \\ reverse $ xhandle ‘POSTv v. &UNIT_TYPE () v * STDIO fs'’ >- xsimpl
  \\ xlet ‘POSTv is.
             STDIO (openFileFS f fs ReadMode 0) *
             INSTREAM_LINES #"\n" (nextFD fs) is (all_lines_file fs f)
               (openFileFS f fs ReadMode 0)’
  >-
   (xapp_spec openIn_spec_lines
    \\ instantiate \\ qexistsl [‘emp’, ‘#"\n"’] \\ xsimpl)
  \\ ntac 3 $ (xlet_auto >- (xcon \\ xsimpl))
  \\ qmatch_assum_rename_tac`lv = Conv _ [fv;_]`
  \\ `LIST_TYPE STRING_TYPE [f;«:»] lv` by ( fs[LIST_TYPE_def,FILENAME_def] )
  \\ rveq
  \\ xlet_auto >- xsimpl
  \\ qmatch_goalsub_abbrev_tac ‘STDIO fs₁ * _’
  \\ xlet ‘POSTv uv.
         &UNIT_TYPE () uv *
         STDIO (add_stdout (fastForwardFD fs₁ (nextFD fs))
                  (concat (MAP (strcat (f ^ «:»)) (FILTER m (all_lines_file fs f))))) *
         INSTREAM_LINES #"\n" (nextFD fs) is [] (fastForwardFD fs₁ (nextFD fs))’
  >- (xapp \\ simp [strcat_def])
  \\ qmatch_goalsub_abbrev_tac ‘STDIO fs₂ * _’
  \\ xapp_spec closeIn_spec_lines
  \\ qexistsl [‘emp’, ‘[]’, ‘fs₂’, ‘nextFD fs’, ‘#"\n"’]
  \\ xsimpl
  \\ drule_then assume_tac nextFD_maxFD
  \\ conj_tac
  >-
   (drule_then assume_tac STD_streams_nextFD \\ simp []
    \\ unabbrev_all_tac \\ simp [])
  \\ simp [Abbr ‘fs₂’, Abbr ‘fs₁’]
  \\ DEP_REWRITE_TAC [INSTREAM_LINES_add_stdout]
  \\ conj_tac
  >- (DEP_REWRITE_TAC [STD_streams_fastForwardFD, STD_streams_openFileFS] \\ simp [])
  \\ conj_tac >- xsimpl
  \\ conj_tac
  >-
   (rpt strip_tac
    \\ simp [Abbr ‘fs'’]
    \\ simp[GSYM add_stdo_ADELKEY, openFileFS_ADELKEY_nextFD, strcat_o]
    \\ xsimpl)
  \\ drule_all validFileFD_nextFD \\ simp []
QED

Definition usage_string_def:
  usage_string = «Usage: grep <regex> <file> <file>...\n»
End

val r = cml_trans usage_string_def;

val usage_string_v_thm = theorem"usage_string_v_thm";

Definition parse_failure_string_def:
  parse_failure_string r = concat[«Could not parse regexp: »;r;«\n»]
End

val r = cml_trans parse_failure_string_def;

(* TODO: This approach (with matcher argument as a function) does not play nicely with CF
Definition match_line_def:
  match_line matcher (line:string) =
  case matcher line of | SOME T => T | _ => F
End

val r = cml_trans match_line_def;
*)
Definition match_line_def:
  match_line r s =
    case regexp_matcher_with_limit r s of | SOME T => T | _ => F
End

val r = cml_trans match_line_def;

Definition build_matcher_def:
  build_matcher r s =
    if strlen s = 0 then
      match_line r []
    else
      match_line r (FRONT (explode s))
End

val r = cml_trans build_matcher_def;

val build_matcher_v_thm = theorem"build_matcher_v_thm";

Theorem build_matcher_partial_spec:
   REGEXP_REGEXP_TYPE r rv ⇒
   app (p:'ffi ffi_proj) ^(fetch_v"build_matcher"(get_ml_prog_state())) [rv] emp
    (POSTv v. &(STRING_TYPE --> BOOL) (build_matcher r) v)
Proof
  strip_tac
  \\ rw[app_def]
  \\ irule Arrow_IMP_app_basic
  \\ instantiate
  \\ simp[build_matcher_v_thm]
QED

Quote add_cakeml:
  fun grep u =
    case CommandLine.arguments ()
    of [] => TextIO.output TextIO.stdErr usage_string
     | [_] => TextIO.output TextIO.stdErr usage_string
     | (regexp::files) =>
       case parse_regexp (String.explode regexp) of
         None => TextIO.output TextIO.stdErr (parse_failure_string regexp)
       | Some r =>
           (* abandoning this approach for now ...
         let
           (* TODO: this would be nicer as:
           val raw_match = match_line (regexp_matcher_with_limit r)
             but how does partial application work in CF? *)
           val raw_match = (fn s => match_line (fn s => regexp_matcher_with_limit r s) s)
         in
           *)
           (* TODO: similar issue with higher-order function, CF seems to need this eta  *)
           List.app (fn file => print_matching_lines_in_file (build_matcher r) file) files
         (* end *)
End

(* TODO: maybe these would be better with the arguments flipped? *)
Overload addout = ``combin$C add_stdout``
Overload adderr = ``combin$C add_stderr``

Definition grep_sem_file_def:
  grep_sem_file L filename fs =
    case ALOOKUP fs.files filename of
    | NONE => adderr (notfound_string filename) fs
    | SOME ino =>
        case ALOOKUP fs.inode_tbl (File ino) of
        | SOME contents =>
        addout
          (concat
            (MAP (λmatching_line. concat [filename;«:»;implode matching_line;«\n»])
               (FILTER (λline. line ∈ L) (splitlines contents)))) fs
End

Definition grep_sem_def:
  (grep_sem (_::regexp::filenames) (fs : fsFFI$IO_fs) =
   if NULL filenames then adderr usage_string fs else
   case parse_regexp (explode regexp) of
   | NONE => adderr (parse_failure_string regexp) fs
   | SOME r =>
       FOLDL
         (λaction filename.
           grep_sem_file (regexp_lang r) filename
             o action)
         I filenames fs) ∧
  (grep_sem _ fs = adderr usage_string fs)
End

val grep_sem_ind = theorem"grep_sem_ind";

(*
  grep_sem_def
  |> CONV_RULE(RESORT_FORALL_CONV List.rev)
  |> Q.SPEC`[f1;f2;f3]`
  |> SIMP_RULE(srw_ss())[]
*)

Theorem grep_sem_file_MAP_FST_infds[simp]:
   consistentFS fs ⇒ MAP FST (grep_sem_file L nm fs).infds = MAP FST fs.infds
Proof
  rw[grep_sem_file_def] \\ CASE_TAC \\ simp[] \\ CASE_TAC \\ simp[]
  \\ fs[consistentFS_def] \\ res_tac \\ fs[ALOOKUP_NONE]
QED

Theorem grep_sem_file_maxFD[simp]:
   consistentFS fs ⇒ (grep_sem_file L nm fs).maxFD = fs.maxFD
Proof
  rw[grep_sem_file_def,consistentFS_def] \\ CASE_TAC \\ simp[] \\ res_tac \\
  CASE_TAC \\ fs[ALOOKUP_NONE]
QED

Theorem STD_streams_grep_sem_file:
   consistentFS fs /\ STD_streams fs ⇒ STD_streams (grep_sem_file L fn fs)
Proof
  rw[grep_sem_file_def,consistentFS_def]
  \\ rpt CASE_TAC \\ simp[STD_streams_add_stderr,STD_streams_add_stdout]
  \\ res_tac >> fs[ALOOKUP_NONE]
QED

Theorem consistentFS_grep_sem_file[simp]:
   consistentFS fs ⇒
    consistentFS (grep_sem_file L fn fs)
Proof
 rw[grep_sem_file_def,consistentFS_def]
  \\ rpt CASE_TAC
  \\ fs[up_stdo_files,add_stdo_def] \\
  res_tac >> fs[ALOOKUP_NONE]
QED

Theorem grep_sem_file_lemma:
   consistentFS fs /\ STD_streams fs ⇒
   let fs' = FOLDL (λa f. grep_sem_file L f o a) I ls fs in
     STD_streams fs'∧ consistentFS fs' ∧ (hasFreeFD fs ⇒ hasFreeFD fs') ∧
     FILTER (isFile o FST) fs'.inode_tbl = FILTER (isFile o FST) fs.inode_tbl ∧
     fs'.files = fs.files
Proof
  simp[]
  \\ qid_spec_tac`fs`
  \\ qid_spec_tac`ls`
  \\ ho_match_mp_tac SNOC_INDUCT
  \\ rw[FOLDL_SNOC,STD_streams_grep_sem_file,consistentFS_grep_sem_file,FOLDL_APPEND]
  \\ rw[Once grep_sem_file_def]
  >-(NTAC 2 (CASE_TAC \\
       simp[FILTER_File_add_stderr,FILTER_File_add_stdout])
     \\ res_tac \\ fs[consistentFS_def] \\ res_tac \\ fs[ALOOKUP_NONE])
  >-(rpt (CASE_TAC \\
       simp[FILTER_File_add_stderr,FILTER_File_add_stdout,add_stdo_def,up_stdo_def,fsupdate_def])
     \\ res_tac \\ fs[consistentFS_def] \\ res_tac \\ fs[ALOOKUP_NONE])
QED

Theorem grep_sem_file_lemma':
   consistentFS fs ⇒
     consistentFS (FOLDL (λa f. grep_sem_file L f o a) I ls fs)
Proof
 simp[]
  \\ qid_spec_tac`fs`
  \\ qid_spec_tac`ls`
  \\ ho_match_mp_tac SNOC_INDUCT
  \\ rw[FOLDL_SNOC,consistentFS_grep_sem_file,FOLDL_APPEND]
QED

Theorem grep_sem_file_with_numchars:
   consistentFS fs ⇒
   grep_sem_file L filename (fs with numchars := ns) =
   grep_sem_file L filename fs with numchars := ns
Proof
  rw[grep_sem_file_def,consistentFS_def] \\ CASE_TAC \\ rw[add_stdo_with_numchars]
  \\ CASE_TAC \\ res_tac \\ fs[ALOOKUP_NONE]
QED

Theorem grep_sem_with_numchars:
   ∀cl fs. consistentFS fs ⇒
   grep_sem cl (fs with numchars := ns) =
   grep_sem cl fs with numchars := ns
Proof
  recInduct grep_sem_ind
  \\ rw[grep_sem_def,add_stdo_with_numchars]
  \\ CASE_TAC \\ rw[add_stdo_with_numchars]
  \\ pop_assum kall_tac
  \\ pop_assum mp_tac
  \\ pop_assum kall_tac
  \\ qid_spec_tac`fs`
  \\ qid_spec_tac`filenames`
  \\ ho_match_mp_tac SNOC_INDUCT
  \\ rw[FOLDL_SNOC,FOLDL_APPEND]
  \\ rw[grep_sem_file_with_numchars,grep_sem_file_lemma']
QED

Definition grep_termination_assum_def:
  (grep_termination_assum (_::regexp::filenames) ⇔
   if NULL filenames then T else
     case parse_regexp (explode regexp) of
     | NONE => T
     | SOME r => IS_SOME (Brz empty (singleton (normalize r) ())
                                    (1,singleton (normalize r) 0,[]) MAXNUM_32)) ∧
  (grep_termination_assum _ ⇔ T)
End

Theorem grep_spec:
   hasFreeFD fs ∧
   grep_termination_assum cl
   ⇒
   app (p:'ffi ffi_proj) ^(fetch_v"grep"(get_ml_prog_state()))
    [Conv NONE []]
    (STDIO fs * COMMANDLINE cl)
    (POSTv v. &UNIT_TYPE () v * STDIO (grep_sem cl fs) * COMMANDLINE cl)
Proof
  strip_tac
  \\ xcf"grep"(get_ml_prog_state())
  \\ xlet_auto >- (xcon \\ xsimpl)
  \\ reverse(Cases_on`wfcl cl`)>-(fs[COMMANDLINE_def] \\ xpull)
  \\ reverse(Cases_on`consistentFS fs`)
  >-(fs[STDIO_def,IOFS_def,wfFS_def,consistentFS_def] >> xpull >> res_tac)
  \\ xlet_auto >- xsimpl
  \\ Cases_on`cl` \\ fs[wfcl_def]
  \\ Cases_on`t` \\ fs[LIST_TYPE_def]
  >- (
    xmatch
    \\ xapp_spec output_stderr_spec
    \\ simp[grep_sem_def]
    \\ xsimpl
    \\ CONV_TAC SWAP_EXISTS_CONV
    \\ qexists_tac`usage_string`
    \\ simp[usage_string_v_thm]
    \\ CONV_TAC SWAP_EXISTS_CONV
    \\ qexists_tac`fs`
    \\ xsimpl
    )
  \\ rveq
  \\ rename1`EVERY validArg t`
  \\ Cases_on`t` \\ fs[LIST_TYPE_def]
  >- (
    xmatch
    \\ xapp_spec output_stderr_spec
    \\ simp[grep_sem_def]
    \\ xsimpl
    \\ CONV_TAC SWAP_EXISTS_CONV
    \\ qexists_tac`usage_string`
    \\ simp[usage_string_v_thm]
    \\ CONV_TAC SWAP_EXISTS_CONV
    \\ qexists_tac`fs`
    \\ xsimpl )
  \\ rveq
  \\ xmatch
  \\ rename1`grep_sem (grep::regexp::file1::files)`
  \\ simp[grep_sem_def]
  \\ qmatch_goalsub_abbrev_tac`COMMANDLINE cl`
  \\ qmatch_assum_abbrev_tac`Abbrev(cl = grep::regexp::fls)`
  \\ xlet_auto >- xsimpl
  \\ xlet_auto >- xsimpl
  \\ Cases_on`parse_regexp (explode regexp)` \\ fs[OPTION_TYPE_def]
  >- (
    xmatch
    \\ xlet_auto >- xsimpl
    \\ xapp_spec output_stderr_spec
    \\ instantiate
    \\ xsimpl
    \\ CONV_TAC SWAP_EXISTS_CONV
    \\ qexists_tac`fs`
    \\ xsimpl)
  \\ qmatch_goalsub_abbrev_tac`FOLDL ff a0 files fs`
  \\ `FOLDL ff a0 files fs = FOLDL ff I fls fs` by simp[Abbr`fls`,Abbr`ff`]
  \\ pop_assum SUBST1_TAC
  \\ simp[Abbr`a0`]
  \\ xmatch
  \\ rename1`parse_regexp _ = SOME r`
  \\ qabbrev_tac`fcs = fs.inode_tbl`
  \\ xfun_spec`appthis`
     `∀f fv fs'.
      FILENAME f fv ∧ hasFreeFD fs' ∧ consistentFS fs' ∧
      FILTER (isFile o FST) fs'.inode_tbl = FILTER (isFile o FST) fs.inode_tbl ∧
      fs'.files = fs.files ⇒
      app p appthis [fv] (STDIO fs')
        (POSTv v. &UNIT_TYPE () v
                  * STDIO (grep_sem_file (regexp_lang r) f fs'))`
  >- (
    rw[]
    \\ first_x_assum match_mp_tac
    \\ xlet_auto >- xsimpl
    \\ xapp
    \\ instantiate
    \\ xsimpl
    \\ simp[grep_sem_file_def]
    \\ `ALOOKUP fs.inode_tbl (File f) = ALOOKUP fs'.inode_tbl (File f)`
    by (
      last_x_assum(mp_tac o Q.AP_TERM`ALOOKUP`)
      \\ disch_then(mp_tac o C Q.AP_THM`File f`)
      \\ simp[ALOOKUP_FILTER,o_DEF,LAMBDA_PROD] )
    \\ fs[]
    \\ reverse IF_CASES_TAC
    >- ( CASE_TAC \\ xsimpl \\ imp_res_tac ALOOKUP_SOME_inFS_fname \\
         fs[inFS_fname_def] >> rfs[])
    \\ CASE_TAC >-(fs[inFS_fname_def] \\ rfs[])
    \\ imp_res_tac inFS_fname_ALOOKUP_EXISTS
    \\ rfs[]
    \\ qmatch_goalsub_abbrev_tac`add_stdout _ s1`
    \\ qmatch_goalsub_abbrev_tac`_ (add_stdout _ s2) * _`
    \\ `s1 = s2` suffices_by xsimpl
    \\ simp[Abbr`s1`,Abbr`s2`]
    \\ AP_TERM_TAC
    \\ simp[FILTER_MAP,concat_cons,MAP_MAP_o,o_DEF,
            all_lines_file_def,lines_of_def]
    \\ AP_TERM_TAC
    \\ simp[FILTER_EQ,build_matcher_def,FRONT_APPEND]
    \\ gen_tac
    \\ fs[Abbr`cl`,grep_termination_assum_def,Abbr`fls`]
    \\ `dom_Brz_alt empty (singleton (normalize r) ())`
    by ( metis_tac[dom_Brz_alt_equal,dom_Brz_def] )
    \\ drule (GSYM(GEN_ALL regexp_matcher_correct)) \\ rw[]
    \\ rw[match_line_def]
    \\ TOP_CASE_TAC
    >- (
      fs[regexp_matcher_with_limit_def,compile_regexp_with_limit_def]
      \\ rfs[IS_SOME_EXISTS] \\ rfs[]
      \\ every_case_tac \\ fs[] )
    \\ imp_res_tac regexp_matcher_with_limit_sound
    \\ rveq \\ fs[])
  \\ reverse(Cases_on`STD_streams fs`) >- (fs[STDIO_def] \\ xpull)
  \\ reverse(Cases_on`consistentFS fs`)
  >-(fs[STDIO_def,IOFS_def] >> xpull >> fs[wfFS_def,consistentFS_def] >> res_tac)
  \\ xapp_spec (INST_TYPE[alpha|->``:mlstring``]app_spec)
  \\ CONV_TAC (RESORT_EXISTS_CONV List.rev)
  \\ qexists_tac`λn. STDIO (FOLDL ff I (TAKE n fls) fs)`
  \\ xsimpl
  \\ qexists_tac`fls`
  \\ xsimpl
  \\ qexists_tac`STRING_TYPE`
  \\ reverse conj_tac
  >- ( simp[Abbr`fls`,LIST_TYPE_def] )
  \\ rw[] \\ rfs[EL_MAP]
  \\ qmatch_assum_abbrev_tac`STRING_TYPE f xv`
  \\ `validArg f`
  by (
    fs[Abbr`fls`,Abbr`f`,explode_implode,EVERY_MEM,MEM_EL,PULL_EXISTS]
    \\ Cases_on`n` \\ fs[] )
  \\ `FILENAME f xv`
  by (
    fs[FILENAME_def,validArg_def,Abbr`f`,explode_implode]
    \\ fs[EVERY_MEM] )
  \\ first_x_assum drule
  \\ `TAKE (n+1) fls = (TAKE n fls) ++ [EL n fls]` by ( simp[TAKE_EL_SNOC] )
  \\ simp[FOLDL_APPEND,Abbr`ff`]
  \\ disch_then match_mp_tac
  \\ imp_res_tac grep_sem_file_lemma
  \\ fs[]
QED

val st = get_ml_prog_state()

Theorem grep_whole_prog_spec:
   consistentFS fs ⇒
   whole_prog_spec ^(fetch_v "grep" st) cl fs NONE
     ((=) (grep_sem cl fs))
Proof
  disch_then assume_tac
  \\ simp[whole_prog_spec_def]
  \\ qexists_tac`grep_sem cl fs`
  \\ simp[GSYM grep_sem_with_numchars,with_same_numchars]
  \\ match_mp_tac (MP_CANON (MATCH_MP app_wgframe (UNDISCH grep_spec)))
  \\ xsimpl
QED

Theorem grep_semantics =
  prove_sem_thm "grep" "grep_prog" grep_whole_prog_spec;
