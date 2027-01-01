(*
  Translation of standard library functions
*)
Theory hol_baseProg
Ancestors
  ml_translator repl_init_envProg misc int_bitwise multiword byte
  sorting sptree grammar location errorLogMonad bitstring
Libs
  preamble ml_translatorLib MapProgLib ml_sptreeLib

(* ------------------------------------------------------------------------- *)
(* Setup                                                                     *)
(* ------------------------------------------------------------------------- *)

val _ = temp_delsimps ["NORMEQ_CONV", "lift_disj_eq", "lift_imp_disj"];

val _ = translation_extends "repl_init_envProg";
val _ = ml_translatorLib.use_sub_check true;

val _ = add_preferred_thy "-";

Theorem NOT_NIL_AND_LEMMA[local]:
  (b <> [] /\ x) = if b = [] then F else x
Proof
  Cases_on `b` THEN FULL_SIMP_TAC std_ss []
QED

val extra_preprocessing = ref [MEMBER_INTRO,MAP];

fun def_of_const tm = let
  val {Thy,Name,...} = dest_thy_const tm
  val def = DB.fetch Thy (Name ^ "_pmatch") handle HOL_ERR _ =>
            DB.fetch Thy (Name ^ "_def") handle HOL_ERR _ =>
            DB.fetch Thy (Name ^ "_DEF") handle HOL_ERR _ =>
            DB.fetch Thy (Name ^ "_thm") handle HOL_ERR _ =>
            DB.fetch Thy Name
  val insts = match_type (type_of (prim_mk_const {Thy = Thy, Name = Name}))
                         (type_of tm)
  in def |> INST_TYPE insts |> REWRITE_RULE (!extra_preprocessing)
         |> CONV_RULE (DEPTH_CONV BETA_CONV)
         |> REWRITE_RULE [NOT_NIL_AND_LEMMA] end;

val _ = find_def_for_const := def_of_const;
val _ = use_long_names := false;

(* ------------------------------------------------------------------------- *)
(* list and rich_list                                                        *)
(* ------------------------------------------------------------------------- *)

val _ = use_long_names := true;

(* TODO:
 *   - This is a discrepancy between HOL's standard libraries and mllist.
 *     Probably the compiler should be using the mllist versions?
 *)
val res = cml_trans_pre "list_el_pre" listTheory.EL;
val list_el_pre = Q.prove(
  `!n xs. list_el_pre n xs = (n < LENGTH xs)`,
  Induct THEN Cases_on `xs` THEN ONCE_REWRITE_TAC [fetch "-" "list_el_pre_def"]
  THEN fs[CONTAINER_def])
  |> update_precondition;

(* -- *)

val res = cml_trans listTheory.REV_DEF;
val res = cml_trans listTheory.TAKE_def;
val res = cml_trans listTheory.DROP_def;

val list_list_to_set_pre_def =
  cml_trans_pre "list_list_to_set_pre" (INST_TYPE [beta |-> alpha] listTheory.LIST_TO_SET_DEF);

Theorem list_list_to_set_pre[local]:
  ∀l x. list_list_to_set_pre l x
Proof
  Induct
  \\ once_rewrite_tac [list_list_to_set_pre_def]
  \\ gvs []
QED

val _ = list_list_to_set_pre |> update_precondition;

val _ = cml_trans rich_listTheory.COUNT_LIST_AUX_def

val _ = cml_trans rich_listTheory.COUNT_LIST_compute

val res = cml_auto_trans $ listTheory.OPT_MMAP_def;
val res = cml_trans $ listTheory.dropWhile_def;

(* ------------------------------------------------------------------------- *)
(* sptree                                                                    *)
(* ------------------------------------------------------------------------- *)

val _ = ml_sptreeLib.translate_sptree ();

(* ------------------------------------------------------------------------- *)
(* alist, finite_map and misc                                                *)
(* ------------------------------------------------------------------------- *)

val _ = use_long_names := false;

(* Finite maps at the supported key types. *)

val _ = MapProgLib.add_fmap_for_cmp mlstringTheory.TotOrd_fast_compare;
val _ = ml_sptreeLib.add_num_fmap ();
val _ = ml_sptreeLib.add_int_fmap ();

val RW = REWRITE_RULE;

val _ = cml_trans (alistTheory.alist_to_fmap_def |> RW [GSYM miscTheory.fmap_update_def]
                                     |> INST_TYPE [alpha|->“:mlstring”]);

val _ = cml_trans (alistTheory.alist_to_fmap_def |> RW [GSYM miscTheory.fmap_update_def]
                                     |> INST_TYPE [alpha|->“:int”]);

val _ = cml_trans (alistTheory.alist_to_fmap_def |> RW [GSYM miscTheory.fmap_update_def]
                                     |> INST_TYPE [alpha|->“:num”]);

val _ = cml_trans (miscTheory.fmap_update_def |> GSYM |> oneline
                                              |> INST_TYPE [alpha|->“:mlstring”]);

val _ = cml_trans (miscTheory.fmap_update_def |> GSYM |> oneline
                                              |> INST_TYPE [alpha|->“:int”]);

val _ = cml_trans (miscTheory.fmap_update_def |> GSYM |> oneline
                                              |> INST_TYPE [alpha|->“:num”]);

val _ = cml_trans (miscTheory.fmap_list_insert_def |> INST_TYPE [alpha|->“:num”]);
val _ = cml_trans (miscTheory.fmap_list_delete_def |> INST_TYPE [alpha|->“:num”]);

val _ = use_long_names := true;

val res = cml_trans (finite_mapTheory.FUPDATE_LIST_THM |> INST_TYPE [alpha |-> “:mlstring”]);
val res = cml_trans $ alistTheory.ADELKEY_def;

val r = cml_trans miscTheory.make_even_def;

val misc_anub_pre_def = cml_auto_trans_pre "misc_anub_pre" miscTheory.anub_def;

Theorem misc_anub_pre[local]:
  ∀l acc. misc_anub_pre l acc
Proof
  ho_match_mp_tac miscTheory.anub_ind
  \\ rpt strip_tac
  \\ once_rewrite_tac [misc_anub_pre_def]
  \\ rpt strip_tac
  \\ gvs [FORALL_PROD]
QED

val _ = misc_anub_pre |> update_precondition;

val _ = cml_trans miscTheory.lookup_any_def;
val res = cml_trans miscTheory.the_def;

(* ------------------------------------------------------------------------- *)
(* pair, sum and option                                                      *)
(* ------------------------------------------------------------------------- *)

val res = cml_trans sumTheory.ISL;
val res = cml_trans sumTheory.ISR;
val r = cml_trans optionTheory.IS_NONE_DEF;
val _ = cml_trans pairTheory.PAIR_MAP
val _ = cml_trans optionTheory.OPTION_BIND_def;
val res = cml_trans pairTheory.LEX_DEF;

(* ------------------------------------------------------------------------- *)
(* sorting                                                                   *)
(* ------------------------------------------------------------------------- *)

val res = cml_trans sortingTheory.PART_DEF;
val res = cml_trans sortingTheory.PARTITION_DEF;

(* ------------------------------------------------------------------------- *)
(* int_bitwise                                                               *)
(* ------------------------------------------------------------------------- *)

(* Signed constants and bit operations are independent of the target width. *)
val _ = cml_trans int_bitwiseTheory.int_not_def;
val _ = cml_trans int_bitwiseTheory.bits_of_num_def;
val _ = cml_trans_pre "int_bitwise_bits_of_int_pre" int_bitwiseTheory.bits_of_int_def;

Theorem int_bitwise_bits_of_int_pre[local]:
  ∀i. int_bitwise_bits_of_int_pre i
Proof
  rw [fetch "-" "int_bitwise_bits_of_int_pre_def",
      int_bitwiseTheory.int_not_def] \\ intLib.COOPER_TAC
QED
val _ = update_precondition int_bitwise_bits_of_int_pre;

val _ = cml_trans int_bitwiseTheory.num_of_bits_def;
val _ = cml_trans int_bitwiseTheory.int_of_bits_def;
val _ = cml_trans int_bitwiseTheory.bits_bitwise_def;
val _ = cml_trans int_bitwiseTheory.int_bitwise_def;
Theorem boolean_ops[local]:
  (($/\ : bool -> bool -> bool) = λx y. x /\ y) ∧
  (($\/ : bool -> bool -> bool) = λx y. x \/ y)
Proof
  simp [FUN_EQ_THM]
QED

val _ = cml_trans (int_bitwiseTheory.int_and_def |> SRULE [FUN_EQ_THM]
  |> ONCE_REWRITE_RULE [boolean_ops]);
val _ = cml_trans (int_bitwiseTheory.int_or_def |> SRULE [FUN_EQ_THM] |> ONCE_REWRITE_RULE [boolean_ops]);
val _ = cml_trans (int_bitwiseTheory.int_xor_def |> SRULE [FUN_EQ_THM] |> ONCE_REWRITE_RULE [boolean_ops]);

(* ------------------------------------------------------------------------- *)
(* integer_word, multiword and byte                                          *)
(* ------------------------------------------------------------------------- *)

(* Constant construction converts through both fixed HOL word widths. *)
fun translate_word_conversions ty = let
  val spec = INST_TYPE [alpha |-> ty]
  val conv = GEN_ALL o CONV_RULE wordsLib.WORD_CONV o spec o SPEC_ALL
  val _ = cml_trans (integer_wordTheory.w2i_eq_w2n |> conv)
  val width = Arbnum.toString (fcpSyntax.dest_numeric_type ty)
  val pre_def = cml_trans_pre ("multiword_n2mw_" ^ width ^ "_pre")
                  (multiwordTheory.n2mw_def |> conv)
  val pre_tm = pre_def |> SPEC_ALL |> concl |> lhs
  val n = mk_var ("n", type_of (rand pre_tm))
  val pre_tm = mk_forall (n, mk_comb (rator pre_tm, n))
  val pre_name = fst (dest_const (rator (snd (dest_forall pre_tm))))
  val total = prove (pre_tm,
    completeInduct_on `n` \\ once_rewrite_tac [pre_def]
    \\ rw [] \\ first_x_assum irule \\ simp [DIV_LT_X])

  val _ = save_thm (pre_name ^ "_total", total)
  val _ = update_precondition total
  val _ = cml_trans (multiwordTheory.i2mw_def |> conv)
  val _ = cml_trans (byteTheory.byte_index_def |> conv)
  val _ = cml_trans (if ty = “:32” then byteTheory.set_byte_32 else byteTheory.set_byte_64)
  val _ = cml_trans (byteTheory.bytes_to_word_def |> conv)
 in () end;
val _ = List.app translate_word_conversions [“:32”,“:64”];

(* ------------------------------------------------------------------------- *)
(* location and grammar                                                      *)
(* ------------------------------------------------------------------------- *)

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

val _ = cml_trans grammarTheory.ptree_head_def

(* ------------------------------------------------------------------------- *)
(* errorLogMonad                                                             *)
(* ------------------------------------------------------------------------- *)

val res = cml_trans $ errorLogMonadTheory.return_def;
val res = cml_auto_trans $ errorLogMonadTheory.bind_def;
val res = cml_trans $ errorLogMonadTheory.log_def;
val res = cml_trans $ errorLogMonadTheory.error_def;

(* ------------------------------------------------------------------------- *)
(* bitstring and numposrep                                                   *)
(* ------------------------------------------------------------------------- *)

val _ = use_long_names := false;

val _ = cml_trans bitstringTheory.zero_extend_def
val _ = cml_trans bitstringTheory.fixwidth_def
val _ = cml_auto_trans bitstringTheory.field_def
val _ = cml_auto_trans_pre "v2n_pre" bitstringTheory.v2n_def;

Theorem l2n_pre:
  ∀b a. a ≠ 0 ⇒ l2n_pre a b
Proof
  Induct>>
  rw[Once (fetch"-""l2n_pre_def")]
QED

val _ = update_precondition l2n_pre;

val v2n_pre = Q.prove(`
  v2n_pre v ⇔ T`,
  EVAL_TAC>>
  fs[l2n_pre]) |> update_precondition;
