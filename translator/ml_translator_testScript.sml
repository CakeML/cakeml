(*
  A collection of functions that have in the past turned out to be tricky to
  translate.
*)
Theory ml_translator_test
Ancestors
  list pair ml_translator
Libs
  ml_translatorLib ml_progLib blastLib

(* Recursive tuple arguments with a user-supplied termination proof. *)
Definition tuple_termination_def:
  tuple_termination (a, b) =
    if a ≤ b then () else tuple_termination (a, b + 1:num)
Termination
  WF_REL_TAC ‘measure (λ(a, b). a - b)’
End

val tuple_termination_translation = cml_trans tuple_termination_def;
val _ = null (hyp tuple_termination_translation) orelse
        failwith "Tuple termination translation retained a precondition";

Definition nested_tuple_termination_def:
  nested_tuple_termination (a, (b, c)) =
    if a ≤ b then c else nested_tuple_termination (a, (b + 1:num, c:num))
Termination
  WF_REL_TAC ‘measure (λ(a, (b, c)). a - b)’
End

val nested_tuple_termination_translation = cml_trans nested_tuple_termination_def;
val _ = null (hyp nested_tuple_termination_translation) orelse
        failwith "Nested tuple termination translation retained a precondition";

val _ = register_type “:'a list”;
val _ = register_type “:'a option”;

(* Both [] and :: should have concrete pattern lists in the cached lemma. *)
val _ = not (can (find_term (aconv ``MAP ast$Pvar``))
                 (concl (case_of ``:'a list``))) orelse
        failwith "List case lemma retained MAP Pvar";

(* A mutual definition whose saved induction theorem uses the definition name. *)
Definition parity_def:
  (my_even 0 = T) /\
  (my_even (SUC n) = my_odd n) /\
  (my_odd 0 = F) /\
  (my_odd (SUC n) = my_even n)
End

Theorem parity_all_variable[local]:
  (∀n. my_even n = if n = 0 then T else my_odd (n - 1)) /\
  (∀n. my_odd n = if n = 0 then F else my_even (n - 1))
Proof
  conj_tac \\ Cases
  \\ simp [parity_def]
QED

val _ = not (can (fetch "-") "my_even_ind") andalso
        not (can (fetch "-") "my_odd_ind") orelse
        failwith "Parity unexpectedly has function-named induction";
val parity_translation = cml_trans parity_all_variable;
val _ = length (fst (strip_forall (concl (latest_ind ())))) = 2 orelse
        failwith "Parity did not use the registered mutual induction";
val _ = null (hyp parity_translation) orelse
        failwith "Parity translation retained an obligation";

(* Restated mutual equations over constants with no registered induction:
   the single-function fallback rejects them. *)
Definition even_flag_def:
  even_flag n ⇔ EVEN n
End

Definition odd_flag_def:
  odd_flag n ⇔ ODD n
End

Theorem flags_all_variable[local]:
  (∀n. even_flag n ⇔ if n = 0 then T else odd_flag (n - 1)) /\
  (∀n. odd_flag n ⇔ if n = 0 then F else even_flag (n - 1))
Proof
  rw [even_flag_def, odd_flag_def] \\ Cases_on ‘n’
  \\ gvs [arithmeticTheory.EVEN, arithmeticTheory.ODD, arithmeticTheory.EVEN_ODD]
QED

val flags_expected_error =
  "Preprocessor failed: definition defines more than one function.";
val flags_translation_error =
  (cml_trans flags_all_variable; NONE)
  handle HOL_ERR err => SOME (Feedback.message_of err);
val _ = flags_translation_error = SOME flags_expected_error orelse
        failwith "Flags translation did not reject the single-function fallback";

(* Define saves induction for the numeric recursion before state is exposed. *)
Definition native_state_step_def:
  native_state_step (n:num) =
    if n = 0 then (I:num -> num) else native_state_step (n - 1) o SUC
End

val native_state_ind = fetch "-" "native_state_step_ind";
val _ = not (can (fetch "-") "native_state_step_trans_ind") orelse
        failwith "Native state recursion unexpectedly has translation induction";
val explicit_native_state_def = PURE_REWRITE_RULE
  [FUN_EQ_THM, COND_RATOR, combinTheory.I_THM, combinTheory.o_THM]
  native_state_step_def;
val _ = ((cml_trans explicit_native_state_def; false) handle HOL_ERR _ => true)
        orelse failwith "Native state translation unexpectedly proved induction";
val _ = aconv (concl (latest_ind ())) (concl native_state_ind) orelse
        failwith "Native state induction was replaced";
val native_state_pre_def = cml_trans_pre "native_state_step_pre" explicit_native_state_def;
val _ = print "Native state recursion: saved _ind selected; precondition defined.\n";

(* A state-passing rewrite needs induction over the explicit state argument.
   Keep a stale saved theorem visible instead of reconstructing over it. *)
Definition state_fold_def:
  (state_fold [] = (λs:num. s)) /\
  (state_fold (x::xs) = (λs. state_fold xs (s + x)))
End

val stale_state_ind = TypeBase.induction_of ``:num list``;
val _ = save_thm ("state_fold_trans_ind", stale_state_ind);
val explicit_state_fold_def = PURE_REWRITE_RULE [FUN_EQ_THM] state_fold_def;
val _ = ((cml_trans explicit_state_fold_def; false) handle HOL_ERR _ => true)
        orelse failwith "Stale state induction was hidden by reconstruction";
val _ = aconv (concl (latest_ind ())) (concl stale_state_ind) orelse
        failwith "Saved state induction was replaced";

(* Generalise the state argument in the list induction predicate. *)
val state_fold_trans_ind = stale_state_ind
  |> Q.SPEC `λxs. ∀s. P xs s`
  |> CONV_RULE (DEPTH_CONV BETA_CONV)
  |> Q.GEN `P`;
val _ = Theory.delete_binding "state_fold_trans_ind";
val _ = save_thm ("state_fold_trans_ind", state_fold_trans_ind);
val corrected_state_translation = cml_trans explicit_state_fold_def;
val _ = null (hyp corrected_state_translation) orelse
        failwith "Strengthened state induction did not close translation";

(* Relation induction must not replace function induction. *)
val list_rel_translation = cml_trans listTheory.LIST_REL_def;
val _ = null (hyp list_rel_translation) orelse
        failwith "LIST_REL selected relation induction";

(* Preserve manual induction over a datatype with auxiliary induction predicates.
   The definition name deliberately differs from the recursive function name. *)
Datatype:
  induction_tree = IndTip 'a
                 | IndBranch induction_tree induction_tree
                 | IndLink (induction_aux option);
  induction_aux = IndAuxTip
                | IndAuxBranch induction_aux induction_aux
                | IndAux induction_tree
End

Definition induction_fold_recursion_def:
  (induction_fold (n:num) (IndTip x) = n) /\
  (induction_fold n (IndBranch left right) =
    induction_fold (induction_fold n right) left) /\
  (induction_fold n (IndLink child) = n)
End

val _ = register_type ``:'a induction_tree``;
val induction_fold_pre_def = cml_trans_pre "induction_fold_pre" induction_fold_recursion_def;

Theorem induction_fold_pre[local]:
  ∀n tree. induction_fold_pre n tree
Proof
  ONCE_REWRITE_TAC [SWAP_FORALL_THM]
  \\ ho_match_mp_tac
       (fetch "-" "induction_tree_induction"
        |> Q.SPECL [`P`, `λaux. T`]
        |> SIMP_RULE std_ss [] |> Q.GEN `P`)
  \\ rpt strip_tac
  \\ once_rewrite_tac [induction_fold_pre_def]
  \\ simp []
QED
val _ = update_precondition induction_fold_pre;
val induction_fold_complete = fetch "-" "induction_fold_v_thm"
                              |> SPEC_ALL |> UNDISCH_ALL;
val _ = null (hyp induction_fold_complete) orelse
        failwith "Nested-datatype fold retained a precondition";

(* Partial patterns must retain their domain precondition after flattening. *)
val _ = ((cml_trans listTheory.LAST_DEF; false) handle HOL_ERR _ => true)
        orelse failwith "LAST translation lost its domain precondition";
val last_pre_def = cml_trans_pre "last_pre" listTheory.LAST_DEF;

Datatype:
  a_ty = A1 | B1 (b_ty list) ;
  b_ty = B2 | A2 a_ty
End

val _ = register_type “:a_ty”;

val ty = “:a_ty”;

Definition dest_A2_def:
  dest_A2 (A2 a) = SOME a ∧
  dest_A2 _ = NONE
End

val r = cml_trans dest_A2_def;

Datatype:
  tyAST = tyOp string (tyAST list)
        | tyVar string
        | tyTup (tyAST list)
End

val _ = register_type “:tyAST”;

Overload boolTy = “tyOp "Bool" []”;
Overload intTy = “tyOp "Int" []”
Overload listTy = “λty. tyOp "[]" [ty]”
Overload funTy = “λd r. tyOp "Fun" [d; r]”

Datatype:
  litAST = litInt int | litString string
End

val _ = register_type “:litAST”;

Datatype:
  patAST = patVar string
         | patApp string (patAST list)
         | patTup (patAST list)
         | patLit litAST
         | patUScore
End

val _ = register_type “:patAST”;

Datatype:
  expAST = expVar string
         | expCon string (expAST list)
         | expOp unit (expAST list)
         | expTup (expAST list)
         | expApp expAST expAST
         | expAbs patAST expAST
         | expIf expAST expAST expAST
         | expLit litAST
         | expLet (expdecAST list) expAST
         | expDo (expdostmtAST list) expAST
         | expCase expAST ((patAST # expAST) list);
  expdecAST = expdecTysig string tyAST
            | expdecPatbind patAST expAST
            | expdecFunbind string (patAST list) expAST ;
  expdostmtAST = expdostmtExp expAST
               | expdostmtBind patAST expAST
               | expdostmtLet (expdecAST list)
End

val _ = register_type “:expAST”;

Definition dest_Var_def:
  dest_Var (expdecTysig a b) = SOME (a,b) ∧
  dest_Var _ = NONE
End

val r = cml_trans dest_Var_def;

(* test hiding of functions in local .. in .. end *)

fun def_of_const tm = let
  val res = dest_thy_const tm handle HOL_ERR _ =>
              failwith ("Unable to translate: " ^ term_to_string tm)
  val name = (#Name res)
  fun def_from_thy thy name =
    DB.fetch thy (name ^ "_pmatch") handle HOL_ERR _ =>
    DB.fetch thy (name ^ "_def") handle HOL_ERR _ =>
    DB.fetch thy (name ^ "_DEF") handle HOL_ERR _ =>
    DB.fetch thy name
  val def = def_from_thy (#Thy res) name handle HOL_ERR _ =>
            failwith ("Unable to find definition of " ^ name)
  in def end;

val _ = (find_def_for_const := def_of_const);

Definition hidden_def:
  hidden x = x + 5:num
End

Definition uses_hidden1_def:
  uses_hidden1 x = hidden x
End

Definition uses_hidden2_def:
  uses_hidden2 x = hidden x * uses_hidden1 x
End

val _ = ml_prog_update open_local_block;
val _ = cml_trans hidden_def;
val _ = ml_prog_update open_local_in_block;
val _ = cml_trans uses_hidden1_def;
val _ = ml_prog_update close_local_blocks;
val _ = clean_v_thms () (* <-- this makes the translator realise that hidden
                               needs to be retranslated; clean_v_thms runs
                               automatically on theory export *)
val _ = cml_auto_trans uses_hidden2_def;

(* test preconditions *)

Definition ZIP2_def:
  (ZIP2 ([],[]) z = []) /\
  (ZIP2 (x::xs,y::ys) z = (x,y) :: ZIP2 (xs, ys) (5:int))
End

(* test timing by setting this
val _ = (ml_translatorLib.trace_timing_to
    := SOME "ml_translator_test_timing.txt")
*)

val res = cml_trans_pre "zip2_pre" ZIP2_def;

val res = cml_trans APPEND;
val res = cml_trans REVERSE_DEF;
val res = cml_trans mllistTheory.tabulate_aux_def;

val res = cml_trans MEMBER_def;

Definition AEVERY_AUX_def:
  (AEVERY_AUX aux P [] = T) /\
  (AEVERY_AUX aux P ((x:'a,y:'b)::xs) =
     if MEMBER x aux then AEVERY_AUX aux P xs else
       P (x,y) /\ AEVERY_AUX (x::aux) P xs)
End

val res = cml_trans AEVERY_AUX_def;

val res = cml_trans mlstringTheory.strcat_def;
(* val res = cml_trans mlstringTheory.concatWith_aux_def *)

Definition ADEL_def:
  (ADEL [] z = []) /\
  (ADEL ((x:'a,y:'b)::xs) z = if x = z then ADEL xs z else (x,y)::ADEL xs z)
End

val res = cml_trans ADEL_def;

Definition ZIP4_def:
  ZIP4 xs = ZIP2 xs 6
End

val res = cml_trans_pre "zip4_pre" ZIP4_def;

Definition char_to_byte_def:
  char_to_byte c = (n2w (ORD c) : word8)
End

val res = cml_trans char_to_byte_def;

(* as in the basis, MAP's precondition only requires that of its function
   argument for the elements of the list *)
val res = cml_trans_ho_pre "map_pre" MAP;

Theorem map_pre_thm[local]:
  map_pre f_pre f xs <=> !x. MEM x xs ==> f_pre x
Proof
  Induct_on ‘xs’ \\ simp [Once (fetch "-" "map_pre_def")] \\ metis_tac []
QED

val _ = update_precondition map_pre_thm;

(* Primitive recursion under MAP: no induction theorem is saved, and the
   recursive call is stated unapplied or partially applied. *)
Datatype:
  rose_tree = RoseLeaf num | RoseNode num (rose_tree list)
End

Definition rose_flatten_def:
  rose_flatten (RoseLeaf n) = [n] ∧
  rose_flatten (RoseNode n ts) = n :: FLAT (MAP rose_flatten ts)
End

Definition rose_label_def:
  rose_label k (RoseLeaf n) = [k + n] ∧
  rose_label k (RoseNode n ts) = (k + n) :: FLAT (MAP (rose_label (k + 1)) ts)
End

val res = cml_trans FLAT;
val _ = not (can (fetch "-") "rose_flatten_ind") orelse
        failwith "Rose flatten unexpectedly has saved induction";
val rose_flatten_translation = cml_trans rose_flatten_def;
val _ = null (hyp rose_flatten_translation) orelse
        failwith "Rose flatten translation retained an obligation";
val _ = fst (dest_var (fst (dest_forall (concl (latest_ind ()))))) = "P0" orelse
        failwith "Rose flatten did not use the datatype induction";
val _ = not (String.isSubstring "genvar"
               (term_to_string (fetch "-" "rose_flatten_v_def" |> concl |> rhs))) orelse
        failwith "Rose flatten code leaks generated variable names";
val rose_label_translation = cml_trans rose_label_def;
val _ = null (hyp rose_label_translation) orelse
        failwith "Rose label translation retained an obligation";

(* Mutual recursion over a datatype and its list, without a saved induction
   theorem named after either function. *)
Datatype:
  list_data = LeafData num | ListData (list_data list)
End

Definition list_data_length_def:
  (list_data_length1 (LeafData n) = n) /\
  (list_data_length1 (ListData ds) = list_data_length2 ds) /\
  (list_data_length2 [] = 0n) /\
  (list_data_length2 (d::ds) = list_data_length1 d + list_data_length2 ds)
End

val _ = not (can (fetch "-") "list_data_length1_ind") orelse
        failwith "List data length unexpectedly has function-named induction";
val list_data_length_translation = cml_trans list_data_length_def;
val _ = null (hyp list_data_length_translation) orelse
        failwith "List data length translation retained an obligation";
val _ = aconv (concl (latest_ind ())) (concl (fetch "-" "list_data_length_ind")) orelse
        failwith "List data length did not use the registered induction";

(* Mutual recursion through options and pairs inside lists, with a definition
   name that matches no function name. *)
Datatype:
  pexp = PLit num | PCon (num option) (pexp list) | PMat pexp ((num # pexp) list)
End

Definition pexp_measure_def:
  (pexp_count (PLit n) = n) /\
  (pexp_count (PCon opt es) = pexp_counts es) /\
  (pexp_count (PMat e pes) = pexp_count e + pexp_count_pes pes) /\
  (pexp_counts [] = 0) /\
  (pexp_counts (e::es) = pexp_count e + pexp_counts es) /\
  (pexp_count_pes [] = 0) /\
  (pexp_count_pes ((n,e)::pes) = n + pexp_count e + pexp_count_pes pes)
End

val _ = not (can (fetch "-") "pexp_count_ind") orelse
        failwith "Nested count unexpectedly has function-named induction";
val pexp_translation = cml_trans pexp_measure_def;
val _ = null (hyp pexp_translation) orelse
        failwith "Nested count translation retained an obligation";
val _ = aconv (concl (latest_ind ())) (concl (fetch "-" "pexp_measure_ind")) orelse
        failwith "Nested count did not use the registered induction";

val _ = translate_tm “λx. pure_seq (n+1:num) x”
  |> concl |> find_term (can (match_term “Let NONE”))

(*
val res = cml_trans mlstringTheory.explode_aux_def;

val res = cml_trans mlstringTheory.explode_def;

Definition string_to_bytes_def:
  string_to_bytes s = MAP char_to_byte (explode s)
End

val res = cml_trans string_to_bytes_def;
*)

val res = cml_trans miscTheory.any_word64_ror_def

Definition bar_def:
  bar = []:'a list
End
val res = cml_trans bar_def

Definition foo1_def:
  foo1 = if bar = []:'a list then [] else []:'a list
End
val res = cml_trans foo1_def

Definition foo2_def:
  foo2 = 4:num
End
val res = cml_trans foo2_def

Datatype:
  foo = <| next_loc : num
            ; start : num
            ; do_mti : bool
            ; do_known : bool
            ; do_call : bool |>
End
val res = register_type``:foo``

Definition foo_def:
  foo (k:num) n =
  if n = 0 then []
  else if n ≤ 256n then [k]
  else foo (k+1) (n-256)
Termination
  WF_REL_TAC `measure SND`\\fs[]
End

val res = cml_trans foo_def

Datatype:
  bar1 = ta | ti
End
Datatype:
  bar2 = Ta | TI
End
val _ = register_type ``:bar1``
val _ = register_type ``:bar2``

Definition and_pre_def:
  and_pre x ⇔ x <> 0i ∧ 2 / x > 0
End
Definition or_pre_def:
  or_pre x = if (x = 0) \/ 2 / x > 0 then and_pre x \/ 0 < x else x < 0
End
val res =  cml_trans and_pre_def;
val res =  cml_trans or_pre_def;

val _ = register_type ``:'a list``

Datatype:
  exn_type = Fail string | Subscript
End

val _ = register_exn_type ``:exn_type``

(* test cml_trans_pre on a recursive function *)

Theorem word64_msb_thm[local]:
  !w. word_msb (w:word64) =
         ((w && 0x8000000000000000w) = 0x8000000000000000w)
Proof
  blastLib.BBLAST_TAC
QED

val res = cml_trans word64_msb_thm;

val res = cml_trans_pre "arith_shift_right_pre" (miscTheory.arith_shift_right_def
                     |> INST_TYPE [alpha|->``:64``]
                     |> PURE_REWRITE_RULE [wordsTheory.dimindex_64]
                     |> CONV_RULE (DEPTH_CONV wordsLib.WORD_GROUND_CONV));

Theorem arith_shift_right_pre[local]:
  ∀w n. arith_shift_right_pre w n
Proof
  ho_match_mp_tac (latest_ind ())
  \\ rpt strip_tac
  \\ once_rewrite_tac [fetch "-" "arith_shift_right_pre_def"]
  \\ rpt strip_tac
  \\ fs [FORALL_PROD]
  \\ first_x_assum match_mp_tac \\ wordsLib.WORD_EVAL_TAC \\ rw[]
QED

val _ = arith_shift_right_pre |> update_precondition;

Definition shift_test_def:
  shift_test (x:word64) y = arith_shift_right x y
End

val res = cml_trans shift_test_def;

val _ = res |> hyp |> null orelse fail ();

(* Translation failure with primes *)
Datatype:
  idrec = <|v : num; f : 'a|>
End

Datatype:
  t = V num | F 'a | D t t
End

Definition test_def:
  test ids = D (F ids.f) (V ids.v)
End

val res = cml_trans test_def;

(* Test floating-point support *)
Definition test1_def:
  test1 f = float64_add f f
End

val res = cml_trans test1_def;

(* FMA: *)

Definition test2_def:
  test2 f1 f2 f3 = float64_fma f1 f2 f3
End

val res = cml_trans test2_def;

(* tricky datatype *)

val _ = register_type ``:'a option``;
val _ = register_type ``:'a list``;
val _ = register_type ``:('a # 'b)``;

Datatype:
  tt = AA1
     | BB1 tt
     | CC1 (tt option)
     | DD1 (tt list)
     | EE1 (tt # tt)
End

val _ = register_type ``:tt``;

(* test cml_trans_pre on a recursive function again *)

Definition test3_def:
  test3 x =
  (case x of
   | AA1 => [()]
   | BB1 x => test3 x ++ [()]
   | CC1 NONE => []
   | CC1 (SOME x) => test3 x ++ REVERSE (test3 x)
   | DD1 tts =>
       (case tts of
        | [] => [(); ()]
        | (tt :: tts) => test3 (DD1 tts) ++ test3 tt)
   | EE1 (x, y) => REVERSE (test3 x) ++ test3 y)
End

val r = cml_trans_pre "test3_pre" test3_def;

(* registering types inside modules *)

Datatype:
  my_type = my_case1 | my_case2 | my_case3
End
Definition my_fun_def:
  (my_fun my_case1 = 0n) /\ (my_fun my_case2 = 1n) /\
                         (my_fun my_case3 = 2n)
End

val r = register_type ``:'a option``;

val _ = ml_prog_update (open_module "My_module");
val r = register_type ``:my_type``;
val _ = ml_prog_update (close_module NONE);
val r = cml_trans my_fun_def;

Datatype:
  my_type3 = SomE num num | NonE
End

val _ = ml_prog_update (open_module "My_other_module");
val r = register_type ``:my_type3``;
val res3 = cml_trans_pre "the_pre" optionTheory.THE_DEF
val _ = ml_prog_update (close_module NONE);

(* test the abstract translator is working *)

Definition map_again_def:
  map_again f [] = []
  /\ map_again f (x :: xs) = f x :: map_again f xs
End

Definition inc_list_def:
  inc_list xs = map_again (\x. x + SUC 0) xs
End

val r = cml_abs_trans map_again_def;
val r = cml_abs_trans inc_list_def;
val r = concretise [``map_again``, ``inc_list``];

(* check EqualityType proves for some modestly complex datatypes *)

Datatype:
  a_type = AT_Nil | AT_Rec (a_type list) ((a_type # num) list)
End
Datatype:
  a_b_type = ABT_Nil
  | ABT_Rec (bool list) ((a_b_type # num) list)
End
Datatype:
  a_c_type = ACT_Nil | ACT_One 'a | ACT_Two 'b | ACT_Rec ((a_c_type # num) list)
End
Datatype:
  simple_type = STA | STB | STC | STX | STY | STZ
End
Datatype:
  simple_type2 = ST2A | ST2B | ST2C | ST2X | ST2Y | ST2Z
End

val r = register_type ``:a_type``;
val r = register_type ``:a_b_type``;
val r = register_type ``:('a, 'b) a_c_type``;
val r = register_type ``:simple_type``;
val r = register_exn_type ``:simple_type2``;

val a_inv = get_type_inv ``:a_type``;
val a_b_inv = get_type_inv ``:a_b_type``;
val a_c_inv_num = get_type_inv ``:(num, num) a_c_type``;
val st_inv = get_type_inv ``:simple_type``;
val st2_inv = get_type_inv ``:simple_type2``;

Theorem EqTyp_test_lemmas:
   EqualityType (^a_inv) /\ EqualityType (^a_b_inv)
    /\ EqualityType (^a_c_inv_num) /\ EqualityType (^st_inv)
    /\ EqualityType (^st2_inv)
Proof
  fs (map (REWRITE_RULE [AND_IMP_INTRO]) (eq_lemmas ()))
QED

(* FIXME: mutually recursive datastructures don't seem to work *)

(* register a type for which EqualityType can't be proven *)

Datatype:
  non_eq_type = Non_Eq_Type (num -> bool) (num list)
End

val r = register_type ``: non_eq_type``;

val part_dummy_v_fun = fetch_v_fun ``: non_eq_type``;

(* translating within nested local blocks and modules *)

Definition hidden_f1_def:
  hidden_f1 xs = REVERSE xs ++ [()]
End
Definition global_f2_def:
  global_f2 xs = hidden_f1 xs ++ [()]
End
Definition hidden_f3_def:
  hidden_f3 xs = global_f2 (hidden_f1 xs)
End
Definition module_f4_def:
  module_f4 xs = hidden_f3 (global_f2 xs)
End
Definition module_f5_def:
  module_f5 xs = module_f4 xs
End
Definition global_f6_def:
  global_f6 xs = module_f5 xs ++ module_f4 xs
End

val r = cml_trans REVERSE_DEF;
val _ = ml_prog_update open_local_block;
val r = cml_trans hidden_f1_def;
val _ = ml_prog_update open_local_in_block;
val r = cml_trans global_f2_def;
val _ = ml_prog_update (open_module "f4_module");
val _ = ml_prog_update open_local_block;
val r = cml_trans hidden_f3_def;
val _ = ml_prog_update open_local_in_block;
val r = cml_trans module_f4_def;
val _ = ml_prog_update open_local_block;
val _ = ml_prog_update open_local_in_block;
val r = cml_trans module_f5_def;
val _ = ml_prog_update close_local_blocks;
val _ = ml_prog_update (close_module NONE);
val _ = ml_prog_update close_local_block;
val r = cml_trans global_f6_def;

(* translating within nested modules *)

Definition m1_m2_f_def:
  m1_m2_f i = SUC 1 + i
End
Definition m1_m3_f_def:
  m1_m3_f i = m1_m2_f (SUC i)
End
Definition m1_f_def:
  m1_f i = m1_m2_f (m1_m3_f i)
End
Definition m4_f_def:
  m4_f i = m1_f i + m1_m3_f (m1_m2_f i)
End
Definition m4_m5_f_def:
  m4_m5_f i = m1_f i + m4_f i + m1_m2_f i
End

val _ = ml_prog_update (open_module "m1");
val _ = ml_prog_update (open_module "m2");
val r = cml_trans m1_m2_f_def;
val _ = ml_prog_update (close_module NONE);
val _ = ml_prog_update (open_module "m3");
val r = cml_trans m1_m3_f_def;
val _ = ml_prog_update (close_module NONE);
val r = cml_trans m1_f_def;
val _ = ml_prog_update (close_module NONE);
val _ = ml_prog_update (open_module "m4");
val r = cml_trans m4_f_def;
val _ = ml_prog_update (open_module "m5");
val r = cml_trans m4_m5_f_def;
val _ = ml_prog_update (close_module NONE);
val _ = ml_prog_update (close_module NONE);

(* test support for HOL_STRING_TYPE *)

val _ = use_string_type true;

Definition str_ex1_def:
  str_ex1 s1 s2 = if LENGTH s1 = 0 then "Hello!" else
                  if EL 0 s1 = #"\n" then s1 else STRCAT s1 s2
End

val res = cml_trans_pre "str_ex1_pre" str_ex1_def;

val str_ex1_pre_thm = Q.prove(
  `str_ex1_pre s1 s2 = T`,
  rw [fetch "-" "str_ex1_pre_def",DECIDE ``0 < n <=> n <> 0n``])
  |> update_precondition;

val res = cml_trans_ho_pre "map_1_pre" MAP;

Theorem map_1_pre_thm[local]:
  map_1_pre f_pre f xs <=> !x. MEM x xs ==> f_pre x
Proof
  Induct_on ‘xs’ \\ simp [Once (fetch "-" "map_1_pre_def")] \\ metis_tac []
QED

val _ = update_precondition map_1_pre_thm;

Definition str_ex2_def:
  str_ex2 s1 = MAP ORD (str_ex1 s1 "Test")
End

val res = cml_trans str_ex2_def; (* causes warning *)

Definition str_ex3_def:
  str_ex3 s1 = MAP ORD (EXPLODE (str_ex1 s1 "Test"))
End

val res = cml_trans str_ex3_def; (* doesn't cause warning *)

Definition str_ex4_def:
  str_ex4 s1 = MAP CHR (str_ex3 s1)
End

val res = cml_trans_pre "str_ex4_pre" str_ex4_def;

val str_ex4_pre_thm = Q.prove(
  `str_ex4_pre s1 = T`,
  rw [fetch "-" "str_ex4_pre_def",str_ex3_def,MEM_MAP]
  \\ fs [stringTheory.ORD_BOUND])
  |> update_precondition;

Definition str_ex5_def:
  str_ex5 s1 = if s1 = "Hello" then "There!" else IMPLODE (MAP CHR (str_ex3 s1))
End

val res = cml_trans_pre "str_ex5_pre" str_ex5_def;

val str_ex5_pre_thm = Q.prove(
  `str_ex5_pre s1 = T`,
  rw [fetch "-" "str_ex5_pre_def",str_ex3_def,MEM_MAP]
  \\ fs [stringTheory.ORD_BOUND])
  |> update_precondition;

Definition str_ex6_def:
  str_ex6 s <=>
    s <> "before" /\ s <> "div" /\ s <> "mod" /\ s <> "o" ∧
    if s = "" then T else HD s = #" "
End

val res = cml_trans str_ex6_def;

Definition id_to_string_def:
  id_to_string (Short s) = implode s /\
  id_to_string (Long x id) = concat [implode x; implode "."; id_to_string id]
End

val res = cml_trans id_to_string_def;

val _ = use_string_type true;

val _ = (translate_tm ``"hi"`` |> concl |> rator |> rand |> astSyntax.is_Lit)
        orelse failwith "incorrectly translates string literals";

val r = translate_tm ``\c. STRING c ""``;

(* more advanced test of HOL_STRING_TYPE *)

Datatype:
  oldlit =
    IntLit int
  | Char char
  | StrLit string
  | Word8 word8
  | Word64 word64
  | Float64 word64
End

(* step 1: reg a type with string inside, StrLit : string -> lit *)
val _ = use_string_type true;
val _ = register_type ``:oldlit``

(* step 2: translate a function that walks a char list producing datatype with strings *)
val _ = use_string_type false;
Definition chop_str_def:
  chop_str [] = [] /\
  chop_str xs = StrLit (TAKE 5 xs) :: chop_str (DROP 5 xs)
Termination
  WF_REL_TAC `measure LENGTH` \\ fs [LENGTH_DROP]
End
val res = cml_trans TAKE_def;
val res = cml_trans DROP_def;
val res = cml_trans chop_str_def

Definition foo_sub_def:
  foo_sub (x:num) y = x - y
End

(* default: generates a precondition *)
val res = cml_trans_pre "foo_sub_pre" foo_sub_def;

val _ = use_sub_check true;

(* no precondition *)
val res = cml_trans foo_sub_def;

(* constructor names that collide once mangled into ML constructor names must
   be rejected when the type is registered *)

Datatype:
  clash_ty = Clash | clash
End

val _ = let
  val ok = (register_type “:clash_ty”; false)
             handle e as HOL_ERR _ =>
               String.isSubstring "to the same ML constructor name"
                                  (Feedback.exn_to_string e)
  in if ok then () else
       failwith "register_type accepted clashing constructor names" end;

(* strsub_unsafe translates to Strsub_unsafe; plain strsub keeps Strsub *)

Definition char_at_def:
  char_at s n = strsub s n
End

Definition char_at_unsafe_def:
  char_at_unsafe s n = strsub_unsafe s n
End

val res = cml_trans_pre "char_at_pre" char_at_def;
val res = cml_trans_pre "char_at_unsafe_pre" char_at_unsafe_def;

val _ = let
  fun uses op_tm name =
    can (find_term (aconv op_tm)) (concl (fetch "-" (name ^ "_v_def")))
  in if uses “Strsub” "char_at" andalso
        not (uses “Strsub_unsafe” "char_at") andalso
        uses “Strsub_unsafe” "char_at_unsafe" andalso
        not (uses “Strsub” "char_at_unsafe")
     then () else
       failwith "strsub/strsub_unsafe translated to the wrong primitive" end;

Theorem char_at_unsafe_pre_bound[local]:
  char_at_unsafe_pre s n ⇔ n < strlen s
Proof
  simp [fetch "-" "char_at_unsafe_pre_def"]
QED

Definition count_char_def:
  count_char c s i =
    if i < strlen s then
      (if strsub_unsafe s i = c then 1 else 0) + count_char c s (i + 1)
    else 0n
Termination
  WF_REL_TAC ‘measure (λ(c,s,i). strlen s - i)’
End

val res = cml_trans count_char_def;

val _ = not (can (fetch "-") "count_char_pre_def") orelse
        failwith "count_char retained the strsub_unsafe bound as a precondition";

Definition smallnum_div_test_def:
  smallnum_div_test x y = smallnum_div x y
End

val _ = cml_trans_pre "smallnum_div_test_pre" smallnum_div_test_def;

Definition smallint_div_test_def:
  smallint_div_test x y = smallint_div x y
End

val _ = cml_trans_pre "smallint_div_test_pre" smallint_div_test_def;

Definition smallnum_add_vec_test_def:
  smallnum_add_vec_test x y witness = smallnum_add_vec x y witness
End

val _ = cml_trans_pre "smallnum_add_vec_test_pre" smallnum_add_vec_test_def;

Definition smallint_lt_vec_test_def:
  smallint_lt_vec_test x y witness = smallint_lt_vec x y witness
End

val _ = cml_trans_pre "smallint_lt_vec_test_pre" smallint_lt_vec_test_def;

val _ = let
  fun check name primitive arity = let
    val code = fetch "-" (name ^ "_v_def") |> concl |> rhs
    val call = find_term (can (match_term “App ^primitive args”)) code
    val args = call |> rand |> listSyntax.dest_list |> fst
    in length args = arity orelse
       failwith (name ^ " translated with the wrong primitive arity") end
  in
    check "smallnum_div_test" “UnsafeIndexArith (Div RoundDown)” 2;
    check "smallint_div_test" “UnsafeIndexArith (Div RoundDown)” 2;
    check "smallnum_add_vec_test" “UnsafeIndexArith Add” 3;
    check "smallint_lt_vec_test" “UnsafeIndexTest (Compare Lt)” 3
  end;

(* Each example checks the preconditions with and without a vector witness. *)
local
  fun check_precondition def expected = let
    val name = def |> SPEC_ALL |> concl |> lhs |> strip_comb |> fst
                   |> dest_const |> fst
    val _ = cml_trans_pre (name ^ "_pre") def
    val (call, condition) = fetch "-" (name ^ "_pre_def")
      |> SPEC_ALL |> concl |> dest_eq
    val (args, wanted) = strip_abs expected
    val actual = subst (ListPair.mapEq (fn (x,y) => x |-> y)
      (snd (strip_comb call), args)) condition
    fun includes xs ys = List.all (fn x => List.exists (aconv x) ys) xs
    val actual_parts = boolSyntax.strip_conj actual
    val wanted_parts = boolSyntax.strip_conj wanted
    in includes actual_parts wanted_parts andalso
       includes wanted_parts actual_parts orelse
       failwith (name ^ " generated an unexpected precondition: " ^
                 term_to_string actual) end
in

Definition smallnum_sub_pre_test_def:
  smallnum_sub_pre_test i j (witness:num vector) =
    (smallnum_sub i j, smallnum_sub_vec i j witness)
End

val _ = check_precondition smallnum_sub_pre_test_def
  “λ(i:num) (j:num) (witness:num vector).
    index_in_bounds NONE (&i) ∧ index_in_bounds NONE (&j) ∧ j ≤ i ∧
    index_in_bounds (SOME (256 * length witness)) (&i) ∧
    index_in_bounds (SOME (256 * length witness)) (&j)”;

Definition smallnum_div_pre_test_def:
  smallnum_div_pre_test i j (witness:num vector) =
    (smallnum_div i j, smallnum_div_vec i j witness)
End

val _ = check_precondition smallnum_div_pre_test_def
  “λ(i:num) (j:num) (witness:num vector).
    index_in_bounds NONE (&i) ∧ index_in_bounds NONE (&j) ∧ j ≠ 0 ∧
    index_in_bounds (SOME (256 * length witness)) (&i) ∧
    index_in_bounds (SOME (256 * length witness)) (&j)”;

Definition smallnum_mod_pre_test_def:
  smallnum_mod_pre_test i j (witness:num vector) =
    (smallnum_mod i j, smallnum_mod_vec i j witness)
End

val _ = check_precondition smallnum_mod_pre_test_def
  “λ(i:num) (j:num) (witness:num vector).
    index_in_bounds NONE (&i) ∧ index_in_bounds NONE (&j) ∧ j ≠ 0 ∧
    index_in_bounds (SOME (256 * length witness)) (&i) ∧
    index_in_bounds (SOME (256 * length witness)) (&j)”;

Definition smallint_div_pre_test_def:
  smallint_div_pre_test i j (witness:num vector) =
    (smallint_div i j, smallint_div_vec i j witness)
End

val _ = check_precondition smallint_div_pre_test_def
  “λ(i:int) (j:int) (witness:num vector).
    index_in_bounds NONE i ∧ index_in_bounds NONE j ∧
    index_in_bounds NONE (i / j) ∧ j ≠ 0 ∧
    index_in_bounds (SOME (256 * length witness)) i ∧
    index_in_bounds (SOME (256 * length witness)) j ∧
    index_in_bounds (SOME (256 * length witness)) (i / j)”;

Definition smallint_mod_pre_test_def:
  smallint_mod_pre_test i j (witness:num vector) =
    (smallint_mod i j, smallint_mod_vec i j witness)
End

val _ = check_precondition smallint_mod_pre_test_def
  “λ(i:int) (j:int) (witness:num vector).
    index_in_bounds NONE i ∧ index_in_bounds NONE j ∧ j ≠ 0 ∧
    index_in_bounds (SOME (256 * length witness)) i ∧
    index_in_bounds (SOME (256 * length witness)) j”;

Definition smallnum_shift_left_pre_test_def:
  smallnum_shift_left_pre_test i j (witness:num vector) =
    (smallnum_shift_left i j, smallnum_shift_left_vec i j witness)
End

val _ = check_precondition smallnum_shift_left_pre_test_def
  “λ(i:num) (j:num) (witness:num vector).
    index_in_bounds NONE (&i) ∧ index_in_bounds NONE (&j) ∧
    index_in_bounds NONE (&(i * 2 ** j)) ∧
    index_in_bounds (SOME (256 * length witness)) (&i) ∧
    index_in_bounds (SOME (256 * length witness)) (&j) ∧
    index_in_bounds (SOME (256 * length witness)) (&(i * 2 ** j))”;

Definition smallnum_shift_right_pre_test_def:
  smallnum_shift_right_pre_test i j (witness:num vector) =
    (smallnum_shift_right i j, smallnum_shift_right_vec i j witness)
End

val _ = check_precondition smallnum_shift_right_pre_test_def
  “λ(i:num) (j:num) (witness:num vector).
    index_in_bounds NONE (&i) ∧ index_in_bounds NONE (&j) ∧
    index_in_bounds (SOME (256 * length witness)) (&i) ∧
    index_in_bounds (SOME (256 * length witness)) (&j)”;

Definition smallnum_sub_str_pre_test_def:
  smallnum_sub_str_pre_test i j witness = smallnum_sub_str i j witness
End

val _ = check_precondition smallnum_sub_str_pre_test_def
  “λ(i:num) (j:num) (witness:mlstring).
    index_in_bounds (SOME (32 * strlen witness)) (&i) ∧
    index_in_bounds (SOME (32 * strlen witness)) (&j) ∧ j ≤ i”;

Definition smallnum_div_str_pre_test_def:
  smallnum_div_str_pre_test i j witness = smallnum_div_str i j witness
End

val _ = check_precondition smallnum_div_str_pre_test_def
  “λ(i:num) (j:num) (witness:mlstring).
    index_in_bounds (SOME (32 * strlen witness)) (&i) ∧
    index_in_bounds (SOME (32 * strlen witness)) (&j) ∧ j ≠ 0”;

Definition smallnum_shift_left_str_pre_test_def:
  smallnum_shift_left_str_pre_test i j witness = smallnum_shift_left_str i j witness
End

val _ = check_precondition smallnum_shift_left_str_pre_test_def
  “λ(i:num) (j:num) (witness:mlstring).
    index_in_bounds (SOME (32 * strlen witness)) (&i) ∧
    index_in_bounds (SOME (32 * strlen witness)) (&j) ∧
    index_in_bounds (SOME (32 * strlen witness)) (&(i * 2 ** j))”;

Definition smallnum_shift_right_str_pre_test_def:
  smallnum_shift_right_str_pre_test i j witness = smallnum_shift_right_str i j witness
End

val _ = check_precondition smallnum_shift_right_str_pre_test_def
  “λ(i:num) (j:num) (witness:mlstring).
    index_in_bounds (SOME (32 * strlen witness)) (&i) ∧
    index_in_bounds (SOME (32 * strlen witness)) (&j) ∧
    index_in_bounds NONE (&j)”;

Definition smallnum_mod_str_pre_test_def:
  smallnum_mod_str_pre_test i j witness = smallnum_mod_str i j witness
End

val _ = check_precondition smallnum_mod_str_pre_test_def
  “λ(i:num) (j:num) (witness:mlstring).
    index_in_bounds (SOME (32 * strlen witness)) (&i) ∧
    index_in_bounds (SOME (32 * strlen witness)) (&j) ∧ j ≠ 0”;

Definition smallint_div_str_pre_test_def:
  smallint_div_str_pre_test i j witness = smallint_div_str i j witness
End

val _ = check_precondition smallint_div_str_pre_test_def
  “λ(i:int) (j:int) (witness:mlstring).
    index_in_bounds (SOME (32 * strlen witness)) i ∧
    index_in_bounds (SOME (32 * strlen witness)) j ∧
    index_in_bounds (SOME (32 * strlen witness)) (i / j) ∧ j ≠ 0”;

Definition smallint_mod_str_pre_test_def:
  smallint_mod_str_pre_test i j witness = smallint_mod_str i j witness
End

val _ = check_precondition smallint_mod_str_pre_test_def
  “λ(i:int) (j:int) (witness:mlstring).
    index_in_bounds (SOME (32 * strlen witness)) i ∧
    index_in_bounds (SOME (32 * strlen witness)) j ∧ j ≠ 0”;

Definition smallint_lt_str_pre_test_def:
  smallint_lt_str_pre_test i j witness = smallint_lt_str i j witness
End

val _ = check_precondition smallint_lt_str_pre_test_def
  “λ(i:int) (j:int) (witness:mlstring).
    index_in_bounds (SOME (32 * strlen witness)) i ∧
    index_in_bounds (SOME (32 * strlen witness)) j”;

val _ = List.app (fn (name, primitive) => let
  val code = fetch "-" (name ^ "_v_def") |> concl |> rhs
  val call = find_term (can (match_term “App ^primitive args”)) code
  val args = call |> rand |> listSyntax.dest_list |> fst
  in if length args = 3 then () else
     failwith (name ^ " lost its string witness argument") end)
  [("smallnum_sub_str_pre_test", “UnsafeIndexArith Sub”),
   ("smallnum_div_str_pre_test", “UnsafeIndexArith (Div RoundDown)”),
   ("smallnum_shift_left_str_pre_test", “UnsafeIndexArith (Shift Lsl)”),
   ("smallnum_shift_right_str_pre_test", “UnsafeIndexArith (Shift Lsl)”),
   ("smallnum_mod_str_pre_test", “UnsafeIndexArith (ast$Mod RoundDown)”),
   ("smallint_div_str_pre_test", “UnsafeIndexArith (Div RoundDown)”),
   ("smallint_mod_str_pre_test", “UnsafeIndexArith (ast$Mod RoundDown)”),
   ("smallint_lt_str_pre_test", “UnsafeIndexTest (Compare Lt)”)];

(* The bitwise operations, each without a witness, with a vector and with a
   string *)
Definition smallnum_and_forms_test_def:
  smallnum_and_forms_test i j (vec:num vector) str =
    (smallnum_and i j, smallnum_and_vec i j vec, smallnum_and_str i j str)
End

Definition smallnum_or_forms_test_def:
  smallnum_or_forms_test i j (vec:num vector) str =
    (smallnum_or i j, smallnum_or_vec i j vec, smallnum_or_str i j str)
End

Definition smallnum_xor_forms_test_def:
  smallnum_xor_forms_test i j (vec:num vector) str =
    (smallnum_xor i j, smallnum_xor_vec i j vec, smallnum_xor_str i j str)
End

Definition smallint_and_forms_test_def:
  smallint_and_forms_test i j (vec:num vector) str =
    (smallint_and i j, smallint_and_vec i j vec, smallint_and_str i j str)
End

Definition smallint_or_forms_test_def:
  smallint_or_forms_test i j (vec:num vector) str =
    (smallint_or i j, smallint_or_vec i j vec, smallint_or_str i j str)
End

Definition smallint_xor_forms_test_def:
  smallint_xor_forms_test i j (vec:num vector) str =
    (smallint_xor i j, smallint_xor_vec i j vec, smallint_xor_str i j str)
End

Definition smallint_shift_forms_test_def:
  smallint_shift_forms_test i j (vec:num vector) str =
    (smallint_shift i j, smallint_shift_vec i j vec, smallint_shift_str i j str)
End

val _ = List.app (fn (def, primitive, inputs, result, others) => let
    val bounds = [“NONE:num option”, “SOME (256 * length (vec:num vector))”,
                  “SOME (32 * strlen str)”]
    val in_bounds = List.concat (map (fn bound =>
      map (fn i => “index_in_bounds ^bound ^i”) (inputs @ [result])) bounds)
    val args = def |> SPEC_ALL |> concl |> lhs |> strip_comb |> snd
    val _ = check_precondition def
      (list_mk_abs (args, list_mk_conj (in_bounds @ others)))
    val name = def |> SPEC_ALL |> concl |> lhs |> strip_comb |> fst
                   |> dest_const |> fst
    val code = fetch "-" (name ^ "_v_def") |> concl |> rhs
    val calls = find_terms (can (match_term “App ^primitive args”)) code
    val arities = map (length o fst o listSyntax.dest_list o rand) calls
    in if Listsort.sort Int.compare arities = [2,3,3] then () else
       failwith (name ^ " translated with the wrong primitives") end)
  let
    val nums = [“&(i:num):int”, “&(j:num):int”]
    val ints = [“i:int”, “j:int”]
    fun num_case def primitive result =
      (def, primitive, nums, “&(Num ^result):int”, [“0i ≤ ^result”])
    fun int_case def primitive result = (def, primitive, ints, result, [])
  in
    [num_case smallnum_and_forms_test_def “UnsafeIndexArith And” “int_and (&i) (&j)”,
     num_case smallnum_or_forms_test_def “UnsafeIndexArith Or” “int_or (&i) (&j)”,
     num_case smallnum_xor_forms_test_def “UnsafeIndexArith Xor” “int_xor (&i) (&j)”,
     int_case smallint_and_forms_test_def “UnsafeIndexArith And” “int_and i j”,
     int_case smallint_or_forms_test_def “UnsafeIndexArith Or” “int_or i j”,
     int_case smallint_xor_forms_test_def “UnsafeIndexArith Xor” “int_xor i j”,
     int_case smallint_shift_forms_test_def “UnsafeIndexArith (Shift Lsl)” “int_shift i j”]
  end;

(* if ptr_eq: a pointer-equality fast path. The proof obligation
   x = y ⇒ t1 = t2 is discharged automatically when simp can prove it. *)
Definition ptr_eq_fast_eq_def:
  ptr_eq_fast_eq (xs:num list) ys = if ptr_eq xs ys then T else xs = ys
End

val ptr_eq_fast_eq_translation = cml_trans ptr_eq_fast_eq_def;
val _ = null (hyp ptr_eq_fast_eq_translation) orelse
        failwith "ptr_eq fast path retained a precondition";
val _ = can (find_term (can (match_term “App PtrEq args”)))
          (fetch "-" "ptr_eq_fast_eq_v_def" |> concl |> rhs) orelse
        failwith "ptr_eq was not translated to PtrEq";

(* when the branches can differ on equal arguments, x = y ⇒ t1 = t2 becomes
   a precondition (here simplified to x ≠ y) *)
Definition ptr_eq_pre_test_def:
  ptr_eq_pre_test (x:num) y = if ptr_eq x y then x else y + 1
End

val _ = check_precondition ptr_eq_pre_test_def
  “λ(x:num) (y:num). x ≠ y”;

(* assert_shape: translated to an Assert expression, with the proof
   obligation on the shape discharged from the refinement invariant *)
Definition assert_shape_test_def:
  assert_shape_test (xs:(mlstring # num) list) =
    LENGTH (assert_shape (ListA (TupleA [PrimA StrT; PrimA IntT])) xs)
End

val assert_shape_test_translation = cml_auto_trans assert_shape_test_def;
val _ = null (hyp assert_shape_test_translation) orelse
        failwith "assert_shape retained a hypothesis";
val _ = can (find_term (can (match_term “Assert e sa”)))
          (fetch "-" "assert_shape_test_v_def" |> concl |> rhs) orelse
        failwith "assert_shape was not translated to Assert";

(* ConsA uses the translator's constructor names and lookup_cons facts *)
Datatype:
  shape_test = ShapeTestA num | ShapeTestB mlstring num
End

Definition assert_cons_test_def:
  assert_cons_test (x:shape_test) =
    assert_shape (ConsA (Short «ShapeTestA»)) x
End

Definition assert_cons_list_test_def:
  assert_cons_list_test (ys:shape_test list) =
    LENGTH (assert_shape (ListA (ConsA (Short «ShapeTestB»))) ys)
End

fun check_assert_cons def name = let
  val th = cml_trans def
  val _ = null (hyp th) orelse
          failwith "assert_shape with ConsA retained a hypothesis"
  val _ = can (find_term (can (match_term “Assert e sa”)))
            (fetch "-" (name ^ "_v_def") |> concl |> rhs) orelse
          failwith "assert_shape with ConsA was not translated to Assert"
  in th end;

val _ = check_assert_cons assert_cons_test_def "assert_cons_test";
val _ = check_assert_cons assert_cons_list_test_def "assert_cons_list_test";

(* Conjunctions of pointer tests need no precondition when the branches
   agree under the whole guard *)
Definition ptr_eq_pair_fast_def:
  ptr_eq_pair_fast (xs:num list) ys x y =
    if ptr_eq xs ys ∧ ptr_eq (x + 1:num) (y + 1)
    then (xs,x + 1) else (ys,y + 1)
End

Definition ptr_eq_guard_fast_def:
  ptr_eq_guard_fast (xs:num list) ys ready =
    if ptr_eq xs ys ∧ ready then T else xs = ys ∧ ready
End

Definition ptr_eq_many_guard_fast_def:
  ptr_eq_many_guard_fast (xs:num list) ys (zs:num list) ws (n:num) m ready =
    if ptr_eq xs ys ∧ ptr_eq zs ws ∧ ptr_eq n m ∧ ready
    then (xs,zs,n) else (ys,ws,m)
End

(* Nested conjunctions in the guard *)
Definition ptr_eq_grouped_guard_fast_def:
  ptr_eq_grouped_guard_fast (x:num) y (z:num) w (n:num) m =
    if (ptr_eq x y ∧ ptr_eq z w) ∧ (n <= m ∧ m <= n)
    then T else x = y ∧ z = w ∧ (n <= m ∧ m <= n)
End

val _ = List.app (fn (def,ptr_count,and_count) => let
  val th = cml_trans def
  val name = def |> SPEC_ALL |> concl |> lhs |> strip_comb |> fst
                 |> dest_const |> fst
  val code = fetch "-" (name ^ "_v_def") |> concl |> rhs
  val pointers = find_terms (can (match_term “App PtrEq args”)) code
  val conjunctions =
    find_terms (can (match_term “Log Andalso left right”)) code
  in
    null (hyp th) orelse failwith (name ^ " retained a precondition");
    length pointers = ptr_count orelse
      failwith (name ^ " lost a source PtrEq operation");
    length conjunctions >= and_count orelse
      failwith (name ^ " lost short-circuit conjunctions");
    ()
  end)
  [(ptr_eq_pair_fast_def,2,1), (ptr_eq_guard_fast_def,1,1),
   (ptr_eq_many_guard_fast_def,3,3), (ptr_eq_grouped_guard_fast_def,2,3)];

(* Otherwise a precondition for the whole guard remains *)
Definition ptr_eq_conj_pre_test_def:
  ptr_eq_conj_pre_test (x:num) y (z:num) w ready =
    if ptr_eq x y ∧ ptr_eq z w ∧ ready then x else x + 1
End

val _ = check_precondition ptr_eq_conj_pre_test_def
  “λ(x:num) y (z:num) w ready. x = y ∧ z = w ⇒ ¬ready”;

end;
