(*
  Part of the correctness proof for data_to_word: assign for the equality
  tests that are specific to one type, i.e. strings, integers and 64-bit words
*)
Theory data_to_word_assign_eqProof
Libs
  preamble helperLib blastLib
Ancestors
  wordSem
  backend_common (* for word_add_carry *)
  data_to_word_memoryProof data_to_word_gcProof dataSem
  wordSem[qualified] data_to_word int_bitwise dataProps
  wordProps While set_sep
  semanticsProps alignment backendProps word_bignum wordLang
  word_bignumProof gc_shared word_gcFunctions word_simpProof wordConvs
  data_to_word_assign_commonProof

val assign_thm_goal = concl assign_goal;

(* Word-by-word comparison of two heap objects *)

Definition word_mems_eq_def:
  (word_mems_eq a1 a2 0 dm m = SOME T) ∧
  (word_mems_eq a1 a2 (SUC n) dm m =
     if a1 ∉ dm ∨ a2 ∉ dm then NONE else
       case (m a1, m a2) of
       | (Word (w1:'a word), Word w2) =>
           if w1 = w2 then
             word_mems_eq (a1 + bytes_in_word) (a2 + bytes_in_word) n dm m
           else SOME F
       | _ => NONE)
End

Theorem word_mems_eq_thm:
  ∀xs ys a1 a2 ff1 ff2.
    (word_list a1 (MAP Word xs) * ff1) (fun2set (m,dm)) ∧
    (word_list a2 (MAP Word ys) * ff2) (fun2set (m,dm)) ∧
    LENGTH xs = LENGTH ys ⇒
    word_mems_eq a1 a2 (LENGTH ys) dm m = SOME (xs = ys)
Proof
  Induct \\ Cases_on ‘ys’ \\ fs [word_mems_eq_def]
  \\ fs [word_list_def] \\ rpt strip_tac
  \\ SEP_R_TAC \\ fs []
  \\ IF_CASES_TAC \\ gvs []
  \\ first_x_assum irule \\ fs []
  \\ rename1 ‘one (a1,Word hd)’
  \\ conj_tac
  >- (qexists_tac ‘one (a1,Word hd) * ff1’ \\ fs [AC STAR_COMM STAR_ASSOC])
  \\ qexists_tac ‘one (a2,Word hd) * ff2’ \\ fs [AC STAR_COMM STAR_ASSOC]
QED

Theorem word_mems_eq_refl:
  ∀n a. word_mems_eq a a n dm m = SOME b ⇒ b
Proof
  Induct \\ rw [word_mems_eq_def] \\ gvs [AllCaseEqs()]
  \\ res_tac
QED

(* what the WordsEq stub computes: headers are compared first and then, since
   equal headers imply equal lengths, all of the words that follow *)
Definition heap_words_eq_def:
  heap_words_eq c st dm m (w1:'a word) w2 b ⇔
    ∃a1 a2 h1 h2.
      get_real_addr c st w1 = SOME a1 ∧ a1 ∈ dm ∧ m a1 = Word h1 ∧
      get_real_addr c st w2 = SOME a2 ∧ a2 ∈ dm ∧ m a2 = Word h2 ∧
      if h1 = h2 then
        word_mems_eq (a1 + bytes_in_word) (a2 + bytes_in_word)
          (w2n (decode_length c h1)) dm m = SOME b
      else ¬b
End

Theorem heap_words_eq_refl:
  heap_words_eq c st dm m w w b ⇒ b
Proof
  rw [heap_words_eq_def] \\ gvs []
  \\ imp_res_tac word_mems_eq_refl
QED

Theorem memory_rel_String_words[local]:
  memory_rel c be ts refs sp st m dm ((RefPtr bl p,v)::vars) ∧
  lookup p refs = SOME (ByteArray T bs) ∧ good_dimindex (:'a) ⇒
  ∃(w:'a word) a ff.
    v = Word w ∧ get_real_addr c st w = SOME a ∧ a ∈ dm ∧
    m a = Word (n2w (make_byte_header c T (LENGTH bs))) ∧
    LENGTH bs + 2 ** shift (dimindex (:'a)) <
      2 ** (c.len_size + shift (dimindex (:'a))) ∧
    (word_list (a + bytes_in_word)
       (MAP Word (write_bytes bs
         (REPLICATE (byte_len (dimindex (:'a)) (LENGTH bs)) 0w) be)) * ff)
      (fun2set (m,dm))
Proof
  strip_tac
  \\ drule_all memory_rel_ByteArray_IMP \\ strip_tac
  \\ gvs [memory_rel_def,word_ml_inv_def,abs_ml_inv_def,
          bc_stack_ref_inv_def,v_inv_def]
  \\ ‘reachable_refs (RefPtr bl p::MAP FST vars) refs p’ by
    (fs [reachable_refs_def]
     \\ qexists_tac ‘RefPtr bl p’ \\ fs [get_refs_def])
  \\ first_x_assum drule
  \\ simp [bc_ref_inv_def]
  \\ Cases_on ‘FLOOKUP f p’ \\ fs [Bytes_def]
  \\ strip_tac
  \\ imp_res_tac heap_lookup_SPLIT
  \\ gvs [heap_in_memory_store_def,word_heap_APPEND,
          word_heap_def,word_el_def,word_payload_def,word_list_def]
  \\ full_simp_tac (std_ss++sep_cond_ss) [cond_STAR]
  \\ qpat_x_assum ‘word_addr c (Pointer _ _) = Word w’ mp_tac
  \\ simp [word_addr_def] \\ strip_tac
  \\ drule_all get_real_addr_get_addr
  \\ disch_then (qspec_then ‘Word 0w’ assume_tac)
  \\ gvs [FLOOKUP_DEF]
  \\ ‘byte_len (dimindex (:α)) (LENGTH bs) =
      LENGTH bs DIV (dimindex (:α) DIV 8) + 1’ by
    gvs [byte_len_def, good_dimindex_def]
  \\ qmatch_asmsub_abbrev_tac
       ‘(A1 * A2 * word_list _ (MAP Word (write_bytes bs _ be)) * A3 * A4)
          (fun2set (m,dm))’
  \\ qexists_tac ‘A1 * A2 * A3 * A4’
  \\ fs [AC STAR_COMM STAR_ASSOC]
  \\ rw [backend_commonTheory.word_shift_def] \\ gvs []
QED

Theorem byte_len_lt[local]:
  good_dimindex (:'a) ∧
  n + 2 ** shift (dimindex (:'a)) < 2 ** (len + shift (dimindex (:'a))) ⇒
  byte_len (dimindex (:'a)) n < 2 ** len
Proof
  rw [good_dimindex_def] \\ gvs [byte_len_def, word_shift_def, EXP_ADD]
  \\ qabbrev_tac ‘k = 2 ** len’
  \\ simp [DIV_LT_X, DECIDE “x + 1 < k ⇔ x < k - 1:num”]
QED

Theorem memory_rel_String_heap_words_eq:
  memory_rel c be ts refs sp st m dm
    ((RefPtr bl1 p1,v1)::(RefPtr bl2 p2,v2)::vars) ∧
  lookup p1 refs = SOME (ByteArray T bs1) ∧
  lookup p2 refs = SOME (ByteArray T bs2) ∧ good_dimindex (:'a) ⇒
  ∃(w1:'a word) w2.
    v1 = Word w1 ∧ v2 = Word w2 ∧ heap_words_eq c st dm m w1 w2 (bs1 = bs2)
Proof
  strip_tac
  \\ ‘c.len_size + 9 < dimindex (:'a) ∧
      arch_width_bits c.arch_width = dimindex (:'a)’ by
    fs [memory_rel_def, heap_in_memory_store_def]
  \\ drule memory_rel_tl \\ strip_tac
  \\ qpat_x_assum ‘memory_rel _ _ _ _ _ _ _ _ ((RefPtr bl1 p1,v1)::_)’
       (mp_tac o Q.INST [‘bs’ |-> ‘bs1’] o
        MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] memory_rel_String_words))
  \\ asm_rewrite_tac []
  \\ disch_then (qx_choosel_then [‘w1’,‘a1’,‘ff1’] strip_assume_tac)
  \\ qpat_x_assum ‘memory_rel _ _ _ _ _ _ _ _ ((RefPtr bl2 p2,v2)::_)’
       (mp_tac o Q.INST [‘bs’ |-> ‘bs2’] o
        MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] memory_rel_String_words))
  \\ asm_rewrite_tac []
  \\ disch_then (qx_choosel_then [‘w2’,‘a2’,‘ff2’] strip_assume_tac)
  \\ ‘(n2w (make_byte_header c T (LENGTH bs1)):'a word) =
      n2w (make_byte_header c T (LENGTH bs2)) ⇔ LENGTH bs1 = LENGTH bs2’ by
    (irule make_byte_header_word_eq
     \\ imp_res_tac byte_len_lt
     \\ ‘2 ** c.len_size ≤ 2 ** (dimindex (:'a) − 4)’ by simp []
     \\ simp [])
  \\ simp [heap_words_eq_def]
  \\ reverse IF_CASES_TAC >- (strip_tac \\ gvs [])
  \\ mp_tac (Q.INST [‘len’ |-> ‘LENGTH (bs2:word8 list)’, ‘fl’ |-> ‘T’]
               decode_length_make_byte_header)
  \\ asm_rewrite_tac []
  \\ impl_tac >- simp []
  \\ strip_tac
  \\ asm_rewrite_tac []
  \\ gvs []
  \\ qspecl_then [‘write_bytes bs1 (REPLICATE (byte_len (dimindex (:'a)) (LENGTH bs2)) 0w) be’,
                  ‘write_bytes bs2 (REPLICATE (byte_len (dimindex (:'a)) (LENGTH bs2)) 0w) be’,
                  ‘a1 + bytes_in_word’, ‘a2 + bytes_in_word’, ‘ff1’, ‘ff2’]
                 mp_tac word_mems_eq_thm
  \\ simp [LENGTH_write_bytes]
  \\ disch_then kall_tac
  \\ irule write_bytes_inj
  \\ simp []
QED


Theorem memory_rel_Number_heap_words_eq:
  memory_rel c be ts refs sp st m dm ((Number i,v1)::(Number j,v2)::vars) ∧
  good_dimindex (:'a) ⇒
  ∃(w1:'a word) w2.
    v1 = Word w1 ∧ v2 = Word w2 ∧
    if word_bit 0 w1 ∧ word_bit 0 w2 then
      heap_words_eq c st dm m w1 w2 (i = j)
    else (w1 = w2 ⇔ i = j)
Proof
  strip_tac
  \\ drule memory_rel_tl \\ strip_tac
  \\ ‘∃w1. v1 = Word w1 ∧ (w1 ' 0 ⇔ ¬small_int (dimindex (:'a)) i)’ by
    (irule memory_rel_any_Number_IMP \\ metis_tac [])
  \\ ‘∃w2. v2 = Word w2 ∧ (w2 ' 0 ⇔ ¬small_int (dimindex (:'a)) j)’ by
    (irule memory_rel_any_Number_IMP \\ metis_tac [])
  \\ gvs [wordsTheory.word_bit_def]
  \\ IF_CASES_TAC
  >- (
    fs []
    \\ qpat_x_assum ‘memory_rel _ _ _ _ _ _ _ _ ((Number i,_)::_)’ assume_tac
    \\ drule memory_rel_Number_bignum_header \\ simp [] \\ strip_tac
    \\ drule memory_rel_Number_bignum_IMP_ALT \\ simp [] \\ strip_tac
    \\ gvs []
    \\ rename1 ‘get_real_addr c st w1 = SOME a1’
    \\ rename1 ‘(word_list (a1 + bytes_in_word) _ * ff1) _’
    \\ qpat_x_assum ‘memory_rel _ _ _ _ _ _ _ _ ((Number j,_)::_)’ assume_tac
    \\ drule memory_rel_Number_bignum_header \\ simp [] \\ strip_tac
    \\ drule memory_rel_Number_bignum_IMP_ALT \\ simp [] \\ strip_tac
    \\ gvs []
    \\ rename1 ‘get_real_addr c st w2 = SOME a2’
    \\ rename1 ‘(word_list (a2 + bytes_in_word) _ * ff2) _’
    \\ simp [heap_words_eq_def, Excl "n2w_11"]
    \\ reverse IF_CASES_TAC >- (strip_tac \\ gvs [])
    \\ qmatch_asmsub_abbrev_tac ‘word_bit 4 hi ⇔ i < 0’
    \\ qmatch_asmsub_abbrev_tac ‘word_bit 4 hj ⇔ j < 0’
    \\ ‘(i < 0 ⇔ j < 0) ∧
        LENGTH (n2mw (Num (ABS i)) : 'a word list) =
        LENGTH (n2mw (Num (ABS j)) : 'a word list)’ by
      gvs []
    \\ qspecl_then [‘n2mw (Num (ABS i)) : 'a word list’,
                    ‘n2mw (Num (ABS j)) : 'a word list’,
                    ‘a1 + bytes_in_word’, ‘a2 + bytes_in_word’, ‘ff1’, ‘ff2’]
                   mp_tac word_mems_eq_thm
    \\ simp [multiwordTheory.n2mw_11]
    \\ disch_then kall_tac
    \\ qpat_x_assum ‘i < 0 ⇔ j < 0’ mp_tac
    \\ rpt (pop_assum kall_tac)
    \\ intLib.COOPER_TAC)
  \\ Cases_on ‘small_int (dimindex (:'a)) i ∧ small_int (dimindex (:'a)) j’
  >- (
    fs [] \\ imp_res_tac memory_rel_Number_IMP \\ gvs []
    \\ ‘w2i (Smallnum i : 'a word) = 2 * i ∧
        w2i (Smallnum j : 'a word) = 2 * j’ by simp [small_int_w2i_Smallnum]
    \\ eq_tac \\ rw []
    \\ qpat_x_assum ‘Smallnum _ = Smallnum _’
         (mp_tac o AP_TERM “w2i : 'a word -> int”)
    \\ asm_rewrite_tac [] \\ intLib.COOPER_TAC)
  \\ eq_tac \\ rw [] \\ gvs []
QED


(* The stubs *)

Theorem evaluate_WordsEqLoop:
  ∀n a1 a2 l1 l2 (t1:('a,'c,'ffi) wordSem$state).
    word_mems_eq a1 a2 n t1.mdomain t1.memory = SOME b ∧
    n ≤ t1.clock ∧ n < dimword (:'a) ∧ good_dimindex (:'a) ∧
    arch_width_bits c.arch_width = dimindex (:'a) ∧
    (∃md. lookup WordsEqLoop_location t1.code = SOME (4,WordsEqLoop_code c,md)) ∧
    get_var 0 t1 = SOME (Loc l1 l2) ∧
    get_var 2 t1 = SOME (Word a1) ∧
    get_var 4 t1 = SOME (Word a2) ∧
    get_var 6 t1 = SOME (Word (n2w n)) ⇒
    ∃ck smx.
      evaluate (WordsEqLoop_code c,t1) =
        (SOME (Result (Loc l1 l2) [Word (if b then 2w else 0w)]),
         t1 with <| clock := ck; stack_max := smx;
                    locals := LN; locals_size := SOME 0 |>) ∧
      option_le smx
        (OPTION_MAP2 MAX t1.stack_max
          (OPTION_MAP2 $+ (stack_size t1.stack)
            (lookup WordsEqLoop_location t1.stack_size)))
Proof
  Induct
  >- (
    rewrite_tac [WordsEqLoop_code_def]
    \\ rpt gen_tac
    \\ simp [Once word_mems_eq_def]
    \\ strip_tac \\ gvs [eq_eval,wordSemTheory.flush_state_def]
    \\ qexistsl [‘t1.clock’,‘t1.stack_max’]
    \\ simp [wordSemTheory.state_component_equality,option_le_max_right,
             integer_wordTheory.i2w_def])
  \\ pop_assum (assume_named_tac "loop_ih")
  \\ rpt gen_tac
  \\ simp [Once word_mems_eq_def, AllCaseEqs()]
  \\ rpt strip_tac
  \\ ‘(n2w (SUC n):'a word) ≠ 0w’ by simp [n2w_11]
  \\ ‘t1.clock ≠ 0’ by decide_tac
  \\ ‘(i2w (&arch_bytes c.arch_width):'a word) = bytes_in_word’ by
    gvs [integer_wordTheory.i2w_pos, arch_size, bytes_in_word_def,
         good_dimindex_def]
  \\ once_rewrite_tac [WordsEqLoop_code_def]
  \\ fs [list_Seq_def,wordSemTheory.evaluate_def,wordSemTheory.word_exp_def,
         wordSemTheory.get_var_def,wordSemTheory.set_var_def,lookup_insert,
         wordSemTheory.mem_load_def,wordSemTheory.get_var_imm_def,
         wordSemTheory.word_cmp_def,wordSemTheory.flush_state_def,
         wordSemTheory.get_vars_def,wordSemTheory.the_words_def,
         wordSemTheory.word_op_def,wordSemTheory.find_code_def,
         wordSemTheory.bad_dest_args_def,wordSemTheory.add_ret_loc_def,
         wordSemTheory.call_env_def,wordSemTheory.dec_clock_def,fromList2_def,
         integer_wordTheory.i2w_pos,integer_wordTheory.i2w_0]
  >~ [‘evaluate (WordsEqLoop_code _,_)’]
  >- (
    ‘(n2w (SUC n):'a word) + -1w = n2w n’ by simp [ADD1, GSYM word_add_n2w]
    \\ qmatch_goalsub_abbrev_tac ‘evaluate (WordsEqLoop_code c,next_state)’
    \\ LABEL_ASSUM "loop_ih" (qspecl_then
         [‘a1 + bytes_in_word’,‘a2 + bytes_in_word’,‘l1’,‘l2’,‘next_state’] mp_tac)
    \\ impl_tac
    >- simp [Abbr ‘next_state’,wordSemTheory.get_var_def,lookup_insert]
    \\ disch_then (qx_choosel_then [‘ck’,‘smx’] strip_assume_tac)
    \\ qexistsl [‘ck’,‘smx’]
    \\ fs [Abbr ‘next_state’,wordSemTheory.state_component_equality])
  \\ qexistsl [‘t1.clock’,‘t1.stack_max’]
  \\ simp [wordSemTheory.state_component_equality,option_le_max_right]
QED

Theorem evaluate_WordsEq:
  heap_words_eq c t1.store t1.mdomain t1.memory w1 w2 b ∧
  dimword (:'a) ≤ t1.clock ∧ good_dimindex (:'a) ∧
  arch_width_bits c.arch_width = dimindex (:'a) ∧
  shift_length c < dimindex (:'a) ∧
  c.len_size ≠ 0 ∧ c.len_size < dimindex (:'a) ∧
  (∃md. lookup WordsEqLoop_location t1.code = SOME (4,WordsEqLoop_code c,md)) ∧
  get_var 0 t1 = SOME (Loc l1 l2) ∧
  get_var 2 t1 = SOME (Word (w1:'a word)) ∧
  get_var 4 t1 = SOME (Word w2) ⇒
  ∃ck smx.
    evaluate (WordsEq_code c,t1:('a,'c,'ffi) wordSem$state) =
      (SOME (Result (Loc l1 l2) [Word (if b then 2w else 0w)]),
       t1 with <| clock := ck; stack_max := smx;
                  locals := LN; locals_size := SOME 0 |>) ∧
    option_le smx
      (OPTION_MAP2 MAX t1.stack_max
        (OPTION_MAP2 $+ (stack_size t1.stack)
          (lookup WordsEqLoop_location t1.stack_size)))
Proof
  rewrite_tac [heap_words_eq_def] \\ strip_tac
  \\ ‘word_exp t1 (real_addr c 2) = SOME (Word a1)’ by
    (irule get_real_addr_lemma \\ fs [])
  \\ ‘word_exp (t1 with locals := insert 2 (Word a1) t1.locals)
        (real_addr c 4) = SOME (Word a2)’ by
    (irule get_real_addr_lemma \\ fs [wordSemTheory.get_var_def, lookup_insert]
     \\ fs [wordSemTheory.get_var_def])
  \\ ‘t1.clock ≠ 0’ by (assume_tac ZERO_LT_dimword \\ decide_tac)
  \\ ‘(i2w (&arch_bytes c.arch_width):'a word) = bytes_in_word’ by
    gvs [integer_wordTheory.i2w_pos, arch_size, bytes_in_word_def,
         good_dimindex_def]
  \\ simp [WordsEq_code_def]
  \\ fs [list_Seq_def,wordSemTheory.evaluate_def,wordSemTheory.word_exp_def,
         wordSemTheory.get_var_def,wordSemTheory.set_var_def,lookup_insert,
         wordSemTheory.mem_load_def,wordSemTheory.get_var_imm_def,
         wordSemTheory.word_cmp_def,wordSemTheory.flush_state_def,
         wordSemTheory.get_vars_def,wordSemTheory.the_words_def,
         wordSemTheory.word_op_def,wordSemTheory.find_code_def,
         wordSemTheory.bad_dest_args_def,wordSemTheory.add_ret_loc_def,
         wordSemTheory.call_env_def,wordSemTheory.dec_clock_def,fromList2_def,
         integer_wordTheory.i2w_pos,integer_wordTheory.i2w_0]
  \\ reverse (Cases_on ‘h1 = h2’) \\ fs []
  >- (
    qexistsl [‘t1.clock’,‘t1.stack_max’]
    \\ simp [wordSemTheory.state_component_equality,option_le_max_right])
  \\ ‘(dimindex (:'a) − c.len_size) MOD dimword (:'a) =
      dimindex (:'a) − c.len_size’ by
    (irule LESS_MOD \\ irule LESS_EQ_LESS_TRANS
     \\ qexists_tac ‘dimindex (:'a)’ \\ simp [dimindex_lt_dimword])
  \\ fs [lookup_insert, wordSemTheory.word_sh_def, GSYM decode_length_def]
  \\ qmatch_goalsub_abbrev_tac ‘evaluate (WordsEqLoop_code c,next_state)’
  \\ qspecl_then [‘w2n (decode_length c h2)’,‘a1 + bytes_in_word’,
                  ‘a2 + bytes_in_word’,‘l1’,‘l2’,‘next_state’]
                 mp_tac evaluate_WordsEqLoop
  \\ impl_tac
  >- (
    simp [Abbr ‘next_state’,wordSemTheory.get_var_def,lookup_insert]
    \\ assume_tac (Q.ISPEC ‘decode_length c h2 : 'a word’ w2n_lt)
    \\ decide_tac)
  \\ disch_then (qx_choosel_then [‘ck’,‘smx’] strip_assume_tac)
  \\ qexistsl [‘ck’,‘smx’]
  \\ fs [Abbr ‘next_state’,wordSemTheory.state_component_equality]
QED

(* Calling the WordsEq stub from assign *)

Theorem evaluate_WordsEq_call:
  state_rel c l1 l2 x (t:('a,'c,'ffi) wordSem$state) NONE locs ∧
  state_rel c l1 l2 x (t with locals := y) NONE locs ∧
  cut_env (adjust_sets kept_names) t.locals = SOME y ∧
  get_var (adjust_var a1) t = SOME (Word w1) ∧
  get_var (adjust_var a2) t = SOME (Word w2) ∧
  heap_words_eq c t.store t.mdomain t.memory w1 w2 b ∧ t.termdep ≠ 0 ⇒
  ∃r.
    evaluate (MustTerminate
                (Call (SOME ([adjust_var dest],
                             adjust_sets (get_names (SOME kept_names)),Skip,secn,l))
                   (SOME WordsEq_location) [adjust_var a1; adjust_var a2] NONE),t) =
      (NONE,r) ∧
    ∀sfs. state_rel c l1 l2
      (set_var dest (Boolv b)
         (x with <| stack_max :=
            OPTION_MAP2 MAX x.stack_max
              (OPTION_MAP2 $+
                 (OPTION_MAP2 MAX (lookup WordsEq_location x.stack_frame_sizes)
                    (lookup WordsEqLoop_location x.stack_frame_sizes))
                 (OPTION_MAP2 $+ (size_of_stack x.stack) x.locals_size));
            safe_for_space := sfs |>)) r NONE locs
Proof
  strip_tac
  \\ ‘(∃md. lookup WordsEq_location t.code = SOME (3,WordsEq_code c,md)) ∧
      (∃md. lookup WordsEqLoop_location t.code = SOME (4,WordsEqLoop_code c,md))’ by
    fs [data_to_word_gcProofTheory.state_rel_def,
        data_to_word_gcProofTheory.code_rel_def,stubs_md_def,stubs_def,
        MAP_MAP_o,o_DEF]
  \\ fs [get_names_def]
  \\ simp [wordSemTheory.evaluate_def,wordSemTheory.get_vars_def,
           wordSemTheory.bad_dest_args_def,wordSemTheory.find_code_def,
           wordSemTheory.add_ret_loc_def]
  \\ fs [cut_envs_adjust_sets_ODD,domain_adjust_sets]
  \\ drule cut_env_IMP_cut_envs \\ strip_tac \\ gvs []
  \\ qpat_abbrev_tac ‘t1 = wordSem$call_env _ _ _’
  \\ ‘good_dimindex (:'a) ∧ shift_length c < dimindex (:'a) ∧
      arch_width_bits c.arch_width = dimindex (:'a) ∧
      c.len_size ≠ 0 ∧ c.len_size < dimindex (:'a)’ by
    fs [state_rel_thm,memory_rel_def,heap_in_memory_store_def]
  \\ mp_tac (Q.INST [‘l1’ |-> ‘secn’, ‘l2’ |-> ‘l’] evaluate_WordsEq)
  \\ impl_tac
  >- (
    unabbrev_all_tac
    \\ fs [wordSemTheory.call_env_def,wordSemTheory.push_env_def,
           wordSemTheory.dec_clock_def,fromList2_def,lookup_insert,
           wordSemTheory.get_var_def]
    \\ rewrite_tac [wordSemTheory.MustTerminate_limit_def]
    \\ ‘dimword (:α) < 2 * dimword (:α) ∧ 10 < dimword (:α)’ by
      gvs [good_dimindex_def,dimword_def]
    \\ decide_tac)
  \\ strip_tac \\ simp []
  \\ ‘∃t2. pop_env (t1 with <|stack_max := smx; clock := ck|>) = SOME t2 ∧
         domain t2.locals = domain y1 ∪ domain y2’ by
    (unabbrev_all_tac
     \\ fs [wordSemTheory.call_env_def,wordSemTheory.push_env_def,
            wordSemTheory.pop_env_def] \\ pairarg_tac
     \\ fs [domain_union,domain_fromAList_toAList]
     \\ imp_res_tac env_to_list_lookup_equiv
     \\ fs [domain_lookup,EXTENSION,lookup_fromAList, AC DISJ_COMM DISJ_ASSOC])
  \\ fs [wordSemTheory.set_vars_def,alist_insert_def]
  \\ fs [wordSemTheory.pop_env_def,wordSemTheory.call_env_def,
         wordSemTheory.push_env_def,wordSemTheory.dec_clock_def]
  \\ pairarg_tac \\ fs [] \\ rveq \\ fs []
  \\ gvs [Abbr ‘t1’]
  \\ ‘union (fromAList l') (fromAList (toAList y1)) = union y2 y1’ by
    (match_mp_tac (METIS_PROVE [] “f1 = f2 ∧ x1 = x2 ⇒ h f1 x1 = h f2 x2”)
     \\ imp_res_tac cut_envs_wf
     \\ DEP_REWRITE_TAC [spt_eq_thm]
     \\ drule env_to_list_lookup_equiv
     \\ simp [wf_fromAList,lookup_fromAList,ALOOKUP_toAList])
  \\ full_simp_tac std_ss [inter_insert_ODD_adjust_set]
  \\ gvs [state_rel_thm,dataSemTheory.set_var_def,lookup_insert,adjust_var_11]
  \\ rpt conj_tac
  >- (rw [] \\ fs [])
  >- (
    imp_res_tac evaluate_stack_max_le \\ fs [option_le_max]
    \\ irule option_le_trans \\ qexists_tac ‘t.stack_max’ \\ fs [])
  >- (
    qpat_x_assum ‘option_le smx _’
      (fn th => irule (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO]
                                  option_le_trans) th))
    \\ ‘stack_size t.stack = size_of_stack x.stack’ by
      (irule stack_rel_IMP_size_of_stack \\ first_assum (irule_at Any))
    \\ asm_rewrite_tac [stack_size_eq2,wordSemTheory.stack_size_frame_def,
                        option_le_max]
    \\ qpat_x_assum ‘option_le t.stack_max x.stack_max’ mp_tac
    \\ rpt (pop_assum kall_tac)
    \\ Cases_on ‘t.stack_max’ \\ Cases_on ‘x.stack_max’
    \\ Cases_on ‘x.locals_size’ \\ Cases_on ‘size_of_stack x.stack’
    \\ Cases_on ‘lookup WordsEq_location x.stack_frame_sizes’
    \\ Cases_on ‘lookup WordsEqLoop_location x.stack_frame_sizes’
    \\ simp [MAX_DEF])
  \\ full_simp_tac std_ss [GSYM APPEND_ASSOC]
  \\ match_mp_tac memory_rel_insert \\ fs [inter_insert_ODD_adjust_set_alt]
  \\ irule memory_rel_Boolv \\ simp []
QED

(* The assign theorems *)

val _ = augment_srw_ss [rewrites [CONJUNCT2 data_to_wordTheory.arch_size]];

val _ = temp_delsimps ["NORMEQ_CONV"]
val _ = temp_delsimps ["lift_disj_eq", "lift_imp_disj"]
val _ = temp_delsimps ["DIV_NUMERAL_THM"]
val _ = temp_delsimps ["fromAList_def", "domain_union",
                       "domain_inter", "domain_difference",
                       "domain_map", "sptree.map_def", "sptree.lookup_rwts",
                       "sptree.insert_notEmpty", "sptree.isEmpty_union"]
val _ = diminish_srw_ss ["ABBREV"]

val _ = numLib.prefer_num ();

fun drule0 th =
  first_assum(mp_tac o MATCH_MP (ONCE_REWRITE_RULE[GSYM AND_IMP_INTRO] th))

val _ = hide "next";
val _ = hide "el";
Overload lookup[local] = “sptree$lookup”;

val assign_def =
  data_to_wordTheory.assign_def
  |> REWRITE_RULE [arg1_def, arg2_def, arg3_def, arg4_def, all_assign_defs];

val clean_tac = rpt var_eq_tac \\ rpt (qpat_x_assum `T` kall_tac);
fun rpt_drule0 th = drule0 (th |> GEN_ALL) \\ rpt (disch_then drule0 \\ fs []);

val state_rel_def = data_to_word_gcProofTheory.state_rel_def;
val do_app = LIST_CONJ [do_app_def,do_app_aux_def,do_space_def,
  data_spaceTheory.op_space_req_def,
  dataLangTheory.op_space_reset_def,
  do_stack_def,stack_consumed_def];

Theorem str_test_Equal_bytes[local]:
  str_test Equal (implode (MAP (CHR ∘ w2n) (ws1:word8 list)))
    (implode (MAP (CHR ∘ w2n) ws2)) ⇔ ws1 = ws2
Proof
  simp [backendPropsTheory.str_test_def, mlstringTheory.mlstring_11]
  \\ qid_spec_tac ‘ws2’ \\ Induct_on ‘ws1’ \\ Cases_on ‘ws2’ \\ simp []
  \\ rpt strip_tac
  \\ ‘w2n h < 256 ∧ w2n h' < 256’ by
    (assume_tac (INST_TYPE [alpha |-> “:8”] w2n_lt)
     \\ fs [])
  \\ simp [CHR_11]
QED

Theorem state_rel_set_var_Boolv[local]:
  state_rel c l1 l2 x (t with locals := ls) NONE locs ∧
  option_le x.stack_max sm ⇒
  state_rel c l1 l2
    (set_var dest (Boolv b) (x with <| stack_max := sm; safe_for_space := sfs |>))
    (t with locals := insert (adjust_var dest) (Word (if b then 2w else 0w))
                        ls) NONE locs
Proof
  simp [state_rel_thm, dataSemTheory.set_var_def, lookup_insert, adjust_var_11]
  \\ strip_tac
  \\ rpt conj_tac
  >- (rw [] \\ fs [])
  >- fs []
  >- metis_tac [option_le_trans]
  \\ full_simp_tac std_ss [GSYM APPEND_ASSOC]
  \\ match_mp_tac memory_rel_insert \\ fs [inter_insert_ODD_adjust_set_alt]
  \\ irule memory_rel_Boolv \\ simp []
QED

Theorem assign_StringEq:
  op = MemOp (StringCmp Equal) ==> ^assign_thm_goal
Proof
  rpt strip_tac \\ drule0 (evaluate_GiveUp |> GEN_ALL) \\ rw [] \\ fs []
  \\ `t.termdep <> 0` by fs[]
  \\ ‘names_opt ≠ NONE’ by
    (qpat_x_assum ‘op_requires_names _ ⇎ _’ mp_tac
     \\ simp [dataLangTheory.op_requires_names_def])
  \\ gvs [GSYM IS_SOME_EQ_NOT_NONE,IS_SOME_EXISTS]
  \\ rename [‘cut_state_opt (SOME kept_names) s’]
  \\ drule_all state_rel_cut_state_opt_SOME \\ strip_tac
  \\ fs [do_app,dataSemTheory.allowed_op_def] \\ clean_tac
  \\ imp_res_tac get_vars_IMP_LENGTH
  \\ gvs [AllCaseEqs()]
  \\ gvs [LENGTH_EQ_NUM_compute]
  \\ qmatch_asmsub_rename_tac
       ‘get_vars [a1; a2] s.locals = SOME [RefPtr b1 p1; RefPtr b2 p2]’
  \\ qmatch_asmsub_rename_tac
       ‘get_vars [adjust_var a1; adjust_var a2] t = SOME [v1; v2]’
  \\ ‘x.refs = s.refs’ by
    (imp_res_tac cut_state_opt_SOME_eq \\ asm_rewrite_tac [] \\ simp [])
  \\ fs []
  \\ qpat_x_assum ‘state_rel c l1 l2 s t NONE locs’
       (assume_tac o REWRITE_RULE [state_rel_thm])
  \\ full_simp_tac std_ss [APPEND, GSYM APPEND_ASSOC]
  \\ rpt_drule0 memory_rel_get_vars_IMP \\ strip_tac
  \\ ‘good_dimindex (:'a)’ by fs [state_rel_thm]
  \\ drule_all memory_rel_String_heap_words_eq \\ strip_tac
  \\ gvs []
  \\ fs [wordSemTheory.get_vars_def, AllCaseEqs()]
  \\ simp [assign_def, str_test_Equal_bytes]
  \\ simp [Once wordSemTheory.evaluate_def, wordSemTheory.get_var_imm_def,
           asmTheory.word_cmp_def]
  \\ IF_CASES_TAC
  >- (
    gvs [] \\ imp_res_tac heap_words_eq_refl \\ gvs []
    \\ simp [wordSemTheory.evaluate_def, wordSemTheory.word_exp_def,
             wordSemTheory.set_var_def, integer_wordTheory.i2w_pos]
    \\ irule (Q.INST [‘b’ |-> ‘T’] state_rel_set_var_Boolv |> SIMP_RULE std_ss [])
    \\ simp [option_le_max_right])
  \\ mp_tac (Q.INST [‘b’ |-> ‘(ws1:word8 list) = ws2’, ‘secn’ |-> ‘n’]
            evaluate_WordsEq_call)
  \\ impl_tac >- simp []
  \\ strip_tac \\ simp []
QED

Theorem assign_IntEq:
  op = IntOp IntEq ==> ^assign_thm_goal
Proof
  rpt strip_tac \\ drule0 (evaluate_GiveUp |> GEN_ALL) \\ rw [] \\ fs []
  \\ `t.termdep <> 0` by fs[]
  \\ ‘names_opt ≠ NONE’ by
    (qpat_x_assum ‘op_requires_names _ ⇎ _’ mp_tac
     \\ simp [dataLangTheory.op_requires_names_def])
  \\ gvs [GSYM IS_SOME_EQ_NOT_NONE,IS_SOME_EXISTS]
  \\ rename [‘cut_state_opt (SOME kept_names) s’]
  \\ drule_all state_rel_cut_state_opt_SOME \\ strip_tac
  \\ fs [do_app,dataSemTheory.allowed_op_def,oneline do_int_app_def] \\ clean_tac
  \\ imp_res_tac get_vars_IMP_LENGTH
  \\ gvs [AllCaseEqs()]
  \\ gvs [LENGTH_EQ_NUM_compute]
  \\ qmatch_asmsub_rename_tac
       ‘get_vars [a1; a2] s.locals = SOME [Number i1; Number i2]’
  \\ qmatch_asmsub_rename_tac
       ‘get_vars [adjust_var a1; adjust_var a2] t = SOME [v1; v2]’
  \\ qpat_x_assum ‘state_rel c l1 l2 s t NONE locs’
       (assume_tac o REWRITE_RULE [state_rel_thm])
  \\ full_simp_tac std_ss [APPEND, GSYM APPEND_ASSOC]
  \\ rpt_drule0 memory_rel_get_vars_IMP \\ strip_tac
  \\ ‘good_dimindex (:'a)’ by fs [state_rel_thm]
  \\ drule_all memory_rel_Number_heap_words_eq \\ strip_tac
  \\ gvs []
  \\ fs [wordSemTheory.get_vars_def, AllCaseEqs()]
  \\ simp [assign_def]
  \\ simp [Once wordSemTheory.evaluate_def, wordSemTheory.get_var_imm_def,
           asmTheory.word_cmp_def]
  \\ IF_CASES_TAC
  >- (
    ‘i1 = i2’ by (gvs [] \\ Cases_on ‘word_bit 0 w1’ \\ gvs []
                  \\ imp_res_tac heap_words_eq_refl)
    \\ gvs []
    \\ simp [wordSemTheory.evaluate_def, wordSemTheory.word_exp_def,
             wordSemTheory.set_var_def, integer_wordTheory.i2w_pos]
    \\ irule (Q.INST [‘b’ |-> ‘T’] state_rel_set_var_Boolv |> SIMP_RULE std_ss [])
    \\ simp [option_le_max_right])
  \\ simp [Once wordSemTheory.evaluate_def, wordSemTheory.get_var_imm_def,
           integer_wordTheory.i2w_pos, word_cmp_Test_1]
  \\ IF_CASES_TAC
  >- (
    gvs [wordSemTheory.evaluate_def, wordSemTheory.word_exp_def,
         wordSemTheory.set_var_def, integer_wordTheory.i2w_pos]
    \\ irule (Q.INST [‘b’ |-> ‘F’] state_rel_set_var_Boolv |> SIMP_RULE std_ss [])
    \\ simp [option_le_max_right])
  \\ simp [Once wordSemTheory.evaluate_def, wordSemTheory.get_var_imm_def,
           integer_wordTheory.i2w_pos, word_cmp_Test_1]
  \\ IF_CASES_TAC
  >- (
    gvs [wordSemTheory.evaluate_def, wordSemTheory.word_exp_def,
         wordSemTheory.set_var_def, integer_wordTheory.i2w_pos]
    \\ irule (Q.INST [‘b’ |-> ‘F’] state_rel_set_var_Boolv |> SIMP_RULE std_ss [])
    \\ simp [option_le_max_right])
  \\ gvs []
  \\ mp_tac (Q.INST [‘b’ |-> ‘(i1:int) = i2’, ‘secn’ |-> ‘n’]
            evaluate_WordsEq_call)
  \\ impl_tac >- simp []
  \\ strip_tac \\ simp []
QED

Theorem word64_extract_11[local]:
  ∀w1 w2.
  (dimindex (:'a) = 64 ⇒
   (((63 >< 0) (w1:word64) :'a word) = (63 >< 0) w2 ⇔ w1 = w2)) ∧
  (dimindex (:'a) = 32 ⇒
   (((63 >< 32) (w1:word64) :'a word) = (63 >< 32) w2 ∧
    ((31 >< 0) w1 :'a word) = (31 >< 0) w2 ⇔ w1 = w2))
Proof
  rw [] \\ eq_tac \\ rw []
  \\ fs [fcpTheory.CART_EQ, word_extract_def, w2w, word_bits_def]
  \\ rpt strip_tac
  >- (first_x_assum (qspec_then ‘i’ mp_tac) \\ simp [fcpTheory.FCP_BETA])
  \\ Cases_on ‘i < 32’
  >- (qpat_x_assum ‘∀i. _ ⇒ (_ ∧ (FCP i'. (_ ∧ _) ∧ _) ' i ⇔ _)’
        (qspec_then ‘i’ mp_tac) \\ simp [fcpTheory.FCP_BETA])
  \\ qpat_x_assum ‘∀i. _ ⇒ (_ ∧ (FCP i'. i' + 32 ≤ 63 ∧ _) ' i ⇔ _)’
       (qspec_then ‘i - 32’ mp_tac)
  \\ simp [fcpTheory.FCP_BETA]
QED

Theorem state_rel_insert_ODD[local]:
  ODD k ⇒
  (state_rel c l1 l2 s (t with locals := insert k x ls) v locs ⇔
   state_rel c l1 l2 s (t with locals := ls) v locs)
Proof
  strip_tac
  \\ ‘0 ≠ k ∧ ∀n. adjust_var n ≠ k’ by
    (rw [] \\ strip_tac \\ gvs [] \\ fs [ODD_EVEN, EVEN_adjust_var])
  \\ simp [state_rel_def, lookup_insert, inter_insert_ODD_adjust_set_alt]
QED

Theorem assign_Word64Eq:
  (∃test. op = WordOp (WordTest W64 test)) ==> ^assign_thm_goal
Proof
  rpt strip_tac
  \\ gvs [dataLangTheory.op_requires_names_def,
          dataLangTheory.op_space_reset_def,
          dataSemTheory.cut_state_opt_def]
  \\ drule0 (evaluate_GiveUp2 |> GEN_ALL) \\ rw [] \\ fs []
  \\ imp_res_tac get_vars_IMP_LENGTH
  \\ fs [do_app,oneline do_word_app_def,allowed_op_def]
  \\ gvs [AllCaseEqs(), LENGTH_EQ_NUM_compute]
  \\ qmatch_asmsub_rename_tac
       ‘get_vars [a1; a2] s.locals = SOME [Word64 w1; Word64 w2]’
  \\ drule_all state_rel_get_vars_IMP \\ strip_tac
  \\ gvs [LENGTH_EQ_NUM_compute]
  \\ qpat_assum ‘state_rel c l1 l2 s t NONE locs’
       (strip_assume_tac o REWRITE_RULE [state_rel_thm])
  \\ full_simp_tac std_ss [APPEND, GSYM APPEND_ASSOC]
  \\ rpt_drule0 memory_rel_get_vars_IMP \\ strip_tac
  \\ fs [wordSemTheory.get_vars_def, AllCaseEqs()]
  \\ drule memory_rel_Word64_IMP
  \\ drule memory_rel_tl \\ strip_tac
  \\ drule memory_rel_Word64_IMP
  \\ simp [] \\ rpt strip_tac \\ gvs []
  \\ qmatch_asmsub_rename_tac
       ‘get_var (adjust_var a1) t = SOME (Word (get_addr c p1 (Word 0w)))’
  \\ qmatch_asmsub_rename_tac
       ‘get_var (adjust_var a2) t = SOME (Word (get_addr c p2 (Word 0w)))’
  \\ qmatch_asmsub_rename_tac
       ‘get_real_addr c t.store (get_addr c p1 (Word 0w)) = SOME r1’
  \\ qmatch_asmsub_rename_tac
       ‘get_real_addr c t.store (get_addr c p2 (Word 0w)) = SOME r2’
  \\ drule state_rel_arch_width \\ strip_tac
  \\ simp [assign_def]
  \\ simp [Once wordSemTheory.evaluate_def, wordSemTheory.get_var_imm_def,
           asmTheory.word_cmp_def]
  \\ IF_CASES_TAC
  >- (
    ‘w1 = w2’ by
      (‘dimindex (:'a) = 32 ∨ dimindex (:'a) = 64’ by fs [good_dimindex_def]
       \\ gvs [] \\ qspecl_then [‘w1’,‘w2’] mp_tac word64_extract_11
       \\ simp [])
    \\ gvs [wordSemTheory.evaluate_def, wordSemTheory.word_exp_def,
             wordSemTheory.set_var_def, integer_wordTheory.i2w_pos]
    \\ irule (Q.INST [‘b’ |-> ‘T’] state_rel_set_var_Boolv |> SIMP_RULE std_ss [])
    \\ simp [option_le_max_right])
  \\ ‘∀(t':('a,'c,'ffi) wordSem$state).
        t'.store = t.store ∧
        get_var (adjust_var a1) t' = get_var (adjust_var a1) t ⇒
        word_exp t' (real_addr c (adjust_var a1)) = SOME (Word r1)’ by
    (rw [] \\ irule get_real_addr_lemma \\ gvs [])
  \\ ‘∀(t':('a,'c,'ffi) wordSem$state).
        t'.store = t.store ∧
        get_var (adjust_var a2) t' = get_var (adjust_var a2) t ⇒
        word_exp t' (real_addr c (adjust_var a2)) = SOME (Word r2)’ by
    (rw [] \\ irule get_real_addr_lemma \\ gvs [])
  \\ Cases_on ‘dimindex (:'a) = 64’
  >- (
    gvs [list_Seq_def]
    \\ ‘get_var (adjust_var a2)
          (t with locals := insert 3 (Word ((63 >< 0) w1)) t.locals) =
        get_var (adjust_var a2) t’ by
      (simp_tac (srw_ss()) [wordSemTheory.get_var_def, lookup_insert])
    \\ simp [wordSemTheory.evaluate_def, wordSemTheory.word_exp_def,
             wordSemTheory.set_var_def, wordSemTheory.the_words_def,
             wordSemTheory.mem_load_def, wordSemTheory.word_op_def,
             integer_wordTheory.i2w_pos, arch_bytes_word]
    \\ simp [wordSemTheory.get_var_imm_def, wordSemTheory.get_var_def,
             lookup_insert, asmTheory.word_cmp_def, word64_extract_11]
    \\ Cases_on ‘w1 = w2’ \\ gvs []
    >- (
      irule (Q.INST [‘b’ |-> ‘T’] state_rel_set_var_Boolv |> SIMP_RULE std_ss [])
      \\ simp [option_le_max_right, state_rel_insert_ODD])
    \\ irule (Q.INST [‘b’ |-> ‘F’] state_rel_set_var_Boolv |> SIMP_RULE std_ss [])
    \\ simp [option_le_max_right, state_rel_insert_ODD])
  \\ ‘dimindex (:'a) = 32’ by fs [good_dimindex_def]
  \\ gvs [list_Seq_def]
  \\ ‘∀X. get_var (adjust_var a2) (t with locals := insert 15 X t.locals) =
          get_var (adjust_var a2) t’ by
    simp_tac (srw_ss()) [wordSemTheory.get_var_def, lookup_insert]
  \\ ‘n2w (2 * arch_bytes c.arch_width) = (bytes_in_word:'a word) ≪ 1’ by
    (Cases_on ‘c.arch_width’
     \\ gvs [asmTheory.arch_width_bits_def, asmTheory.arch_bytes_def,
             bytes_in_word_def, WORD_MUL_LSL, word_mul_n2w])
  \\ simp [wordSemTheory.evaluate_def, wordSemTheory.word_exp_def,
           wordSemTheory.set_var_def, wordSemTheory.the_words_def,
           wordSemTheory.mem_load_def, wordSemTheory.word_op_def,
           integer_wordTheory.i2w_pos, arch_bytes_word]
  \\ simp [wordSemTheory.get_var_imm_def, wordSemTheory.get_var_def,
           lookup_insert, asmTheory.word_cmp_def]
  \\ qspecl_then [‘w1’,‘w2’] mp_tac word64_extract_11 \\ simp [] \\ strip_tac
  \\ Cases_on ‘w1 = w2’ \\ gvs []
  >- (
    irule (Q.INST [‘b’ |-> ‘T’] state_rel_set_var_Boolv |> SIMP_RULE std_ss [])
    \\ simp [option_le_max_right, state_rel_insert_ODD])
  \\ Cases_on ‘(63 >< 32) w1 = (63 >< 32) w2 :'a word’ \\ gvs []
  \\ irule (Q.INST [‘b’ |-> ‘F’] state_rel_set_var_Boolv |> SIMP_RULE std_ss [])
  \\ simp [option_le_max_right, state_rel_insert_ODD]
QED
