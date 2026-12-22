(*
  Formalization of the CP to ILP phase (shared infrastructure)
*)
Theory cp_to_ilp
Libs
  preamble
Ancestors
  mlstring cp ilp pbc pbc_encode sptree int_bitwiseExtra comparison

(* The shared infrastructure for all encodings goes into this file *)

(* The datatype for reified variables in the ILP encoding *)
Datatype:
  reif =
  | Ge ('a varc) int
    (* Reifies X ≥ i *)
  | Eq ('a varc) int (* Reifies X = i *)
  | Bit 'a num (* Bit k of the two's-complement encoding of variable X *)
  | Sign 'a (* Sign bit of the two's-complement encoding of variable X *)
End

Definition reify_reif_def:
  reify_reif wi reif ⇔
  case reif of
    Ge X i => varc wi X ≥ i
  | Eq X i => varc wi X = i
  | Bit X k => int_bit k (wi X)
  | Sign X => wi X < 0
End

(* Generators for general reified variables involving comparison
  operations
*)
Definition reif_gen_def:
  reif_gen (Zc: 'a reify_cmp) =
  case Zc of
    (Z, Equal, v) => Pos (INL (Eq Z v))
  | (Z, NotEqual, v) => Neg (INL (Eq Z v))
  | (Z, Lexop GreaterEqual, v) => Pos (INL (Ge Z v))
  | (Z, Lexop GreaterThan, v) => Pos (INL (Ge Z (v + 1)))
  | (Z, Lexop LessEqual, v) => Neg (INL (Ge Z (v + 1)))
  | (Z, Lexop LessThan, v) => Neg (INL (Ge Z v))
End

(* The datatype for flags in the ILP encoding.
  Each flag comes with a (separate) name for
    the constraint it belongs to.
  The (name,flag) pair variables are printed as:
  c[name](flag format...)
*)
Datatype:
  flag =
  | Indices (num list) (mlstring option)
    (* [i][n1][n2]...[optional string] *)
  | Flag mlstring
    (* b[name][annotated mlstring] *)
  | Values (int list) (mlstring option)
    (* [v][i1][i2]...[optional string] *)
End

Overload Index = ``λname n. (name,Indices [n] NONE)``;

Definition reify_flag_counting_def:
  reify_flag_counting ann ids wi Xs Y =
  if ann = SOME («ge»)
  then varc wi (EL (HD ids) Xs) ≥ varc wi Y
  else if ann = SOME («le»)
  then varc wi (EL (HD ids) Xs) ≤ varc wi Y
  else varc wi (EL (HD ids) Xs) = varc wi Y
End

(* nfa_run reconstructs a canonical accepting run (proof-only, never
   translated): starting in state 0, at each index pick a successor state
   that follows an edge on the i-th value AND from which the remaining
   string is still accepted. When the string is accepted from state 0,
   such a successor always exists, so the choice (@) is meaningful. *)
Definition nfa_run_def:
  nfa_run trans finals nstates xs 0 = 0 ∧
  nfa_run trans finals nstates xs (SUC i) =
    @q'. MEM (EL i xs, q')
          (trans_edges trans (nfa_run trans finals nstates xs i)) ∧
         nfa_accepts trans finals nstates q' (DROP (SUC i) xs)
End

(* mdd_run reconstructs a canonical accepting run, similar to nfa_run,
   starting from node 0 in layer 0, and at each layer i picking a node
   in layer (SUC i) that follows an edge on xs[i] from which the remaining
   string is still accepted. *)
Definition mdd_run_def:
  mdd_run trans finals nodes_per_layer xs 0 = 0 ∧
  mdd_run trans finals nodes_per_layer xs (SUC i) =
    @q'. MEM (EL i xs, q')
          (mdd_edges trans i (mdd_run trans finals nodes_per_layer xs i)) ∧
         mdd_accepts trans finals nodes_per_layer (SUC i) q' (DROP (SUC i) xs)
End

(* The stable "before" relation on positions of Xs (gcs sort_before): element
   at ip precedes element at i in the stable order. Ties broken by index, so
   the comparison is ≤ when ip < i and strict < otherwise; in particular
   sort_before wi Xs i i is false, so a position never precedes itself. *)
Definition sort_before_def:
  sort_before wi Xs ip i ⇔
  if ip < i
  then varc wi (EL ip Xs) ≤ varc wi (EL i Xs)
  else varc wi (EL ip Xs) < varc wi (EL i Xs)
End

(* The proof-only stable rank of element i: how many positions precede it in
   the stable order. Equals Σ_{ip≠i} sort_before, and lies in [0, |Xs|−1]. *)
Definition sort_rank_def:
  sort_rank wi Xs i =
  LENGTH (FILTER (λip. sort_before wi Xs ip i) (COUNT_LIST (LENGTH Xs)))
End

(* The j-th order statistic of Xs under the stable order: the value of the
   element whose stable rank is j. sort_rank is a bijection on [0,|Xs|), so for
   j < |Xs| there is a unique such element; @k picks it. This is the proof-only
   value held by ArgSort's internal sorted-value array y[j]. *)
Definition argsort_yval_def:
  argsort_yval wi Xs j =
  varc wi (EL (@k. k < LENGTH Xs ∧ sort_rank wi Xs k = j) Xs)
End

(* First-occurrence index of value v in Xs under w, or the sentinel LENGTH Xs
   if v is absent (the LEAST is total: the i = LENGTH Xs disjunct always holds).
   Characterization lemmas (vp_first_occ_le/_occ/_least/_leq) live in
   cp_to_ilp_lexicographicalScript. *)
Definition vp_first_occ_def:
  vp_first_occ w Xs v =
    LEAST i. i = LENGTH Xs ∨ (i < LENGTH Xs ∧ varc w (EL i Xs) = v)
End

(* Proof-only value of a SmartTable flag. ids = [k] : row-k selector;
   ids = [k;j] : the flag for entry j of row k, disambiguated by ann. *)
Definition reify_smart_flag_def:
  reify_smart_flag rows wi ids ann ⇔
  if LENGTH ids = 1 then
    EVERY (λe. smart_entry_holds e wi) (EL (HD ids) rows)
  else
    case EL (EL 1 ids) (EL (EL 0 ids) rows) of
      SCmp v1 cmp v2 =>
        if ann = SOME «sgt» then varc wi v1 > varc wi v2
        else if ann = SOME «slt» then varc wi v1 < varc wi v2
        else varc wi v1 = varc wi v2
    | SSet v b vs => MEM (varc wi v) vs
End

Definition reify_flag_def:
  reify_flag cs wi (name,flag) ⇔
  case flag of
  | Indices ids ann =>
    (case ALOOKUP cs name of
    | SOME (Prim (Nonlinop Mult X Y Z)) =>
      (* «bin» [axis;b]: bit b of |X| (axis 0) or |Y| (axis 1);
         «prod» [i;j]: bit i of |X| AND bit j of |Y| *)
      if ann = SOME («bin»)
      then BIT (EL 1 ids) (Num (ABS (varc wi (if EL 0 ids = 0 then X else Y))))
      else (* ann = SOME («prod») *)
        (BIT (EL 0 ids) (Num (ABS (varc wi X))) ∧
         BIT (EL 1 ids) (Num (ABS (varc wi Y))))
    | SOME (Prim (Nonlinop Div X Y Z)) =>
      (* axis 0 = |Z| (quotient), axis 1 = |Y|;
         «prod» [i;j]: bit i of |Z| AND bit j of |Y| *)
      if ann = SOME («bin»)
      then BIT (EL 1 ids) (Num (ABS (varc wi (if EL 0 ids = 0 then Z else Y))))
      else
        (BIT (EL 0 ids) (Num (ABS (varc wi Z))) ∧
         BIT (EL 1 ids) (Num (ABS (varc wi Y))))
    | SOME (Prim (Nonlinop Mod X Y Z)) =>
      (* axis 0 = |X quot Y| (hidden quotient), axis 1 = |Y|;
         «prod» [i;j]: bit i of |quotient| AND bit j of |Y| *)
      if ann = SOME («bin»)
      then
        (if EL 0 ids = 0
         then BIT (EL 1 ids) (Num (ABS (varc wi X quot varc wi Y)))
         else BIT (EL 1 ids) (Num (ABS (varc wi Y))))
      else
        (BIT (EL 0 ids) (Num (ABS (varc wi X quot varc wi Y))) ∧
         BIT (EL 1 ids) (Num (ABS (varc wi Y))))
    | SOME (Counting (AllDifferentExcept Xs iS)) =>
      varc wi (EL (EL 0 ids) Xs) > varc wi (EL (EL 1 ids) Xs)
    | SOME (Counting (SymmetricAllDifferent (Xs,start))) =>
      varc wi (EL (EL 0 ids) Xs) > varc wi (EL (EL 1 ids) Xs)
    | SOME (Misc (Circuit Xs)) =>
      if ann = NONE
      then varc wi (EL (EL 0 ids) Xs) > varc wi (EL (EL 1 ids) Xs)
      else (* ann = SOME («bin») *)
        let
          len = LENGTH Xs;
          i = EL 0 ids;
          b = EL 1 ids
        in
          BIT b
            (@t.
              t < len ∧ FUNPOW (λn. Num (varc wi (EL n Xs))) t 0 = i)
    | SOME (Counting (Among Xs iS _)) =>
      if ann = SOME («ge»)
      then varc wi (EL (EL 0 ids) Xs) ≥ EL (EL 1 ids) iS
      else if ann = SOME («le»)
      then varc wi (EL (EL 0 ids) Xs) ≤ EL (EL 1 ids) iS
      else if ann = SOME («eq»)
      then varc wi (EL (EL 0 ids) Xs) = EL (EL 1 ids) iS
      else MEM (varc wi (EL (HD ids) Xs)) iS (* ann = SOME («fnd») *)
    | SOME (Counting (Count Xs Y _)) =>
      reify_flag_counting ann ids wi Xs Y
    | SOME (Counting (In Xs Y)) =>
      reify_flag_counting ann ids wi (FILTER ISL Xs) Y
    | SOME (Counting (AtMostOne Xs Y)) =>
      reify_flag_counting ann ids wi Xs Y
    | SOME (Array (ArrayMax Xs Y)) =>
      varc wi (EL (HD ids) Xs) ≥ varc wi Y
    | SOME (Array (ArrayMin Xs Y)) =>
      varc wi (EL (HD ids) Xs) ≤ varc wi Y
    | SOME (Logical (Parity Xs Y)) =>
      ODD (SUM $ MAP (λZc. if reify_cmp_val wi Zc then 1n else 0n) (TAKE (HD ids + 1) (Y::Xs)))
    | SOME (Logical (ParitySystem Xss)) =>
      (* [r;k]: an even number of the first k entries of row r hold *)
      EVEN (SUM $ MAP (λZc. if reify_cmp_val wi Zc then 1n else 0n)
        (TAKE (EL 1 ids) (EL (EL 0 ids) Xss)))
    | SOME (Extensional (Table tss Xs)) =>
      match_row (EL (HD ids) tss) (MAP (varc wi) Xs)
    | SOME (Extensional (Regular Xs nstates trans finals)) =>
      (nfa_run trans finals nstates (MAP (varc wi) Xs) (EL 0 ids) = EL 1 ids)
    | SOME (Extensional (MDD Xs nodes_per_layer trans finals)) =>
      (mdd_run trans finals nodes_per_layer (MAP (varc wi) Xs) (EL 0 ids) = EL 1 ids)
    | SOME (Extensional (SmartTable rows)) =>
      reify_smart_flag rows wi ids ann
    | SOME (Lexicographical (Lex Zr cmp Xs Ys)) =>
      if ann = SOME («pref»)
      then
        ∀j. j < HD ids ⇒ varc wi (EL j Xs) = varc wi (EL j Ys)
      else if ann = SOME («dec»)
      then
        (∀j. j < HD ids ⇒ varc wi (EL j Xs) = varc wi (EL j Ys)) ∧
        varc wi (EL (HD ids) Xs) > varc wi (EL (HD ids) Ys)
      else (* ann = SOME («inc») *)
        (∀j. j < HD ids ⇒ varc wi (EL j Xs) = varc wi (EL j Ys)) ∧
        varc wi (EL (HD ids) Xs) < varc wi (EL (HD ids) Ys)
    | SOME (Scheduling (Disjunctive xs ws ps strct)) =>
      if ann = SOME («bf»)
      then (* before: task (EL 0 ids) finishes at/before task (EL 1 ids) starts *)
        varc wi (EL (EL 0 ids) xs) + varc wi (EL (EL 0 ids) ws) ≤
        varc wi (EL (EL 1 ids) xs)
      else (* ann = SOME («zw») : task (HD ids) has zero width *)
        varc wi (EL (HD ids) ws) ≤ 0
    | SOME (Scheduling (Disjunctive2D xs ys ws hs ps strct)) =>
      if ann = SOME («bx»)
      then (* before on x: task (EL 0 ids) left of task (EL 1 ids) *)
        varc wi (EL (EL 0 ids) xs) + varc wi (EL (EL 0 ids) ws) ≤
        varc wi (EL (EL 1 ids) xs)
      else if ann = SOME («by»)
      then (* before on y: task (EL 0 ids) below task (EL 1 ids) *)
        varc wi (EL (EL 0 ids) ys) + varc wi (EL (EL 0 ids) hs) ≤
        varc wi (EL (EL 1 ids) ys)
      else if ann = SOME («zw») (* task (HD ids) has zero width *)
      then varc wi (EL (HD ids) ws) ≤ 0
      else (* ann = SOME («zh») : task (HD ids) has zero height *)
        varc wi (EL (HD ids) hs) ≤ 0
    | SOME (Sorting (Sort Xs Ys)) =>
      (* «bf»: stable before-flag for the ordered pair (EL 0 ids, EL 1 ids) *)
      sort_before wi Xs (EL 0 ids) (EL 1 ids)
    | SOME (Sorting (ArgSort Xs Ps offset)) =>
      (* «bf»: same stable before-flag, on the user values Xs (the rank core) *)
      sort_before wi Xs (EL 0 ids) (EL 1 ids)
    )
  | Flag ann =>
    (case ALOOKUP cs name of
    | SOME (Prim (Cmpop _ _ X Y)) =>
      if ann = «lt»
      then varc wi X < varc wi Y
      else varc wi X > varc wi Y
    | SOME (Prim (Binop _ X Y Z)) =>
      if ann = «lle»
      then varc wi X ≤ varc wi Z
      else if ann = «rle»
      then varc wi Y ≤ varc wi Z
      else if ann = «lge»
      then varc wi X ≥ varc wi Z
      else varc wi Y ≥ varc wi Z
    | SOME (Linear (Lin _ _ cXs Y)) =>
      if ann = «lt»
      then eval_iclin_term wi cXs < varc wi Y
      else eval_iclin_term wi cXs > varc wi Y)
  | Values vs ann =>
    (case ALOOKUP cs name of
    | SOME (Counting (NValue Xs Y)) =>
      MEM (HD vs) $ MAP (varc wi) Xs
    | SOME (Scheduling (Cumulative xs ws hs ps cap)) =>
      (* cumulative flags are indexed by a task pair (i,j), j the checkpoint:
         «sb»: task i starts no later than task j;
         «sa»: task i has not finished when task j starts;
         «sact»: task i is present and running when task j starts;
         «scc»: present and running ∧ bit (EL 2 vs) of task i's height;
         «sccs»: present and running ∧ task i's height is negative *)
      let i = Num (EL 0 vs); j = Num (EL 1 vs) in
      let bef = (varc wi (EL i xs) ≤ varc wi (EL j xs)) in
      let aft = (varc wi (EL i xs) + varc wi (EL i ws) ≥ varc wi (EL j xs) + 1) in
      let pres = (varc wi (EL i ps) = 1) in
      if ann = SOME («sb») then bef
      else if ann = SOME («sa») then aft
      else if ann = SOME («sact») then bef ∧ aft ∧ pres
      else if ann = SOME («scc») then
        bef ∧ aft ∧ pres ∧ int_bit (Num (EL 2 vs)) (varc wi (EL i hs))
      else (* ann = SOME («sccs») *)
        bef ∧ aft ∧ pres ∧ varc wi (EL i hs) < 0
    | SOME (Sorting (Sort Xs Ys)) =>
      (* «pos»: bit (EL 1 vs) of the proof-only stable rank of element (EL 0 vs) *)
      let i = Num (EL 0 vs); b = Num (EL 1 vs) in
      BIT b (sort_rank wi Xs i)
    | SOME (Sorting (ArgSort Xs Ps offset)) =>
      (* «pos»: stable-rank bits (as Sort); «y»/«ysgn»: two's-complement bits and
         sign of the j-th sorted value (EL 0 vs = j); «yge»: tie-break flag
         y[j] ≥ y[j+1] *)
      if ann = SOME («pos») then
        (let i = Num (EL 0 vs); b = Num (EL 1 vs) in BIT b (sort_rank wi Xs i))
      else if ann = SOME («y») then
        (let j = Num (EL 0 vs); b = Num (EL 1 vs) in
           int_bit b (argsort_yval wi Xs j))
      else if ann = SOME («ysgn») then
        (let j = Num (EL 0 vs) in argsort_yval wi Xs j < 0)
      else (* ann = SOME («yge») *)
        (let j = Num (EL 0 vs) in
           argsort_yval wi Xs j ≥ argsort_yval wi Xs (j+1))
    | SOME (Lexicographical (ValuePrecede ch Xs)) =>
      (* «pos»: bit (EL 1 vs) of pos[EL 0 vs] (the first-occurrence index of the
         chain value EL 0 vs); «pge»: the reified literal [pos[v] ≥ EL 1 vs] *)
      if ann = SOME («pos») then
        BIT (Num (EL 1 vs)) (vp_first_occ wi Xs (EL 0 vs))
      else (* ann = SOME («pge») *)
        &(vp_first_occ wi Xs (EL 0 vs)) ≥ EL 1 vs
    | SOME (Lexicographical (SeqPrecedeChain Xs)) =>
      if ann = SOME («pos») then
        BIT (Num (EL 1 vs)) (vp_first_occ wi Xs (EL 0 vs))
      else (* ann = SOME («pge») *)
        &(vp_first_occ wi Xs (EL 0 vs)) ≥ EL 1 vs
    | SOME (Misc (MinDistance Xs Z D optR)) =>
      (* «u» [a]: some position takes site a; «d» [a]: at least two positions
         take site a; «w» [a;b]: sites a and b are both taken; «m» [t]: two
         distinct positions are at distance at most t *)
      if ann = SOME («u») then
        MEM (HD vs) $ MAP (varc wi) Xs
      else if ann = SOME («d») then
        2 ≤ LENGTH (FILTER (λX. varc wi X = HD vs) Xs)
      else if ann = SOME («w») then
        MEM (EL 0 vs) (MAP (varc wi) Xs) ∧ MEM (EL 1 vs) (MAP (varc wi) Xs)
      else (* ann = SOME («m») *)
        ∃i j. i < LENGTH Xs ∧ j < LENGTH Xs ∧ i ≠ j ∧
          &pos_dist D Xs wi i j ≤ HD vs
    )
End

(* char 91 is [, char 92 is backslash, char 93 is ] *)
Definition naive_needs_escaping_def:
  naive_needs_escaping depth [] = (depth ≠ 0n) ∧
  naive_needs_escaping depth (c::cs) =
    if c = CHR 92 ∨ c = CHR 255 then T else
    if c = CHR 91 then naive_needs_escaping (depth+1) cs else
    if c = CHR 93 then
      (if depth = 0 then T
       else naive_needs_escaping (depth-1) cs)
    else naive_needs_escaping depth cs
End

Definition needs_escaping_def:
  needs_escaping depth s n (l:num) =
    if l ≤ n then depth ≠ 0i else
      let c = strsub_unsafe s n in
        if c = CHR 92 ∨ c = CHR 255 then T else
        if c = CHR 91 then needs_escaping (depth+1) s (n+1) l else
        if c = CHR 93 then
          (if depth = 0 then T else needs_escaping (depth-1) s (n+1) l)
        else needs_escaping depth s (n+1) l
Termination
  WF_REL_TAC ‘measure (λ(d,s,n,l). l - n)’
End

Definition escape_chars_def:
  escape_chars [] = [] ∧
  escape_chars (c::cs) =
    if (c = CHR 91) ∨ (c = CHR 92) ∨ (c = CHR 93) ∨ (c = CHR 255) then
      CHR 92 :: c :: escape_chars cs
    else c :: escape_chars cs
End

Definition escape_bad_brackets_def:
  escape_bad_brackets (s:mlstring) =
    if needs_escaping 0 s 0 (strlen s) then
      (* slow path -- rare *)
      implode (CHR 255 :: escape_chars (explode s))
    else
      (* fast path -- common *)
      s
End

Theorem needs_escaping_eq:
  needs_escaping 0 (implode xs) 0 (STRLEN xs) = naive_needs_escaping 0 xs
Proof
  qsuff_tac ‘∀ys xs d.
    needs_escaping (& d) (implode (xs ++ ys)) (LENGTH xs) (LENGTH xs + LENGTH ys) =
    naive_needs_escaping d ys’
  >- (disch_then $ qspecl_then [‘xs’,‘[]’,‘0’] mp_tac \\ simp [])
  \\ Induct
  \\ simp [naive_needs_escaping_def, Once needs_escaping_def, strsub_unsafe_eq_strsub]
  \\ simp [EL_APPEND2]
  \\ qx_genl_tac [‘h’,‘xs’,‘d’]
  \\ Cases_on ‘h = #"\\"’ \\ fs []
  \\ Cases_on ‘h = CHR 255’ \\ fs []
  \\ Cases_on ‘h = #"["’ \\ fs []
  >-
   (last_x_assum $ qspecl_then [‘xs ++ [h]’,‘d+1’] mp_tac \\ fs [ADD1]
    \\ rewrite_tac [GSYM APPEND_ASSOC, APPEND]
    \\ simp [integerTheory.INT_ADD])
  \\ Cases_on ‘h = #"]"’ \\ fs []
  >-
   (namedCases_on ‘d’ ["","n"] \\ fs [ADD1, GSYM integerTheory.INT_ADD]
    \\ last_x_assum $ qspecl_then [‘xs ++ [h]’,‘n’] mp_tac \\ fs [ADD1]
    \\ rewrite_tac [int_arithTheory.elim_minus_ones]
    \\ rewrite_tac [GSYM APPEND_ASSOC, APPEND])
  \\ last_x_assum $ qspecl_then [‘xs ++ [h]’,‘d’] mp_tac \\ fs [ADD1]
  \\ rewrite_tac [GSYM APPEND_ASSOC, APPEND]
QED

Theorem escape_chars_11[local]:
  ∀xs ys. escape_chars xs = escape_chars ys ⇔ xs = ys
Proof
  Induct \\ rpt gen_tac \\ qmatch_goalsub_rename_tac ‘_ = escape_chars ys’
  \\ Cases_on ‘ys’ \\ fs [escape_chars_def] \\ rw [] \\ fs []
QED

Theorem mlstring_forall:
  (∀s. P s) = ∀xs. P (implode xs)
Proof
  eq_tac \\ rw [] \\ qmatch_goalsub_rename_tac ‘P s’
  \\ first_x_assum $ qspec_then ‘explode s’ mp_tac
  \\ gvs []
QED

Theorem escape_bad_brackets_11:
  ∀a a'. escape_bad_brackets a = escape_bad_brackets a' ⇔ a = a'
Proof
  simp [mlstringTheory.escape_char_def, mlstring_forall,
        escape_bad_brackets_def, needs_escaping_eq]
  \\ qx_genl_tac [‘xs’,‘ys’] \\ rw [] \\ Cases_on ‘xs = ys’ \\ gvs [escape_chars_11]
  \\ strip_tac \\ gvs [naive_needs_escaping_def]
QED

Definition format_varc_def:
  format_varc X =
  case X of
    INL s => «i[» ^ escape_bad_brackets s ^ «]»
  | INR i => «n[» ^ int_to_string #"-" i ^ «]»
End

Definition format_reif_def:
  format_reif reif =
  case reif of
    Ge X i =>
    concat[format_varc X;«[ge»;
      int_to_string #"-" i;«]»]
  | Eq X i =>
    concat[format_varc X;«[eq»;
      int_to_string #"-" i;«]»]
  | Bit X k =>
    concat[format_varc (INL X);«[vb»;toString k;«]»]
  | Sign X =>
    concat[format_varc (INL X);«[vsign]»]
End

Definition format_annot_def:
  (format_annot NONE = «») ∧
  (format_annot (SOME s) = «[» ^ escape_bad_brackets s ^ «]»)
End

Definition format_num_list_def:
  format_num_list (ls:num list) = concatWith («_») (MAP toString ls)
End

Definition format_int_list_def:
  format_int_list (ls:int list) = concatWith («_») (MAP (int_to_string #"-") ls)
End

Definition format_flag_def:
  format_flag (name,flag) =
  case flag of
    Flag ann =>
      «b[» ^ escape_bad_brackets name ^ «][» ^
                   escape_bad_brackets ann ^ «]»
  | Indices ns annot =>
      «x[» ^ escape_bad_brackets name ^ «][» ^
                   format_num_list ns ^ «]» ^ format_annot annot
  | Values ns annot =>
      «v[» ^ escape_bad_brackets name ^ «][» ^
                   format_int_list ns ^ «]» ^ format_annot annot
End

Definition format_var_def:
  format_var v =
  case v of
    INL y => format_reif y
  | INR z => format_flag z
End

(* neiv are used in the constaints in all-different and circuit *)
Definition neiv_def[simp]:
  neiv name (i:num) j ann_opt =
    INR (name, Indices [i;j] ann_opt)
End

(*
  ltv, gtv and neg are commonly used in the constraints
  (linear) equal and (linear) not-equal
*)
Definition ltv_def[simp]:
  ltv name =
    INR (name, Flag («lt»))
End

Definition gtv_def[simp]:
  gtv name =
    INR (name, Flag («gt»))
End

Definition nev_def[simp]:
  nev name =
    INR (name, Flag («ne»))
End

Definition arri_def[simp]:
  arri name (i:num) =
    INR (name, Indices [i] NONE)
End

(*
  We first design and prove sound the
  abstract encodings into the Boolean variable type:
    ('a reif + flag)
*)
Type avar[pp] = ``:('a reif + (mlstring # flag))``
Type aiconstraint[pp] = ``:('a, 'a avar) iconstraint``

Definition reify_avar_def:
  reify_avar cs wi eb ⇔
  case eb of
    INL reif => reify_reif wi reif
  | INR nflag => reify_flag cs wi nflag
End

Theorem lit_reify_avar_reif_gen:
  lit (reify_avar cs wi) (reif_gen (Z,cmp,v)) ⇔
    cmpop_val cmp (varc wi Z) v
Proof
  simp[reif_gen_def]>>
  every_case_tac>>
  simp[reify_avar_def,reify_reif_def,cmpop_val_def]>>
  intLib.ARITH_TAC
QED

(* triple-agnostic form *)
Theorem lit_reify_avar_reif_gen_alt:
  lit (reify_avar cs wi) (reif_gen Zc) ⇔ reify_cmp_val wi Zc
Proof
  PairCases_on‘Zc’>>
  simp[lit_reify_avar_reif_gen]
QED

(* a coefficient-free iconstraint is just its bit-term sum bounded below *)
Theorem lin_ge_sem[simp]:
  iconstraint_sem ([],bs,c) (wi,wb) ⇔ eval_lin_term wb bs ≥ c
Proof
  rw[iconstraint_sem_def,eval_ilin_term_def,iSUM_def]
QED

Theorem MAPi_GENLIST_GENLIST:
  MAPi f (GENLIST g n) = GENLIST (λi. f i (g i)) n
Proof
  simp[indexedListsTheory.MAPi_GENLIST,GENLIST_FUN_EQ,EL_GENLIST]
QED

(* Proof-only natural as a positive-bit sum: bit b carried by flag b with
   coefficient 2^b. The key-agnostic kernel shared by the Sort stable-rank and
   value-precede first-occurrence encodings (no sign bit; naturals only). *)
Definition pos_num_def:
  pos_num flag w = MAPi (λb c. (&c, Pos (flag b))) (pow2_list w)
End

Theorem pos_num_GENLIST:
  pos_num flag w = GENLIST (λb. (&(2 ** b), Pos (flag b))) w
Proof
  simp[pos_num_def,MAPi_pow2_list]
QED

Theorem pos_num_num_of_bits:
  eval_lin_term wb (pos_num flag w) =
  &num_of_bits (GENLIST (λb. wb (flag b)) w)
Proof
  rw[num_of_bits_GENLIST,pos_num_GENLIST,eval_lin_term_def,MAP_GENLIST,o_DEF,
     eval_term_def,eval_lit_def,lit_def]
QED

(* whenever the first w bits match a value m < 2^w, the bit sum reads back as m *)
Theorem pos_num_reify_eq:
  (∀b. b < w ⇒ (wb (flag b) ⇔ BIT b m)) ∧ m < 2 ** w ⇒
  eval_lin_term wb (pos_num flag w) = &m
Proof
  rw[]>>
  `GENLIST (λb. wb (flag b)) w = GENLIST (λb. BIT b m) w` by
    (simp[listTheory.GENLIST_FUN_EQ]>>metis_tac[])>>
  simp[pos_num_num_of_bits,num_of_bits_GENLIST_BIT,arithmeticTheory.LESS_MOD]
QED

(* The Bit/Sign literals of X agree with wi X within the bit width that
   bnd assigns to X *)
Definition bit_faithful_def:
  bit_faithful bnd wi wb ⇔
  ∀X.
    let (comp,h) = bit_width bnd X in
    (∀k. k < h ⇒ (wb (INL (Bit X k)) ⇔ int_bit k (wi X))) ∧
    (comp ⇒ (wb (INL (Sign X)) ⇔ wi X < 0))
End

(* Variable X as the two's-complement sum of its Bit/Sign literals *)
Definition ivar_bits_def:
  ivar_bits bnd (X:'a) =
  let (comp,h) = bit_width bnd X in
  let bits = pos_num (λk. INL (Bit X k)) h in
  if comp then
    (-&(2**h),Pos (INL (Sign X))) :: bits
  else (bits:'a avar lin_term)
End

Theorem ivar_bits_sem:
  valid_assignment bnd wi ∧ bit_faithful bnd wi wb ⇒
  eval_lin_term wb (ivar_bits bnd X) = wi X
Proof
  rw[ivar_bits_def]>>
  pairarg_tac>>gvs[]>>
  qmatch_asmsub_rename_tac`bit_width bnd X = (comp,h)`>>
  `(∀k. k < h ⇒ (wb (INL (Bit X k)) ⇔ int_bit k (wi X))) ∧
   (comp ⇒ (wb (INL (Sign X)) ⇔ wi X < 0))` by (
    gvs[bit_faithful_def]>>
    first_x_assum (qspec_then `X` mp_tac)>>
    simp[])>>
  `?q r. bnd X = (q,r)` by metis_tac[PAIR]>>
  qmatch_asmsub_rename_tac`bnd X = (q,r)`>>
  `q ≤ wi X ∧ wi X ≤ r` by (gvs[valid_assignment_def]>>metis_tac[])>>
  `-&(2 ** h) ≤ wi X ∧ wi X < &(2 ** h)` by (
    conj_tac
    >- (
      Cases_on`0 ≤ wi X` >- (`(0:int) ≤ &(2**h)` by simp[]>>intLib.ARITH_TAC)>>
      `?m. wi X = -&m ∧ 0 < m` by (Cases_on`wi X`>>gvs[]>>intLib.ARITH_TAC)>>
      qmatch_asmsub_rename_tac`wi X = -&m`>>
      `q < 0` by intLib.ARITH_TAC>>
      `bit_width bnd X = (T,h)` by gvs[bit_width_def]>>
      `q ≤ -&m` by intLib.ARITH_TAC>>
      drule_all bit_width_lemma2>>
      rw[]>>intLib.ARITH_TAC)>>
    Cases_on`wi X < 0` >- (`(0:int) ≤ &(2**h)` by simp[]>>intLib.ARITH_TAC)>>
    `?n. wi X = &n` by intLib.ARITH_TAC>>
    qmatch_asmsub_rename_tac`wi X = &n`>>
    `&n ≤ r` by intLib.ARITH_TAC>>
    drule_all bit_width_lemma1>>
    rw[]>>intLib.ARITH_TAC)>>
  `GENLIST (λk. wb (INL (Bit X k))) h = GENLIST (λk. int_bit k (wi X)) h` by (
    irule GENLIST_CONG>>simp[])>>
  `comp ∧ wb (INL (Sign X)) ⇔ wi X < 0` by (
    Cases_on`comp`>>gvs[bit_width_def]>>
    intLib.ARITH_TAC)>>
  drule_all two_comp_reconstruct>>
  strip_tac>>
  IF_CASES_TAC
  >- gvs[Excl "eval_lin_term_CONS",pos_num_GENLIST,two_comp_eval]>>
  gvs[pos_num_num_of_bits,int_bitwiseTheory.int_of_bits_def]
QED

Theorem bit_faithful_reify_avar[simp]:
  bit_faithful bnd wi (reify_avar cs wi)
Proof
  rw[bit_faithful_def]>>
  pairarg_tac>>
  simp[reify_avar_def,reify_reif_def]
QED

(***
  Helper encoding functions
***)

(* Encoding a single variable X_{>=i} ⇔ X ≥ i *)
Definition encode_ge_aux_def:
  encode_ge_aux Xi i =
    case Xi of
      INL X => ([(1,X)],[],i)
    | INR v => ([],[],1 - b2i (v ≥ i))
End

Definition encode_ge_def:
  encode_ge (bnd:'a bounds) (Xi:'a varc) i =
  bimply_bit bnd (Pos (INL (Ge Xi i)))
    (encode_ge_aux Xi i)
End

Theorem encode_ge_aux_sem[simp]:
  iconstraint_sem (encode_ge_aux X n) (wi,wb) ⇔ varc wi X ≥ n
Proof
  rw[encode_ge_aux_def]>>
  TOP_CASE_TAC>>
  simp[iconstraint_sem_def,eval_ilin_term_def,iSUM_def,varc_def]>>
  rw[b2i_alt]
QED

Theorem encode_ge_sem[simp]:
  valid_assignment bnd wi ⇒
  EVERY (λx. iconstraint_sem x (wi,wb)) (encode_ge bnd X i)
  =
  (wb (INL (Ge X i)) ⇔ varc wi X ≥ i)
Proof
  rw[encode_ge_def]>>
  metis_tac[]
QED

(* Encoding a single variable X = i, separate from encode_ge
  X_{=i} ⇔ X_{>=i} ∧ ~X_{>=i+1}
*)
Definition encode_eq_aux_def:
  encode_eq_aux X i =
    ([],[(1,Pos(INL (Ge X i)));(1, Neg (INL (Ge X (i+1))))],2)
End

Definition encode_eq_def:
  encode_eq bnd X i =
  (bimply_bit bnd (Pos (INL (Eq X i)))
    (encode_eq_aux X i))
End

Theorem encode_eq_aux_sem[simp]:
  iconstraint_sem (encode_eq_aux X n) (wi,wb) ⇔
    wb (INL (Ge X n)) ∧
    ¬wb (INL (Ge X (n+1)))
Proof
  rw[encode_eq_aux_def]>>
  gs[iconstraint_sem_def,b2i_alt]>>
  rw[]
QED

Theorem encode_eq_sem[simp]:
  valid_assignment bnd wi ∧
  (wb (INL (Ge X i)) ⇔ varc wi X ≥ i) ∧
  (wb (INL (Ge X (i+1))) ⇔ varc wi X ≥ i+1)
  ⇒
  EVERY (λx. iconstraint_sem x (wi,wb)) (encode_eq bnd X i)
  =
  (wb (INL (Eq X i)) ⇔ varc wi X = i)
Proof
  rw[encode_eq_def]>>
  rename1`(_ ⇔ v) ⇔ _`>>
  Cases_on`v`>>rw[]>>
  intLib.ARITH_TAC
QED

Definition encode_full_eq_def:
  encode_full_eq bnd X i =
  encode_ge bnd X i ++
  encode_ge bnd X (i+1) ++
  encode_eq bnd X i
End

Theorem encode_full_eq_sem[simp]:
  valid_assignment bnd wi
  ⇒
  EVERY (λx. iconstraint_sem x (wi,wb)) (encode_full_eq bnd X i)
  =
  ((wb (INL (Ge X i)) ⇔ varc wi X ≥ i) ∧
  (wb (INL (Ge X (i+1))) ⇔ varc wi X ≥ i+1) ∧
  (wb (INL (Eq X i)) ⇔ varc wi X = i))
Proof
  rw[encode_full_eq_def]>>
  metis_tac[encode_eq_sem]
QED

Theorem encode_full_eq_reify:
  valid_assignment bnd wi ⇒
  EVERY (λx. iconstraint_sem x (wi,reify_avar cs wi)) (encode_full_eq bnd X v)
Proof
  rw[]>>
  DEP_REWRITE_TAC[encode_full_eq_sem]>>
  simp[reify_avar_def,reify_reif_def]
QED

Theorem encode_full_eqs_reify:
  valid_assignment bnd wi ⇒
  EVERY (λx. iconstraint_sem x (wi,reify_avar cs wi))
    (FLAT (MAP (λ(X,v). encode_full_eq bnd X v) l))
Proof
  strip_tac>>Induct_on`l`>- rw[]>>
  namedCases ["X v"]>>rw[]>>gvs[]>>
  simp[reify_avar_def,reify_reif_def]
QED

Theorem encode_full_eqs_sem_2:
  ∀l.
  valid_assignment bnd wi ∧
  EVERY (λx. iconstraint_sem x (wi,wb))
    (FLAT (MAP (λ(X,v). encode_full_eq bnd X v) l)) ⇒
  ∀X v. MEM (X,v) l ⇒ (wb (INL (Eq X v)) ⇔ varc wi X = v)
Proof
  Induct>>rw[]>>gvs[]
QED

(* encodes that the values of the Boolean variables X and Y are equal *)
Definition encode_bvar_eq_def:
  encode_bvar_eq X Y =
  [
    ([], [(1, Pos X);(-1, Pos Y)], 0);
    ([], [(1, Pos Y);(-1, Pos X)], 0)
  ]
End

Theorem encode_bvar_eq_sem[simp]:
  EVERY (λx. iconstraint_sem x (wi,wb)) (encode_bvar_eq X Y) ⇔
  wb X = wb Y
Proof
  simp[encode_bvar_eq_def,iconstraint_sem_def]>>
  Cases_on‘wb X’>>
  Cases_on‘wb Y’>>
  fs[]
QED

(* encodes that the value of literal l equals Boolean variable Y *)
Definition encode_bvar_lit_def:
  encode_bvar_lit l Y =
  [
    ([], [(1, l);(-1, Pos Y)], 0);
    ([], [(1, Pos Y);(-1, l)], 0)
  ]
End

Theorem encode_bvar_lit_sem[simp]:
  EVERY (λx. iconstraint_sem x (wi,wb)) (encode_bvar_lit l Y) ⇔
  (lit wb l ⇔ wb Y)
Proof
  simp[encode_bvar_lit_def,iconstraint_sem_def]>>
  Cases_on‘lit wb l’>>
  Cases_on‘wb Y’>>
  fs[]
QED

(* Encoding a single variable Z cmp v, where cmp is among
   =, ≠, ≥, >, ≤, < and v is an integer
*)
Definition encode_reif_gen_def:
  encode_reif_gen bnd (Zc: 'a reify_cmp) =
    case Zc of
    (Z, Equal, v) => encode_full_eq bnd Z v
  | (Z, NotEqual, v) => encode_full_eq bnd Z v
  | (Z, Lexop GreaterEqual, v) => encode_ge bnd Z v
  | (Z, Lexop GreaterThan, v) => encode_ge bnd Z (v + 1)
  | (Z, Lexop LessEqual, v) => encode_ge bnd Z (v + 1)
  | (Z, Lexop LessThan, v) => encode_ge bnd Z v
End

Theorem encode_reif_gen_sem:
  valid_assignment bnd wi ⇒
  EVERY (λx. iconstraint_sem x (wi,wb)) (encode_reif_gen bnd (Z, cmp, v)) =
  ((lit wb (reif_gen (Z, cmp, v)) ⇔ cmpop_val cmp (varc wi Z) v) ∧
   (cmp = Equal ∨ cmp = NotEqual ⇒
    (wb (INL (Ge Z v)) ⇔ varc wi Z ≥ v) ∧
    (wb (INL (Ge Z (v + 1))) ⇔ varc wi Z ≥ v + 1)))
Proof
  simp[encode_reif_gen_def,reif_gen_def]>>
  Cases_on`cmp = Equal`
  >- (
    rw[cmpop_val_def]>>
    metis_tac[])>>
  Cases_on`cmp = NotEqual`
  >- (
    rw[cmpop_val_def]>>
    metis_tac[])>>
  every_case_tac>>
  rw[cmpop_val_def]>>
  qmatch_goalsub_abbrev_tac ‘(_ ⇔ P) ⇔ (_ ⇔ Q)’
  >-(
    ‘P ⇔ Q’ suffices_by simp[]>>
    unabbrev_all_tac>>
    intLib.ARITH_TAC)>>
  ‘P ⇔ ¬Q’ suffices_by metis_tac[]>>
  unabbrev_all_tac>>
  intLib.ARITH_TAC
QED

(* triple-agnostic consequences of encode_reif_gen_sem *)
Theorem encode_reif_gen_sem_reify_avar:
  valid_assignment bnd wi ⇒
  EVERY (λx. iconstraint_sem x (wi,reify_avar cs wi))
    (encode_reif_gen bnd Zc)
Proof
  PairCases_on‘Zc’>>
  rw[encode_reif_gen_sem,lit_reify_avar_reif_gen]>>
  simp[reify_avar_def,reify_reif_def]
QED

Theorem encode_reif_gen_sem_lit:
  valid_assignment bnd wi ∧
  EVERY (λx. iconstraint_sem x (wi,wb)) (encode_reif_gen bnd Zc) ⇒
  (lit wb (reif_gen Zc) ⇔ reify_cmp_val wi Zc)
Proof
  PairCases_on‘Zc’>>
  strip_tac>>
  gs[encode_reif_gen_sem]
QED

(* For all X \in Xs, v \in vs pairs, create the reification X=v *)
Definition encode_eq_grid_def:
  encode_eq_grid bnd Xs vs =
    FLAT (MAP (λv. FLAT (MAP (λX. encode_full_eq bnd X v) Xs)) vs)
End

Theorem encode_eq_grid_sem[simp]:
  valid_assignment bnd wi ⇒
  EVERY (λx. iconstraint_sem x (wi,wb)) (encode_eq_grid bnd Xs vs) =
  (∀X i.
    MEM X Xs ∧ MEM i vs ⇒
    ((wb (INL (Ge X i)) ⇔ varc wi X ≥ i) ∧
    (wb (INL (Ge X (i+1))) ⇔ varc wi X ≥ i+1) ∧
    (wb (INL (Eq X i)) ⇔ varc wi X = i)))
Proof
  simp[encode_eq_grid_def,EVERY_FLAT,EVERY_MAP]>>
  simp[EVERY_MEM]>>
  metis_tac[]
QED

(*
(* encodes X ≥ 1,...,X ≥ n *)
Definition encode_ges_def:
  encode_ges bnd X n =
  FLAT (GENLIST (λi. encode_ge bnd X (&(i + 1))) n)
End

Theorem encode_ges_sem[simp]:
  valid_assignment bnd wi ⇒
  EVERY (λx. iconstraint_sem x (wi,wb)) (encode_ges bnd X n) =
  (∀i. 1 ≤ i ∧ i ≤ n ⇒ (wb (INL (Ge X &i)) ⇔ wi X ≥ &i))
Proof
  rw[encode_ges_def,encode_ge_sem,EVERY_FLAT,EVERY_GENLIST]>>
  iff_tac>>rw[]>>
  ‘∃j. i = j + 1’ by intLib.ARITH_TAC>>
  fs[]
QED

(* encodes X = 1,...,X = n *)
Definition encode_eqs_def:
  encode_eqs bnd X n =
  FLAT (GENLIST (λi. encode_eq bnd X (&(i + 1))) n)
End

Theorem FORALL_LT[local]:
  (∀i. i < n ⇒ P (int_of_num (i + 1))) ⇔ (∀i. 1 ≤ i ∧ i ≤ n ⇒ P $ int_of_num i)
Proof
  iff_tac>>
  rw[]>>
  ‘∃j. i = j + 1’ by intLib.ARITH_TAC>>
  fs[]
QED

Theorem FORALL_IMP_EQ = METIS_PROVE []
  ``(∀x. P x ⇒ (Q x ⇔ R x)) ⇒ ((∀x. P x ⇒ Q x) ⇔ (∀x. P x ⇒ R x))``;

Theorem encode_eqs_sem[simp]:
  valid_assignment bnd wi ∧
  (∀i. 1 ≤ i ∧ i ≤ n + 1 ⇒ (wb (INL (Ge X &i)) ⇔ wi X ≥ &i)) ⇒
  EVERY (λx. iconstraint_sem x (wi,wb)) (encode_eqs bnd X n) =
  ∀i. 1 ≤ i ∧ i ≤ n ⇒ (wb (INL (Eq X &i)) ⇔ wi X = &i)
Proof
  rw[encode_eqs_def,EVERY_FLAT,EVERY_GENLIST,FORALL_LT]>>
  ho_match_mp_tac FORALL_IMP_EQ>>
  rw[]>>
  simp[GSYM integerTheory.INT]
QED
*)

(* Generic int_min/int_max FOLDR bounds, shared by the scheduling and sorting
   encoders (cumulative bounds; argsort value-channel range). *)
Theorem FOLDR_int_min_LE_MEM:
  ∀ls. MEM x ls ⇒ FOLDR int_min s ls ≤ x
Proof
  Induct>>rw[]>>
  gvs[integerTheory.INT_MIN]>>rw[]>>
  intLib.ARITH_TAC
QED

Theorem FOLDR_int_max_GE_MEM:
  ∀ls. MEM x ls ⇒ x ≤ FOLDR int_max s ls
Proof
  Induct>>rw[]>>
  gvs[integerTheory.INT_MAX]>>rw[]>>
  intLib.ARITH_TAC
QED

(* Encodes a * X + b * Y ≥ c where both X, Y are varc *)
Definition mk_constraint_ge_def:
  mk_constraint_ge (a:int) X (b:int) Y (c:int) =
  case (X,Y) of
    (INL vX, INL vY) =>
      ([(a,vX);(b,vY)],[],c)
  | (INL vX, INR cY) =>
      ([(a,vX)],[],c - b * cY)
  | (INR cX, INL vY) =>
      ([(b,vY)],[],c - a * cX)
  | (INR cX, INR cY) =>
      ([],[],c - a * cX - b * cY)
End

Theorem mk_constraint_ge_sem[simp]:
  iconstraint_sem (mk_constraint_ge a X b Y c) (wi,wb) ⇔
  a * (varc wi X) + b * (varc wi Y) ≥ c
Proof
  rw[mk_constraint_ge_def]>>every_case_tac>>
  gvs[varc_def,iconstraint_sem_def,eval_ilin_term_def,iSUM_def]>>
  intLib.ARITH_TAC
QED

(* Encodes a * X ≥ b where X is varc.
   This is a special case of mk_constraint_ge.
 *)
Definition mk_constraint_one_ge_def:
  mk_constraint_one_ge a X b =
  case X of
      INL vX => ([(a,vX)],[],b)
    | INR cX => ([],[],b - a * cX)
End

Theorem mk_constraint_one_ge_sem[simp]:
  iconstraint_sem (mk_constraint_one_ge a X b) (wi,wb) ⇔
  a * (varc wi X) ≥ b
Proof
  rw[mk_constraint_one_ge_def]>>every_case_tac>>
  gvs[varc_def,iconstraint_sem_def,eval_ilin_term_def,iSUM_def]>>
  intLib.ARITH_TAC
QED

(* Encodes a1 * X1 +...+ an * Xn ≥ b where Xi is varc.
   This is a general case of mk_constraint_ge.
 *)
Definition mk_lin_constraint_ge_aux_def:
  (mk_lin_constraint_ge_aux [] res = res) ∧
  (mk_lin_constraint_ge_aux ((a,X)::aXs) (is,bs,rhs) =
    case (X:'a varc) of
      INL vX => mk_lin_constraint_ge_aux aXs ((a,vX)::is,bs,rhs)
    | INR cX => mk_lin_constraint_ge_aux aXs (is,bs,rhs - a * cX))
End

Theorem mk_lin_constraint_ge_aux_sem[local]:
  ∀is rhs. iconstraint_sem (mk_lin_constraint_ge_aux aXs (is,bs,rhs)) (wi,wb) ⇔
    eval_iclin_term wi aXs + eval_ilin_term wi is + eval_lin_term wb bs ≥ rhs
Proof
  Induct_on ‘aXs’>>
  rw[]
  >-simp[mk_lin_constraint_ge_aux_def,iconstraint_sem_def,
    eval_iclin_term_def,iSUM_def]>>
  rename1 ‘(h::_)’>>
  PairCases_on ‘h’>>
  rename1 ‘(a,X)’>>
  Cases_on ‘X’>>
  simp[mk_lin_constraint_ge_aux_def,iSUM_def,varc_def,
    eval_iclin_term_def,eval_ilin_term_def]>>
  intLib.ARITH_TAC
QED

Definition mk_lin_constraint_ge_def:
  mk_lin_constraint_ge aXs b = mk_lin_constraint_ge_aux aXs ([],[],b)
End

Theorem mk_lin_constraint_ge_sem[simp]:
  iconstraint_sem (mk_lin_constraint_ge aXs b) (wi,wb) ⇔
  eval_iclin_term wi aXs ≥ b
Proof
  simp[mk_lin_constraint_ge_def,mk_lin_constraint_ge_aux_sem]
QED

Definition mk_lin_ge_def[simp]:
  mk_lin_ge cXs Y = mk_lin_constraint_ge ((-1i,Y)::cXs) 0
End

Definition mk_lin_le_def[simp]:
  mk_lin_le cXs Y = mk_lin_constraint_ge ((1i,Y)::(MAP (λ(c,X). (-c,X)) cXs)) 0
End

Definition mk_lin_gt_def[simp]:
  mk_lin_gt cXs Y = mk_lin_constraint_ge ((-1i,Y)::cXs) 1
End

Definition mk_lin_lt_def[simp]:
  mk_lin_lt cXs Y = mk_lin_constraint_ge ((1i,Y)::(MAP (λ(c,X). (-c,X)) cXs)) 1
End

(* the two named equality constraints, held as a list *)
Definition mk_ge_def[simp]:
  mk_ge X Y = mk_constraint_ge 1 (X) (-1) (Y) 0
End

Definition mk_le_def[simp]:
  mk_le X Y = mk_ge Y X
End

(* For gt and lt, we'll have many different names for them *)
Definition mk_gt_def[simp]:
  mk_gt X Y = mk_constraint_ge 1 X (-1) Y 1
End

Definition mk_lt_def[simp]:
  mk_lt X Y = mk_gt Y X
End

Definition encode_lex_def:
  encode_lex cmp X Y =
  case cmp of
    GreaterEqual => mk_ge X Y
  | GreaterThan  => mk_gt X Y
  | LessEqual    => mk_le X Y
  | LessThan     => mk_lt X Y
End

Theorem encode_lex_cmpop_val[simp]:
  (iconstraint_sem (encode_lex lex X Y) (wi,wb) ⇔
  lexop_val lex (varc wi X) (varc wi Y))
Proof
  rw[cmpop_val_def,encode_lex_def]>>
  every_case_tac>>
  fs[]>>
  intLib.ARITH_TAC
QED

Definition split_iclin_term_def:
  (split_iclin_term ([]:'a iclin_term)
    (acc:'a ilin_term) rhs = (acc,rhs)) ∧
  (split_iclin_term ((c,X)::xs) acc rhs =
    case X of
      INL v => split_iclin_term xs ((c,v)::acc) rhs
    | INR cc =>
      split_iclin_term xs acc (rhs - c * cc))
End

Theorem split_iclin_term_sound:
  ∀Xs rhs acc xs rhs'.
    split_iclin_term Xs acc rhs = (xs,rhs') ⇒
    eval_iclin_term wi Xs + eval_ilin_term wi acc - rhs =
    eval_ilin_term wi xs - rhs'
Proof
  Induct
  >-simp[split_iclin_term_def, eval_iclin_term_def, eval_ilin_term_def, iSUM_def]
  >-(
    namedCases ["c v"]>>
    Cases_on ‘v’>>
    rw[split_iclin_term_def]>>
    last_x_assum $ drule_then mp_tac>>
    rw[eval_iclin_term_def, eval_ilin_term_def, iSUM_def, varc_def]>>
    intLib.ARITH_TAC)
QED

(* the declared (lo,hi) bounds of a varc: a user variable's bounds, or the
   constant itself for a literal *)
Definition varc_bnd_def:
  varc_bnd (bnd:'a -> int # int) vc =
  case vc of INL v => bnd v | INR c => (c,c)
End

Theorem varc_bnd_valid:
  valid_assignment bnd wi ⇒
  FST (varc_bnd bnd vc) ≤ varc wi vc ∧ varc wi vc ≤ SND (varc_bnd bnd vc)
Proof
  namedCases_on`vc` ["x","c"]>>rw[varc_bnd_def,varc_def]>>
  gvs[valid_assignment_def]>>
  first_x_assum(qspec_then`x`mp_tac)>>
  Cases_on`bnd x`>>simp[]
QED

(* v lies within the range (lo,hi); callers pass a variable's varc_bnd *)
Definition in_bnd_def:
  in_bnd (lo:int,hi:int) v ⇔ lo ≤ v ∧ v ≤ hi
End

Theorem in_bnd_varc:
  valid_assignment bnd wi ⇒ in_bnd (varc_bnd bnd X) (varc wi X)
Proof
  strip_tac>>
  drule_then (qspec_then`X`strip_assume_tac) varc_bnd_valid>>
  Cases_on`varc_bnd bnd X`>>gvs[in_bnd_def]
QED

Theorem MEM_FILTER_in_bnd:
  valid_assignment bnd wi ⇒
  (MEM (varc wi X) (FILTER (in_bnd (varc_bnd bnd X)) vs) ⇔
   MEM (varc wi X) vs)
Proof
  rw[MEM_FILTER,in_bnd_varc]
QED

Theorem iSUM_FILTER_in_bnd:
  valid_assignment bnd wi ⇒
  iSUM (MAP (λX. b2i (varc wi X = v))
    (FILTER (λX. in_bnd (varc_bnd bnd X) v) Xs)) =
  iSUM (MAP (λX. b2i (varc wi X = v)) Xs)
Proof
  strip_tac>>
  Induct_on`Xs`>>rw[iSUM_def]>>
  rename1`¬in_bnd (varc_bnd bnd X) v`>>
  `varc wi X ≠ v` by metis_tac[in_bnd_varc]>>
  simp[]
QED

(* each value of vs with the variables of Xs that may take it, in order *)
Definition may_take_def:
  may_take bnd Xs vs =
  let Xbs = MAP (λX. (X, varc_bnd bnd X)) Xs in
  MAP (λv. (v, MAP FST (FILTER (λXb. in_bnd (SND Xb) v) Xbs))) vs
End

Theorem may_take_alt:
  may_take bnd Xs vs =
  MAP (λv. (v, FILTER (λX. in_bnd (varc_bnd bnd X) v) Xs)) vs
Proof
  rw[may_take_def,MAP_EQ_f]>>
  Induct_on`Xs`>>rw[]
QED

(* the reifications X=v over each value's candidates, value-major *)
Definition encode_in_grid_def:
  encode_in_grid bnd cs =
    FLAT (MAP (λc. FLAT (MAP (λX. encode_full_eq bnd X (FST c)) (SND c))) cs)
End

Theorem encode_in_grid_sem[simp]:
  valid_assignment bnd wi ⇒
  EVERY (λx. iconstraint_sem x (wi,wb))
    (encode_in_grid bnd (may_take bnd Xs vs)) =
  (∀X i.
    MEM X Xs ∧ MEM i vs ∧ in_bnd (varc_bnd bnd X) i ⇒
    ((wb (INL (Ge X i)) ⇔ varc wi X ≥ i) ∧
    (wb (INL (Ge X (i+1))) ⇔ varc wi X ≥ i+1) ∧
    (wb (INL (Eq X i)) ⇔ varc wi X = i)))
Proof
  strip_tac>>
  simp[encode_in_grid_def,may_take_alt,EVERY_FLAT,EVERY_MAP]>>
  simp[EVERY_MEM,MEM_FILTER]>>
  metis_tac[]
QED

(*
  Helper functions for bit implications, but we
    specialize with annotations and only use a single bit
*)
Definition cimply_var_def:
  cimply_var bnd x cc =
  List
  [(SOME (format_var x ^ «[f]»),
    (imply_bit bnd (Pos x) cc))]
End

Definition cvar_imply_def:
  cvar_imply bnd x cc =
  List
  [(SOME (format_var x ^ «[r]»),
    (bits_imply bnd [Pos x] cc))]
End

Definition cnvar_imply_def:
  cnvar_imply bnd x cc =
  List
  [(SOME (format_var x ^ «[nr]»),
    (bits_imply bnd [Neg x] cc))]
End

Definition cbimply_var_def:
  cbimply_var bnd x cc =
  let fmt = format_var x in
  List
  [(SOME (fmt ^ «[f]»),
    (imply_bit bnd (Pos x) cc));
   (SOME (fmt ^ «[r]»),
    (bits_imply bnd [Pos x] cc))]
End

(*
  General setup for problem encodings from
  mlstring-variabled CP constraints.

  mlstring constraint

  into

  (mlstring option # (mlstring, mlstring avar) iconstraint)

  The mlstring option is an annotation.
*)

(* Total order on varc: variables (INL, by fast_compare) before
  constants (INR, by int_cmp) *)
Definition varc_compare_def:
  varc_compare (x:mlstring varc) (y:mlstring varc) =
  case (x,y) of
    (INL s1, INL s2) => fast_compare s1 s2
  | (INR c1, INR c2) => int_cmp c1 c2
  | (INL _, INR _) => LESS
  | (INR _, INL _) => GREATER
End

Theorem TotOrd_varc_compare:
  TotOrd varc_compare
Proof
  rw[totoTheory.TotOrd]
  >- (
    qmatch_goalsub_rename_tac`varc_compare x y = Equal`>>
    Cases_on`x`>>Cases_on`y`>>
    gvs[varc_compare_def]>>
    metis_tac[TotOrd_fast_compare,mlintTheory.TotOrd_int_cmp,totoTheory.TotOrd])
  >- (
    qmatch_goalsub_rename_tac`varc_compare x y = Greater`>>
    Cases_on`x`>>Cases_on`y`>>
    gvs[varc_compare_def]>>
    metis_tac[TotOrd_fast_compare,mlintTheory.TotOrd_int_cmp,totoTheory.TotOrd])>>
  qmatch_goalsub_rename_tac`varc_compare x z`>>qmatch_asmsub_rename_tac`varc_compare x y = Less`>>
  Cases_on`x`>>Cases_on`y`>>Cases_on`z`>>
  gvs[varc_compare_def]>>
  metis_tac[TotOrd_fast_compare,mlintTheory.TotOrd_int_cmp,totoTheory.TotOrd]
QED

(* Total order on (value, varc) pairs: the reif-cache keys *)
Definition int_varc_cmp_def:
  int_varc_cmp = pair_cmp int_cmp varc_compare
End

Theorem TotOrd_int_varc_cmp:
  TotOrd int_varc_cmp
Proof
  rw[int_varc_cmp_def]>>
  irule miscTheory.TotOrd_pair_cmp>>
  simp[TotOrd_varc_compare,mlintTheory.TotOrd_int_cmp]
QED

(* the (v,X) whose Ge resp. Eq flag definitions have been emitted *)
Datatype:
  enc_conf =
    <|
       ge : (int # mlstring varc) |-> unit
     ; eq : (int # mlstring varc) |-> unit
    |>
End

(* bijection 0, -1, 1, -2, 2,... ⇔ 0, 1, 2, 3, 4,... and its inverse next *)
Definition intnum_def:
  intnum (n: int) =
  if n < 0 then 2 * Num (-n) - 1
  else 2 * Num n
End

Definition numint_def:
  numint (n: num): int =
  if EVEN n then &((n + 1) DIV 2)
  else -&((n + 1) DIV 2)
End

Theorem numint_inj:
  numint m = numint n ⇒ m = n
Proof
  simp[numint_def]>>
  intLib.ARITH_TAC
QED

Theorem numint_intnum:
  numint (intnum x) = x
Proof
  simp[intnum_def,numint_def]>>
  intLib.ARITH_TAC
QED

Theorem intnum_numint:
  intnum (numint x) = x
Proof
  simp[intnum_def,numint_def]>>
  intLib.ARITH_TAC
QED

Definition lookup_ht_def:
  lookup_ht (k:mlstring varc) (n:int) (ht:(int # mlstring varc) |-> unit) =
  IS_SOME (FLOOKUP ht (n,k))
End

Definition insert_ht_def:
  insert_ht (k:mlstring varc) (n:int) (ht:(int # mlstring varc) |-> unit) =
  ht |+ ((n,k),())
End

(* lookup for when the given ge for a variable has been encoded *)
Definition has_ge_def:
  has_ge Y n ec = lookup_ht Y n ec.ge
End

Definition has_eq_def:
  has_eq Y n ec = lookup_ht Y n ec.eq
End

Definition good_reif_def:
  good_reif wb wi ec ⇔
  (∀Y n. has_ge Y n ec ⇒ (wb (INL (Ge Y n)) ⇔ varc wi Y ≥ n)) ∧
  (∀Y n. has_eq Y n ec ⇒ (wb (INL (Eq Y n)) ⇔
    wb (INL (Ge Y n)) ∧ ¬wb (INL (Ge Y (n + 1)))))
End

(* enc_rel, just a shorthand *)
Definition enc_rel_def:
  enc_rel wi es es' ec ec' ⇔
  (∀wb.
    EVERY (λx. iconstraint_sem (SND x) (wi,wb)) (append es) ∧
    good_reif wb wi ec ⇒
    good_reif wb wi ec') ∧
  ∀wb.
  good_reif wb wi ec ⇒
  (EVERY (λx. iconstraint_sem x (wi,wb)) es' ⇔
  EVERY (λx. iconstraint_sem (SND x) (wi,wb)) (append es))
End

Theorem enc_rel_Nil[simp]:
  enc_rel wi Nil [] ec ec
Proof
  rw[enc_rel_def]
QED

Theorem enc_rel_Append:
  enc_rel wi es xs ec ec' ∧
  enc_rel wi es' xs' ec' ec'' ⇒
  enc_rel wi (Append es es') (xs++xs') ec ec''
Proof
  rw[]>>
  fs[enc_rel_def]>>
  rw[]>>
  metis_tac[]
QED

Definition fold_cenc_def:
  (fold_cenc cenc [] ec = (Nil,ec)) ∧
  (fold_cenc cenc (x::xs) ec =
    let (ys,ec') = cenc x ec in
    let (yss,ec'') = fold_cenc cenc xs ec' in
    (Append ys yss, ec''))
End

Theorem enc_rel_fold_cenc:
  (∀h ec ys ec'.
    cf h ec = (ys, ec') ⇒
    enc_rel wi ys (f h) ec ec') ⇒
  ∀ls ec ys ec'.
  fold_cenc cf ls ec = (ys,ec') ⇒
  enc_rel wi ys
    (FLAT (MAP f ls)) ec ec'
Proof
  strip_tac>>
  Induct>>rw[fold_cenc_def]>>
  gvs[UNCURRY_EQ]>>
  metis_tac[enc_rel_Append]
QED

(***
  Dealing with ge / eq
***)
Definition add_ge_def:
  add_ge Y n ec =
  ec with ge := insert_ht Y n ec.ge
End

Definition add_eq_def:
  add_eq Y n ec =
  ec with eq := insert_ht Y n ec.eq
End

Theorem lookup_ht_insert_ht:
  lookup_ht X n (insert_ht Y m ht) ⇔ X = Y ∧ n = m ∨ lookup_ht X n ht
Proof
  rw[lookup_ht_def,insert_ht_def,FLOOKUP_UPDATE]>>
  metis_tac[]
QED

Theorem has_ge_add_ge[simp]:
  has_ge X n (add_ge Y m ec) ⇔
  X = Y ∧ n = m ∨
  has_ge X n ec
Proof
  rw[has_ge_def,add_ge_def,lookup_ht_insert_ht]
QED

Theorem has_ge_add_eq[simp]:
  has_ge X n (add_eq Y m ec) ⇔
  has_ge X n ec
Proof
  rw[has_ge_def,add_eq_def]
QED

Theorem has_eq_add_eq[simp]:
  has_eq X n (add_eq Y m ec) ⇔
  X = Y ∧ n = m ∨
  has_eq X n ec
Proof
  rw[has_eq_def,add_eq_def,lookup_ht_insert_ht]
QED

Theorem has_eq_add_ge[simp]:
  has_eq X n (add_ge Y m ec) ⇔
  has_eq X n ec
Proof
  rw[has_eq_def,add_ge_def]
QED

Type ciconstraint[pp] = ``:(mlstring, mlstring avar) iconstraint``
Type ann_ciconstraint[pp] = ``:mlstring option # (mlstring, mlstring avar) iconstraint``

(* Tool for sticking on annotations *)
Definition mk_annotate_def:
  (mk_annotate (_:mlstring list) ([]:ciconstraint list) = []) ∧
  (mk_annotate (x::xs) (y::ys) =
    (SOME x,y)::mk_annotate xs ys) ∧
  (mk_annotate [] ys =
    MAP (λy. (NONE,y)) ys)
End

Definition cencode_ge_def:
  cencode_ge bnd Y n ec =
  if has_ge Y n ec
  then (Nil, ec)
  else
    let ec = add_ge Y n ec in
    (cbimply_var bnd (INL (Ge Y n)) (encode_ge_aux Y n),ec)
End

Definition cencode_eq_def:
  cencode_eq bnd Y n ec =
  if has_eq Y n ec
  then (Nil, ec)
  else
    let ec = add_eq Y n ec in
    (cbimply_var bnd (INL (Eq Y n)) (encode_eq_aux Y n),ec)
End

Definition cencode_full_eq_def:
  cencode_full_eq bnd Y n ec =
  let
    (x1,ec') = cencode_ge bnd Y n ec;
    (x2,ec'') = cencode_ge bnd Y (n+1) ec';
    (x3,ec''') = cencode_eq bnd Y n ec''
  in
    (Append (Append x1 x2) x3, ec''')
End

Definition cencode_full_eqs_def:
  cencode_full_eqs bnd xs ec =
    fold_cenc
      (λXt ec. cencode_full_eq bnd (FST Xt) (SND Xt) ec) xs ec
End

Definition cencode_reif_gen_def:
  cencode_reif_gen bnd Zc ec =
    case Zc of
    (Z, Equal, v) => cencode_full_eq bnd Z v ec
  | (Z, NotEqual, v) => cencode_full_eq bnd Z v ec
  | (Z, Lexop GreaterEqual, v) => cencode_ge bnd Z v ec
  | (Z, Lexop GreaterThan, v) => cencode_ge bnd Z (v + 1) ec
  | (Z, Lexop LessEqual, v) => cencode_ge bnd Z (v + 1) ec
  | (Z, Lexop LessThan, v) => cencode_ge bnd Z v ec
End

Definition cencode_eq_grid_def:
  cencode_eq_grid bnd Xs vs ec =
    fold_cenc (λv ec.
      fold_cenc (λX ec. cencode_full_eq bnd X v ec) Xs ec) vs ec
End

Definition cencode_in_grid_def:
  cencode_in_grid bnd cs ec =
    fold_cenc (λc ec.
      fold_cenc (λX ec. cencode_full_eq bnd X (FST c) ec) (SND c) ec) cs ec
End

(* TODO: lemmas *)
Theorem iSUM_FILTER:
  iSUM (MAP (b2i o P) ls) = &(LENGTH $ FILTER P ls)
Proof
  Induct_on ‘ls’>>
  rw[iSUM_def]>>
  intLib.ARITH_TAC
QED

Theorem LENGTH_FILTER_two:
  ∀l. 2 ≤ LENGTH (FILTER P l) ⇔
  ∃i j. i < LENGTH l ∧ j < LENGTH l ∧ i ≠ j ∧ P (EL i l) ∧ P (EL j l)
Proof
  Induct>-rw[]>>
  qx_gen_tac`h`>>qmatch_goalsub_rename_tac`h::l`>>rw[]
  >- (
    `2 ≤ SUC (LENGTH (FILTER P l)) ⇔ ∃k. k < LENGTH l ∧ P (EL k l)`
      by (`2 ≤ SUC (LENGTH (FILTER P l)) ⇔ FILTER P l ≠ []`
            by (Cases_on`FILTER P l`>>simp[])>>
          simp[FILTER_EQ_NIL,NOT_EVERY,EXISTS_MEM,MEM_EL,PULL_EXISTS]>>
          metis_tac[])>>
    simp[]>>eq_tac>>rw[]
    >- (qmatch_assum_rename_tac`k < LENGTH l`>>qexistsl_tac[`0`,`SUC k`]>>simp[])>>
    qmatch_assum_rename_tac`i ≠ j`>>
    Cases_on`i`>>gvs[]
    >- (Cases_on`j`>>gvs[]>>metis_tac[])>>
    metis_tac[])>>
  eq_tac>>rw[]
  >- (qmatch_assum_rename_tac`i ≠ j`>>qexistsl_tac[`SUC i`,`SUC j`]>>simp[])>>
  qmatch_assum_rename_tac`i ≠ j`>>
  Cases_on`i`>>Cases_on`j`>>gvs[]>>
  metis_tac[]
QED

Theorem iSUM_MAP_b2i_bound:
  0 ≤ iSUM (MAP (λp. b2i (f p)) ls) ∧
  iSUM (MAP (λp. b2i (f p)) ls) ≤ &LENGTH ls
Proof
  Induct_on`ls`>>rw[iSUM_def,oneline b2i_def]>>
  intLib.ARITH_TAC
QED

Theorem add_ge_flip[local]:
  (a + x ≥ y ⇔
  y - (a:int) ≤ x)
Proof
  intLib.ARITH_TAC
QED

Theorem iSUM_MAP_b2i_ge_1[simp]:
  ∀ls.
  iSUM (MAP (λp. b2i (f p)) ls) ≥ 1 ⇔
  ∃x. MEM x ls ∧ f x
Proof
  Induct_on`ls`>>
  rw[iSUM_def]>>
  rw[Once (oneline b2i_def)]
  >- (
    simp[add_ge_flip]>>
    metis_tac[iSUM_MAP_b2i_bound])>>
  metis_tac[]
QED

Theorem iSUM_MAP_b2i_ge_LENGTH[simp]:
  ∀ls.
  iSUM (MAP (λp. b2i (f p)) ls) ≥ &LENGTH ls ⇔
  (∀x. MEM x ls ⇒ f x)
Proof
  Induct_on`ls`>>
  rw[iSUM_def]>>
  rw[Once (oneline b2i_def)]
  >- (
    fs[add_ge_flip,ADD1,integerTheory.int_ge]>>
    simp[GSYM integerTheory.INT_ADD,int_arithTheory.elim_minus_ones]>>
    metis_tac[])>>
  assume_tac iSUM_MAP_b2i_bound>>
  simp[SF DNF_ss]>>
  intLib.ARITH_TAC
QED

(* domain of X given by bnd (as a list) *)
Definition domlist_def:
  domlist bnd (X:'a varc) =
  case X of
    INL vX =>
      (let
        (lb, ub) = bnd vX
      in
        if ub < lb
        then []
        else GENLIST (λn. &n + lb) (Num (ub - lb) + 1))
  | INR cX => [cX]
End

Theorem MEM_domlist:
  valid_assignment bnd wi ⇒
  MEM (varc wi X) (domlist bnd X)
Proof
  Cases_on ‘X’>>
  rw[domlist_def,valid_assignment_def,varc_def]>>
  rename1 ‘bnd x’>>
  namedCases_on ‘bnd x’ ["q r"]>>
  rw[MEM_GENLIST]>>
  res_tac
  >-intLib.ARITH_TAC>>
  qexists ‘Num (wi x - q)’>>
  intLib.ARITH_TAC
QED

Definition numset_to_intlist_def:
  numset_to_intlist t = MAP (numint o FST) $ toSortedAList t
End

Theorem ALL_DISTINCT_numset_to_intlist:
  ALL_DISTINCT $ numset_to_intlist t
Proof
  simp[numset_to_intlist_def,GSYM MAP_MAP_o]>>
  irule ALL_DISTINCT_MAP_INJ>>
  simp[ALL_DISTINCT_MAP_FST_toSortedAList,numint_inj]
QED

(* Union of all int values in domains of Xs *)
Definition union_dom_def:
  union_dom bnd Xs =
  numset_to_intlist $ FOLDL union LN $
    MAP (λX. list_to_num_set $ MAP intnum $ domlist bnd X) Xs
End

Theorem MEM_numset_to_intlist:
  MEM x (numset_to_intlist ns) ⇔
  intnum x ∈ domain ns
Proof
  rw[numset_to_intlist_def,GSYM MAP_MAP_o,MEM_MAP,EXISTS_PROD,
    MEM_toSortedAList,domain_lookup]>>
  metis_tac[intnum_numint,numint_intnum]
QED

Theorem domain_FOLDL_union:
  ∀ls t.
  x ∈ domain (FOLDL union t ls) ⇔
  x ∈ domain t ∨ ∃ns. ns ∈ set ls ∧ x ∈ domain ns
Proof
  Induct>>rw[]>>
  metis_tac[]
QED

Theorem EVERY_MEM_union_dom:
  valid_assignment bnd wi ⇒
  EVERY (λX. MEM (varc wi X) (union_dom bnd Xs)) Xs
Proof
  rw[EVERY_MEM,union_dom_def,MEM_numset_to_intlist,domain_FOLDL_union]>>
  simp[MEM_MAP,PULL_EXISTS,domain_list_to_num_set]>>
  metis_tac[MEM_domlist]
QED

Theorem ALL_DISTINCT_union_dom:
  ALL_DISTINCT $ union_dom bnd Xs
Proof
  simp[union_dom_def,ALL_DISTINCT_numset_to_intlist]
QED

Definition false_constr_def:
  false_constr = (([], [], 1i):ciconstraint)
End

Definition cfalse_constr_def:
  cfalse_constr = (List [(SOME («BAD_INPUT»), false_constr)])
End

Theorem iconstraint_sem_false_constr[simp]:
  ¬iconstraint_sem false_constr w
Proof
  Cases_on`w`>>EVAL_TAC
QED

Theorem enc_rel_cfalse_constr[simp]:
  enc_rel wi cfalse_constr [false_constr] ec ec
Proof
  rw[enc_rel_def,cfalse_constr_def]
QED

Theorem enc_rel_List_refl_1:
  enc_rel wi (List [(ann,c)]) [c] ec ec
Proof
  rw[enc_rel_def]
QED

Theorem EVERY_SND_mk_annotate[simp]:
  ∀ann ls.
  EVERY (λx. iconstraint_sem (SND x) (wi,wb)) (mk_annotate ann ls) ⇔
  EVERY (λx. iconstraint_sem x (wi,wb)) ls
Proof
  ho_match_mp_tac mk_annotate_ind>>
  rw[mk_annotate_def]>>
  simp[EVERY_MAP]
QED

Theorem enc_rel_List_mk_annotate:
  enc_rel wi (List (mk_annotate ann ls)) ls ec ec
Proof
  rw[enc_rel_def]
QED

Overload abstr = ``\ls. MAP SND (append ls)``;
Overload abstrl = ``\ls. MAP SND ls``;

Definition cimply_var_n_def:
  cimply_var_n bnd x cc n =
  List
  [(SOME (format_var x ^ «[f][» ^ n ^ «]»),
    (imply_bit bnd (Pos x) cc))]
End

(* cbimply_var with a disambiguating index n on the annotation *)
Definition cbimply_var_n_def:
  cbimply_var_n bnd x cc n =
  let fmt = format_var x in
  List
  [(SOME (fmt ^ «[f][» ^ n ^ «]»),
    (imply_bit bnd (Pos x) cc));
   (SOME (fmt ^ «[r][» ^ n ^ «]»),
    (bits_imply bnd [Pos x] cc))]
End

Theorem abstr_cimply_var[simp]:
  abstr (cimply_var bnd v c) =
  [imply_bit bnd (Pos v) c]
Proof
  rw[cimply_var_def]
QED

Theorem abstr_cimply_var_n[simp]:
  abstr (cimply_var_n bnd v c n) =
  [imply_bit bnd (Pos v) c]
Proof
  rw[cimply_var_n_def]
QED

Theorem abstr_cbimply_var[simp]:
  abstr (cbimply_var bnd v c) =
  REVERSE (bimply_bit bnd (Pos v) c)
Proof
  rw[cbimply_var_def,bimply_bit_def]
QED

Theorem abstr_cbimply_var_n[simp]:
  abstr (cbimply_var_n bnd v c n) =
  REVERSE (bimply_bit bnd (Pos v) c)
Proof
  rw[cbimply_var_n_def,bimply_bit_def]
QED

Theorem abstr_cvar_imply[simp]:
  abstr (cvar_imply bnd v c) =
  [bits_imply bnd [Pos v] c]
Proof
  rw[cvar_imply_def]
QED

Theorem abstr_cnvar_imply[simp]:
  abstr (cnvar_imply bnd v c) =
  [bits_imply bnd [Neg v] c]
Proof
  rw[cnvar_imply_def]
QED

Theorem EVERY_SND:
  EVERY (\x. f (SND x)) ls =
  EVERY (\x. f x) (MAP SND ls)
Proof
  rw[EVERY_MAP]
QED

Theorem enc_rel_encode_ge:
  valid_assignment bnd wi ∧
  cencode_ge bnd X t ec = (x1,ec') ⇒
  enc_rel wi x1 (encode_ge bnd X t) ec ec'
Proof
  rw[cencode_ge_def]
  >-
    rw[enc_rel_def,good_reif_def]>>
  rw[enc_rel_def,good_reif_def]>>
  gvs[EVERY_SND]>>
  metis_tac[]
QED

Theorem enc_rel_encode_eq:
  valid_assignment bnd wi ∧
  cencode_eq bnd X t ec = (x1,ec') ⇒
  enc_rel wi x1 (encode_eq bnd X t) ec ec'
Proof
  rw[cencode_eq_def]
  >- (
    rw[enc_rel_def,good_reif_def]>>
    simp[encode_eq_def,iconstraint_sem_def])>>
  rw[enc_rel_def,good_reif_def]>>
  gs[EVERY_SND,encode_eq_sem]>>
  simp[encode_eq_def,iconstraint_sem_def]
QED

Theorem enc_rel_encode_full_eq:
  valid_assignment bnd wi ∧
  cencode_full_eq bnd X t ec = (x1,ec') ⇒
  enc_rel wi x1 (encode_full_eq bnd X t) ec ec'
Proof
  rw[cencode_full_eq_def,encode_full_eq_def]>>
  gvs[UNCURRY_EQ]>>
  irule enc_rel_Append>>
  irule_at Any enc_rel_encode_eq>>
  simp[]>> first_x_assum $ irule_at Any>>
  irule enc_rel_Append>>
  metis_tac[enc_rel_encode_ge]
QED

Theorem enc_rel_cencode_full_eqs:
  valid_assignment bnd wi ∧
  cencode_full_eqs bnd l ec = (es,ec') ⇒
  enc_rel wi es (FLAT (MAP (λ(X,v). encode_full_eq bnd X v) l)) ec ec'
Proof
  rw[cencode_full_eqs_def]>>
  irule enc_rel_fold_cenc>>
  first_x_assum (irule_at Any)>>
  rw[]>>pairarg_tac>>gvs[enc_rel_encode_full_eq]
QED

Theorem enc_rel_encode_in_grid:
  valid_assignment bnd wi ∧ cencode_in_grid bnd cs ec = (es,ec') ⇒
  enc_rel wi es (encode_in_grid bnd cs) ec ec'
Proof
  rw[cencode_in_grid_def,encode_in_grid_def]>>
  irule enc_rel_fold_cenc>>
  first_x_assum (irule_at Any)>>
  rw[]>>
  irule enc_rel_fold_cenc>>
  first_x_assum (irule_at Any)>>
  metis_tac[enc_rel_encode_full_eq]
QED

Theorem enc_rel_encode_reif_gen:
  valid_assignment bnd wi ∧ cencode_reif_gen bnd Zc ec = (x1,ec') ⇒
  enc_rel wi x1 (encode_reif_gen bnd Zc) ec ec'
Proof
  simp[cencode_reif_gen_def]>>
  every_case_tac>>
  simp[encode_reif_gen_def,enc_rel_encode_ge,
    enc_rel_encode_eq,enc_rel_encode_full_eq]
QED

Theorem enc_rel_encode_eq_grid:
  valid_assignment bnd wi ∧ cencode_eq_grid bnd Xs vs ec = (x1,ec') ⇒
  enc_rel wi x1 (encode_eq_grid bnd Xs vs) ec ec'
Proof
  simp[cencode_eq_grid_def,encode_eq_grid_def]>>
  rw[]>>
  pop_assum mp_tac>>
  qmatch_goalsub_abbrev_tac
    ‘fold_cenc cf _ _ = _ ⇒ enc_rel _ _ (FLAT (MAP f _)) _ _’>>
  rename1 ‘fold_cenc _ ls _’>>
  qid_spec_tac ‘ec'’>>
  qid_spec_tac ‘x1’>>
  qid_spec_tac ‘ec’>>
  qid_spec_tac ‘ls’>>
  ho_match_mp_tac enc_rel_fold_cenc>>
  simp[Abbr‘cf’,Abbr‘f’]>>
  strip_tac>>
  qmatch_goalsub_abbrev_tac
    ‘fold_cenc cf _ _ = _ ⇒ enc_rel _ _ (FLAT (MAP f _)) _ _’>>
  qid_spec_tac ‘Xs’>>
  ho_match_mp_tac enc_rel_fold_cenc>>
  simp[Abbr‘cf’,Abbr‘f’]>>
  metis_tac[enc_rel_encode_full_eq]
QED

Definition init_ec_def:
  init_ec = <| ge := FEMPTY ; eq := FEMPTY |>
End

Theorem lookup_ht_empty[simp]:
  ¬lookup_ht k n FEMPTY
Proof
  rw[lookup_ht_def]
QED

Theorem enc_rel_abstr[simp]:
  enc_rel wi ls (abstr ls) ec ec
Proof
  rw[enc_rel_def,EVERY_MAP]
QED

Definition mk_name_def:
  mk_name name tag =
  «c[» ^ name ^ «][» ^ tag ^ «]»
End

Theorem enc_rel_List_refl_mul:
  set ls' = set $ (abstrl ls) ⇒
  enc_rel wi (List ls) ls' ec ec
Proof
  rw[enc_rel_def]>>
  fs[EVERY_MEM,EXTENSION,MEM_MAP]>>
  metis_tac[]
QED

Theorem enc_rel_abstr_cong:
  set ls' = set $ (abstr ls) ⇒
  enc_rel wi ls ls' ec ec
Proof
  rw[enc_rel_def]>>
  fs[EVERY_MEM,EXTENSION,MEM_MAP]>>
  metis_tac[]
QED

Theorem enc_rel_cbimply_var:
  enc_rel wi (cbimply_var bnd x cc) (REVERSE (bimply_bit bnd (Pos x) cc)) ec ec
Proof
  irule enc_rel_abstr_cong>>simp[]
QED

(* at least one over literals.
  We define the raw version and abstract over it. *)
Definition at_least_one_def:
  at_least_one ls = ([], MAP (λl. (1,l)) ls, 1)
End

Definition cat_least_one_def:
  cat_least_one name pref ls =
    List [
      (SOME (mk_name name (pref ^ «al1»)),
        at_least_one ls)]
End

Theorem at_least_one_sem[simp]:
  iconstraint_sem (at_least_one ls) (wi,wb) ⇔
  ∃l. MEM l ls ∧ lit wb l
Proof
  rw[iconstraint_sem_def,at_least_one_def,eval_lin_term_def]>>
  simp[MAP_MAP_o,o_DEF]
QED

(* encodes f ⇔ some X in Xs takes v *)
Definition cencode_some_eq_def:
  cencode_some_eq bnd f Xs v =
  cbimply_var bnd f (at_least_one $ MAP (λX. Pos (INL (Eq X v))) Xs)
End

Definition encode_some_eq_def:
  encode_some_eq bnd f Xs v =
  abstr $ cencode_some_eq bnd f Xs v
End

Theorem encode_some_eq_sem:
  valid_assignment bnd wi ⇒
  (EVERY (λx. iconstraint_sem x (wi,wb)) (encode_some_eq bnd f Xs v) ⇔
  (wb f ⇔ ∃X. MEM X Xs ∧ wb (INL (Eq X v))))
Proof
  strip_tac>>
  simp[encode_some_eq_def,cencode_some_eq_def,EVERY_REVERSE,MEM_MAP,
    PULL_EXISTS]>>
  metis_tac[]
QED

Theorem abstr_cat_least_one[simp]:
  abstr (cat_least_one name pref ls) = [at_least_one ls]
Proof
  rw[cat_least_one_def]
QED

(* at most one over literals.
  We define the raw version and abstract over it. *)
Definition at_most_one_def:
  at_most_one ls = ([], MAP (λl. (-1,l)) ls, -1)
End

Definition cat_most_one_def:
  cat_most_one name pref ls =
    List [
      (SOME (mk_name name (pref ^ «am1»)),
        at_most_one ls)]
End

Theorem at_most_one_sem[simp]:
  iconstraint_sem (at_most_one ls) (wi,wb) ⇔
  iSUM (MAP (b2i o lit wb) ls) ≤ 1
Proof
  rw[iconstraint_sem_def,at_most_one_def,eval_lin_term_def]>>
  simp[MAP_MAP_o,o_DEF,iSUM_MAP_lin_const ]>>
  intLib.ARITH_TAC
QED

Theorem abstr_cat_most_one[simp]:
  abstr (cat_most_one name pref ls) = [at_most_one ls]
Proof
  rw[cat_most_one_def]
QED

(* Proof-only integer variables encoded in binary: upper-bounded naturals
   (0 ≤ n < UB), each with enough bits to fit UB.  Reusable. *)

(* a * (Σ As) + b * (Σ Bs) ≥ c, where As,Bs are weighted-literal sums *)
Definition mk_constraint_ge_bin_def[simp]:
  mk_constraint_ge_bin (a:int) As (b:int) Bs (c:int) =
  ([],
  MAP (λ(ai,li). (a * ai, li)) As ++
    MAP (λ(bi,li). (b * bi, li)) Bs,
  c)
End

(* Σ As ≥ lbnd *)
Definition mk_lbnd_bin_def[simp]:
  mk_lbnd_bin As lbnd =
  mk_constraint_ge_bin 1 As 0 [] lbnd
End

(* Σ As ≤ ubnd *)
Definition mk_ubnd_bin_def[simp]:
  mk_ubnd_bin As ubnd =
  mk_constraint_ge_bin (-1) As 0 [] (-ubnd)
End

(* the pair of constraints [Σ As ≥ lbnd; Σ As ≤ ubnd] *)
Definition mk_bounds_bin_def[simp]:
  mk_bounds_bin As lbnd ubnd =
  [mk_lbnd_bin As lbnd;mk_ubnd_bin As ubnd]
End

(* Generates the sum-of-bits sequence for an
  upper bounded number (<= n)
  name[p,b0] + 2 * name[p,b1]  + ... *)
Definition ub_num_def:
  ub_num name (p:num) (n:num) =
  MAPi (λi c. (&c, Pos $ neiv name p i (SOME «bin»)))
    (pow2_list (LENGTH (bits_of_num n)))
End

Theorem ub_num_GENLIST:
  ub_num name p n =
  let h = LENGTH (bits_of_num n) in
  GENLIST (λi. (&(2**i),
    Pos $ neiv name p i (SOME «bin»))) h
Proof
  simp[ub_num_def,MAPi_pow2_list]
QED

Theorem ub_num_num_of_bits:
  eval_lin_term wb (ub_num name p n) =
  &num_of_bits (GENLIST (λi.
    wb (neiv name p i (SOME «bin»))) (LENGTH (bits_of_num n)))
Proof
  rw[num_of_bits_GENLIST,ub_num_GENLIST,eval_lin_term_def,MAP_GENLIST,o_DEF]
QED

Theorem ub_num_neg:
  eval_lin_term wb (MAP (λ(ai,li). (-1 * ai,li)) (ub_num name p n)) =
  -eval_lin_term wb (ub_num name p n)
Proof
  simp[eval_lin_term_def,ub_num_GENLIST,MAP_GENLIST,o_DEF]>>
  simp[GSYM MAP_COUNT_LIST,GSYM integerTheory.INT_MUL_ASSOC,
    iSUM_MAP_lin_const]>>
  rename1‘-1 * a’>>
  simp[GSYM integerTheory.INT_NEG_MINUS1]
QED

(* encodes (weighted sum of the (coeff,atom) list CBs) ≤ Y, and also ≥ Y when both *)
Definition encode_wbitsum_def:
  encode_wbitsum both CBs Y =
  case Y of
    INL vY =>
      (if both then [([(-1i, vY)], MAP (λ(c,b). (c:int, Pos b)) CBs, 0i)] else []) ++
      [([(1i, vY)], MAP (λ(c,b). (-c, Pos b)) CBs, 0i)]
  | INR cY =>
      (if both then [([], MAP (λ(c,b). (c:int, Pos b)) CBs, cY)] else []) ++
      [([], MAP (λ(c,b). (-c, Pos b)) CBs, -cY)]
End

Theorem iSUM_MAP_eval_term_wbitsum_pos[local]:
  ∀CBs wb. iSUM (MAP (eval_term wb) (MAP (λ(c,b). (c:int, Pos b)) CBs)) =
          iSUM (MAP (λ(c,b). c * b2i (wb b)) CBs)
Proof
  Induct_on ‘CBs’>>rw[iSUM_def]>>
  rpt strip_tac>>
  qmatch_goalsub_rename_tac ‘eval_term wb (_ h)’>>
  Cases_on ‘h’>>rw[iSUM_def]
QED

Theorem iSUM_MAP_eval_term_wbitsum_neg[local]:
  ∀CBs wb. iSUM (MAP (eval_term wb) (MAP (λ(c,b). (-c:int, Pos b)) CBs)) =
          - iSUM (MAP (λ(c,b). c * b2i (wb b)) CBs)
Proof
  Induct_on ‘CBs’>>rw[iSUM_def]>>
  rpt strip_tac>>
  qmatch_goalsub_rename_tac ‘eval_term wb (_ h)’>>
  Cases_on ‘h’>>rw[iSUM_def]>>
  pop_assum kall_tac>>
  intLib.ARITH_TAC
QED

Theorem encode_wbitsum_sem:
  EVERY (λx. iconstraint_sem x (wi,wb)) (encode_wbitsum both CBs Y) ⇔
  iSUM (MAP (λ(c,b). c * b2i (wb b)) CBs) ≤ varc wi Y ∧
  (both ⇒ varc wi Y ≤ iSUM (MAP (λ(c,b). c * b2i (wb b)) CBs))
Proof
  Cases_on ‘Y’>>Cases_on ‘both’>>
  simp[encode_wbitsum_def,varc_def,iconstraint_sem_def,eval_ilin_term_def,
    eval_lin_term_def,eval_iterm_def,iSUM_def,iSUM_MAP_eval_term_wbitsum_pos,
    iSUM_MAP_eval_term_wbitsum_neg]>>
  intLib.ARITH_TAC
QED

(* encodes (sum of the bitlist Bs) = Y *)
Definition encode_bitsum_def:
  encode_bitsum Bs Y = encode_wbitsum T (MAP (λb. (1i,b)) Bs) Y
End

Theorem encode_bitsum_sem:
  valid_assignment bnd wi ⇒
  (EVERY (λx. iconstraint_sem x (wi,wb)) (encode_bitsum Bs Y) ⇔
  iSUM $ MAP (b2i o wb) Bs = varc wi Y)
Proof
  simp[encode_bitsum_def,encode_wbitsum_sem,MAP_MAP_o,o_DEF,
    integerTheory.INT_LE_ANTISYM]
QED

Definition cencode_wbitsum_def:
  cencode_wbitsum both CBs Y name pref =
  List
    (mk_annotate
      ((if both then [mk_name name (pref ^ «ge»)] else []) ++
       [mk_name name (pref ^ «le»)])
      (encode_wbitsum both CBs Y))
End

Theorem enc_rel_cencode_wbitsum[simp]:
  enc_rel wi (cencode_wbitsum both CBs Y name pref) (encode_wbitsum both CBs Y)
    ec ec
Proof
  simp[cencode_wbitsum_def,enc_rel_List_mk_annotate]
QED

Definition cencode_bitsum_def:
  cencode_bitsum Bs Y name pref =
  cencode_wbitsum T (MAP (λb. (1i,b)) Bs) Y name pref
End

Theorem enc_rel_cencode_bitsum[simp]:
  enc_rel wi (cencode_bitsum Bs Y name pref) (encode_bitsum Bs Y) ec ec
Proof
  simp[cencode_bitsum_def,encode_bitsum_def]
QED

(* Flatten a list of app lists *)
Definition flat_app_def:
  flat_app ls = FOLDR Append Nil ls
End

Theorem abstr_flat_app[simp]:
  abstr (flat_app ls) =
    FLAT (MAP abstr ls)
Proof
  `∀acc. abstr (FOLDR Append acc ls) = FLAT (MAP abstr ls) ++ abstr acc` by
    (Induct_on`ls`>>rw[flat_app_def])>>
  simp[flat_app_def]
QED

Theorem append_flat_app:
  append (flat_app ls) = FLAT (MAP append ls)
Proof
  `∀acc. append (FOLDR Append acc ls) = FLAT (MAP append ls) ++ append acc` by
    (Induct_on `ls` >> rw[append_thm])>>
  simp[flat_app_def,append_thm]
QED

(* nub, tracking the values already kept in a finite map *)
Definition nub_int_aux_def:
  nub_int_aux [] = (FEMPTY : int |-> unit, []) ∧
  nub_int_aux ((x:int)::xs) =
    let (seen,ys) = nub_int_aux xs in
    if IS_SOME (FLOOKUP seen x) then (seen,ys) else (seen |+ (x,()), x::ys)
End

Definition nub_int_def:
  nub_int xs = SND (nub_int_aux xs)
End

Theorem nub_int_aux_nub[local]:
  ∀xs. FDOM (FST (nub_int_aux xs)) = set xs ∧ SND (nub_int_aux xs) = nub xs
Proof
  Induct>>simp[nub_int_aux_def,nub_def]>>
  qx_gen_tac ‘x’>>qmatch_goalsub_rename_tac ‘x INSERT set xs’>>
  pairarg_tac>>gvs[FLOOKUP_DEF]>>
  Cases_on ‘MEM x xs’>>gvs[ABSORPTION_RWT]
QED

Theorem nub_int_nub:
  nub_int xs = nub xs
Proof
  simp[nub_int_def,nub_int_aux_nub]
QED

Theorem abstrl_mk_annotate[simp]:
  ∀ls ys.
  abstrl (mk_annotate ls ys) = ys
Proof
  ho_match_mp_tac mk_annotate_ind>>
  rw[mk_annotate_def]>>
  simp[MAP_MAP_o,o_DEF]
QED

Theorem abstr_cencode_wbitsum[simp]:
  abstr (cencode_wbitsum both CBs Y name pref) = encode_wbitsum both CBs Y
Proof
  simp[cencode_wbitsum_def]
QED

Theorem abstr_cencode_bitsum[simp]:
  abstr (cencode_bitsum Bs Y name pref) = encode_bitsum Bs Y
Proof
  simp[cencode_bitsum_def,encode_bitsum_def]
QED

(* the row lo ≤ X, labelled lbl, omitted when X's declared bounds imply it *)
Definition cmk_lb_def:
  cmk_lb bnd lbl X lo =
  if FST (varc_bnd bnd X) < lo
  then List [(SOME lbl, mk_constraint_one_ge 1 X lo)]
  else Nil
End

(* the row X ≤ hi, labelled lbl, omitted when X's declared bounds imply it *)
Definition cmk_ub_def:
  cmk_ub bnd lbl X hi =
  if hi < SND (varc_bnd bnd X)
  then List [(SOME lbl, mk_constraint_one_ge (-1) X (-hi))]
  else Nil
End

Theorem cmk_lb_sem:
  valid_assignment bnd wi ⇒
  (EVERY (λx. iconstraint_sem x (wi,wb)) (abstr (cmk_lb bnd lbl X lo)) ⇔
   lo ≤ varc wi X)
Proof
  strip_tac>>
  drule_then (qspec_then`X`strip_assume_tac) varc_bnd_valid>>
  rw[cmk_lb_def]>>
  intLib.ARITH_TAC
QED

Theorem cmk_ub_sem:
  valid_assignment bnd wi ⇒
  (EVERY (λx. iconstraint_sem x (wi,wb)) (abstr (cmk_ub bnd lbl X hi)) ⇔
   varc wi X ≤ hi)
Proof
  strip_tac>>
  drule_then (qspec_then`X`strip_assume_tac) varc_bnd_valid>>
  rw[cmk_ub_def]>>
  intLib.ARITH_TAC
QED

(* lb ≤ X ≤ ub for every X of Xs, labelled pref<i+1>_lb / pref<i+1>_ub;
   rows the declared bounds imply are omitted *)
Definition cmk_bounds_all_def:
  cmk_bounds_all bnd name pref Xs lb ub =
  flat_app
    (MAPi
      (λi X.
        let tag = pref ^ toString (i+1) in
        Append (cmk_lb bnd (mk_name name (tag ^ «_lb»)) X lb)
               (cmk_ub bnd (mk_name name (tag ^ «_ub»)) X ub)) Xs)
End

Theorem cmk_bounds_all_sem:
  valid_assignment bnd wi ⇒
  (EVERY (λx. iconstraint_sem x (wi,wb))
    (abstr (cmk_bounds_all bnd name pref Xs lb ub)) ⇔
  (∀X. MEM X Xs ⇒
    varc wi X ≥ lb ∧ varc wi X ≤ ub))
Proof
  strip_tac>>
  rw[cmk_bounds_all_def,EVERY_FLAT]>>
  simp[Once EVERY_MEM,MEM_MAPi]>>
  simp[PULL_EXISTS,append_thm,cmk_lb_sem,cmk_ub_sem,MEM_EL,integerTheory.int_ge]
QED

(* offset ≤ Y ≤ offset + n - 1, labelled atag^lb / atag^ub; rows the declared
   bounds imply are omitted *)
Definition cencode_proper_index_def:
  cencode_proper_index bnd Yi n name atag =
  let (Y,offset) = Yi in
  Append (cmk_lb bnd (mk_name name (atag ^ «lb»)) Y offset)
         (cmk_ub bnd (mk_name name (atag ^ «ub»)) Y (offset + n - 1))
End

Theorem cencode_proper_index_sem_1:
  valid_assignment bnd wi ∧
  0 ≤ varc wi Y − offset ∧
  Num (varc wi Y − offset) < n ⇒
  EVERY (λx. iconstraint_sem x (wi,reify_avar cs wi))
    (abstr (cencode_proper_index bnd (Y,offset) (&n) name atag))
Proof
  strip_tac>>
  simp[cencode_proper_index_def,append_thm,cmk_lb_sem,cmk_ub_sem]>>
  intLib.ARITH_TAC
QED

Theorem cencode_proper_index_sem_2:
  valid_assignment bnd wi ∧
  EVERY (λx. iconstraint_sem x (wi,wb))
    (abstr (cencode_proper_index bnd (Y,offset) (&len) name atag)) ⇒
  0 ≤ varc wi Y − offset ∧ Num (varc wi Y − offset) < len
Proof
  strip_tac>>
  qpat_x_assum ‘EVERY _ _’ mp_tac>>
  simp[cencode_proper_index_def,append_thm,cmk_lb_sem,cmk_ub_sem]>>
  intLib.ARITH_TAC
QED

(* Linear rows over Σ ci·Xi and Y: an equality as two labelled rows, and a
   comparison ≥, >, ≤ or < as one row, optionally reified *)

Definition cmk_lin_eq_def[simp]:
  cmk_lin_eq name pref cXs Y =
  [
    (SOME (mk_name name (pref ^ «ge»)), mk_lin_ge cXs Y);
    (SOME (mk_name name (pref ^ «le»)), mk_lin_le cXs Y)
  ]
End

(* this encompasses ≥, >, ≤, < *)
Definition encode_lin_lex_def:
  encode_lin_lex cmp cXs Y =
  case cmp of
    GreaterEqual => mk_lin_ge cXs Y
  | GreaterThan  => mk_lin_gt cXs Y
  | LessEqual    => mk_lin_le cXs Y
  | LessThan     => mk_lin_lt cXs Y
End

Theorem encode_lin_lex_cmpop_val:
  (iconstraint_sem (encode_lin_lex cmp cXs Y) (wi,wb) ⇔
  cmpop_val (Lexop cmp) (eval_iclin_term wi cXs) (varc wi Y))
Proof
  rw[cmpop_val_def,encode_lin_lex_def]>>
  every_case_tac>>
  simp[eval_iclin_term_CONS]>>
  intLib.ARITH_TAC
QED

Definition encode_lin_order_cmpops_def:
  encode_lin_order_cmpops bnd Zr cmp cXs Y =
  let constr = encode_lin_lex cmp cXs Y
  in
    case Zr of
      NONE => [constr]
    | SOME (INL Zc) =>
      encode_reif_gen bnd Zc ++
      [bits_imply bnd [reif_gen Zc] constr]
    | SOME (INR Zc) =>
      encode_reif_gen bnd Zc ++
      bimply_bits bnd [reif_gen Zc] constr
End

Theorem encode_lin_order_cmpops_sem_1:
  valid_assignment bnd wi ∧
  reify_sem Zr wi (cmpop_val (Lexop cmp) (eval_iclin_term wi cXs) (varc wi Y)) ⇒
  EVERY (λx. iconstraint_sem x (wi,reify_avar cs wi))
    (encode_lin_order_cmpops bnd Zr cmp cXs Y)
Proof
  rw[encode_lin_order_cmpops_def]>>
  every_case_tac
  >-(
    rw[encode_lin_lex_def]>>
    every_case_tac>>
    fs[reify_sem_def,cmpop_val_def,eval_iclin_term_CONS]>>
    intLib.ARITH_TAC)>>
  rename1 ‘reif_gen z’>>
  PairCases_on ‘z’>>
  simp[EVERY_APPEND,reify_avar_def,reify_reif_def,
    encode_reif_gen_sem,lit_reify_avar_reif_gen]>>
  simp[encode_lin_lex_cmpop_val]>>
  fs[reify_sem_def]
QED

Theorem encode_lin_order_cmpops_sem_2:
  valid_assignment bnd wi ∧
  EVERY (λx. iconstraint_sem x (wi,wb))
    (encode_lin_order_cmpops bnd Zr cmp cXs Y) ⇒
  reify_sem Zr wi (cmpop_val (Lexop cmp) (eval_iclin_term wi cXs) (varc wi Y))
Proof
  rw[encode_lin_order_cmpops_def]>>
  every_case_tac>>
  simp[reify_sem_def]
  >-(
    fs[encode_lin_lex_def,cmpop_val_def]>>
    every_case_tac>>
    gs[iconstraint_sem_def,eval_iclin_term_CONS]>>
    intLib.ARITH_TAC)>>
  every_case_tac>>
  gvs[EVERY_APPEND]>>
  metis_tac[encode_lin_lex_cmpop_val,encode_reif_gen_sem_lit]
QED

Definition cencode_lin_order_cmpops_def:
  cencode_lin_order_cmpops bnd Zr cmp cXs Y name ec =
  let constr = encode_lin_lex cmp cXs Y
  in
    case Zr of
      NONE =>
      (List [
        (SOME («c[» ^ name ^ «]»), constr)], ec)
    | SOME (INL Zc) =>
      let
        (e,ec') = cencode_reif_gen bnd Zc ec
      in
      (Append e $
        List [
        (SOME («c[» ^ name ^ «]»),
          (bits_imply bnd [reif_gen Zc] constr))], ec')
    | SOME (INR Zc) =>
      let
        (e,ec') = cencode_reif_gen bnd Zc ec
      in
      (Append e $
        List (mk_annotate
        [«c[» ^ name ^ «][r]»;
          «c[» ^ name ^ «][f]»]
        (bimply_bits bnd [reif_gen Zc] constr)), ec')
End

Theorem cencode_lin_order_cmpops_sem:
  valid_assignment bnd wi ∧
  cencode_lin_order_cmpops bnd Zr cmp cXs Y name ec = (es, ec') ⇒
  enc_rel wi es (encode_lin_order_cmpops bnd Zr cmp cXs Y) ec ec'
Proof
  rw[cencode_lin_order_cmpops_def,encode_lin_order_cmpops_def]>>
  gvs[AllCaseEqs(),UNCURRY_EQ]
  >- (
    irule enc_rel_abstr_cong>>
    simp[])
  >- (
    irule enc_rel_Append>>
    irule_at Any enc_rel_encode_reif_gen>>
    simp[]>>
    irule enc_rel_abstr_cong>>
    simp[])
  >- (
    irule enc_rel_Append>>
    irule_at Any enc_rel_encode_reif_gen>>
    simp[]>>
    irule enc_rel_List_mk_annotate)
QED

(* AllDifferentExcept: for each pair i < j of Xs, one flag chooses
   Xs[i] > Xs[j] or Xs[j] > Xs[i], unless either takes a value in iS *)

(* Ensure that X is not in any of the iS *)
Definition check_neqs_def:
  check_neqs X iS =
  MAP (λv. Neg (INL (Eq X v))) iS
End

Definition cencode_all_different_except_aux_def:
  cencode_all_different_except_aux bnd Xs iS name =
  flat_app (MAPi (λi X.
    flat_app (MAPi (λj Y.
      if i < j
      then
        let neqs = check_neqs X iS ++ check_neqs Y iS in
        List [
          (SOME $ mk_name name
            (toString i ^ «gt» ^ toString j),
            bits_imply bnd (Pos (neiv name i j NONE)::neqs) (mk_gt X Y));
          (SOME $ mk_name name
            (toString i ^ «lt» ^ toString j),
            bits_imply bnd (Neg (neiv name i j NONE)::neqs) (mk_gt Y X))]
      else
        Nil) Xs)) Xs)
End

Definition encode_all_different_except_aux_def:
  encode_all_different_except_aux bnd Xs iS name =
  abstr (cencode_all_different_except_aux bnd Xs iS name)
End

Theorem EVERY_lit_check_neqs[simp]:
  EVERY (lit wb) (check_neqs X iS) ⇔
  ∀v. MEM v iS ⇒ ¬wb (INL (Eq X v))
Proof
  rw[check_neqs_def,EVERY_MAP]>>
  rw[EVERY_MEM]
QED

Theorem FILTER_EL[local]:
  ∀Xs n.
  n < LENGTH (FILTER P Xs) ⇒
  ∃m.
    m < LENGTH Xs ∧
    EL m Xs = EL n (FILTER P Xs) ∧
    P (EL m Xs)
Proof
  Induct>-rw[]>>
  qx_genl_tac [`h`,`n`]>>qmatch_goalsub_rename_tac`h::Xs`>>rw[]>>
  Cases_on`n`>>gvs[]
  >- (qexists_tac`0`>>simp[])>>
  first_x_assum drule_all>>rw[]>>
  qmatch_assum_rename_tac`m < LENGTH Xs`>>
  qexists_tac`SUC m`>>gvs[]
QED

Theorem FILTER_EL2[local]:
  ∀Xs n n'.
  n < n' ∧
  n' < LENGTH (FILTER P Xs) ⇒
  ∃m m'.
    m < m' ∧
    m' < LENGTH Xs ∧
    EL m Xs = EL n (FILTER P Xs) ∧
    EL m' Xs = EL n' (FILTER P Xs) ∧
    P (EL m Xs) ∧ P (EL m' Xs)
Proof
  Induct>-rw[]>>
  qx_genl_tac [`h`,`n`,`n'`]>>qmatch_goalsub_rename_tac`h::Xs`>>rw[]
  >- (
    Cases_on`n`>>
    Cases_on`n'`>>gvs[]
    >- (
      qexists_tac`0`>>simp[]>>
      drule_all FILTER_EL>>rw[]>>
      qmatch_assum_rename_tac`m < LENGTH Xs`>>
      qexists_tac`SUC m`>>gvs[])
    >- (
      first_x_assum $ drule_all>>rw[]>>
      qmatch_assum_rename_tac`m' < LENGTH Xs`>>qmatch_assum_rename_tac`m < m'`>>
      qexists_tac`SUC m`>>
      qexists_tac`SUC m'`>>
      gvs[]))>>
  first_x_assum drule_all>>rw[]>>
  qmatch_assum_rename_tac`m' < LENGTH Xs`>>qmatch_assum_rename_tac`m < m'`>>
  qexists_tac`SUC m`>>
  qexists_tac`SUC m'`>>
  gvs[]
QED

Theorem all_different_except_sem_imp:
  (∀i j. i < j ∧ j < LENGTH Xs ⇒
    let X = EL i Xs in
    let Y = EL j Xs in
    if (wb:'a avar -> bool) (neiv (name:mlstring) i j NONE)
    then ¬ MEM (varc wi X) iS ∧  ¬ MEM (varc wi Y) iS ⇒ varc wi X > varc wi Y
    else ¬ MEM (varc wi X) iS ∧  ¬ MEM (varc wi Y) iS ⇒ varc wi Y > varc wi X) ⇒
  all_different_except_sem Xs iS wi
Proof
  rw[all_different_except_sem_def,EL_ALL_DISTINCT_EL_EQ]>>
  qmatch_goalsub_rename_tac`EL n1 _ = EL n2 _ ⇔ _`>>
  Cases_on`n1 = n2`>>simp[]>>
  wlog_tac `n1 < n2` [`n1`,`n2`]
  >- (
    `n2 < n1` by fs[]>>
    first_x_assum drule>>simp[])>>
  drule_all FILTER_EL2>>
  rw[]>>
  first_x_assum drule_all>>gvs[EL_MAP]>>rw[]>>
  intLib.ARITH_TAC
QED

Theorem encode_all_different_except_aux_sem_2:
  valid_assignment bnd wi ∧
  (∀X i.
    MEM X Xs ∧ MEM i iS ⇒
    (wb (INL (Ge X i)) ⇔ varc wi X ≥ i) ∧
    (wb (INL (Ge X (i + 1))) ⇔ varc wi X ≥ i + 1) ∧
    (wb (INL (Eq X i)) ⇔ varc wi X = i)) ∧
  EVERY (λx. iconstraint_sem x (wi,wb))
    (encode_all_different_except_aux bnd Xs iS name) ⇒
  all_different_except_sem Xs iS wi
Proof
  strip_tac>>
  irule all_different_except_sem_imp>>
  gs[]>>
  pop_assum mp_tac>>
  simp[EVERY_MEM,cencode_all_different_except_aux_def,
    encode_all_different_except_aux_def,
    MEM_FLAT,MEM_MAPi,PULL_EXISTS,SF DNF_ss]>>
  rw[]>>
  qexistsl [‘name’,‘wb’]>>
  rpt strip_tac>>
  rename1 ‘[i;j]’>>
  ‘i < LENGTH Xs’ by fs[]>>
  first_x_assum $ drule_then rev_drule>>
  simp[SF DNF_ss]>>
  rw[]>>
  qpat_x_assum`_ ⇒ _` mp_tac>>
  (* two subgoals*)
  (reverse impl_tac >- intLib.ARITH_TAC)>>
  rw[]>>
  gvs[MEM_EL,PULL_EXISTS]>>
  first_x_assum (drule_at (Pos last))>>rw[]>>
  first_assum (qspec_then`i` mp_tac)>>
  first_x_assum (qspec_then`j` mp_tac)>>
  simp[]>>
  CCONTR_TAC>>gvs[]
QED
