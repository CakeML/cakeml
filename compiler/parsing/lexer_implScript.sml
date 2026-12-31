(*
  Definition of the lexer: lexer_impl walks over an mlstring using an index
  and is proved to compute the same tokens as lexer_fun. Also code for
  consuming tokens until a top-level semicolon is found (semicolons can be
  hidden in `let`-`in`-`end` blocks, structures, signatures, and between
  parentheses).
*)
Theory lexer_impl
Ancestors
  misc[qualified] tokens lexer_fun ASCIInumbers[qualified]
  location[qualified] rich_list mlstring
Libs
  preamble


val _ = temp_delsimps ["NORMEQ_CONV"]

val tac =
 full_simp_tac (srw_ss()) [char_le_def, char_lt_def] >>
 Cases_on `t` >>
 rw [get_token_def, processIdent_def, isAlphaNum_def, isAlpha_def, isDigit_def,
     isLower_def, isUpper_def];

Theorem get_token_eqn:
 !s.
  get_token s =
    case s of
         [] => LexErrorT «empty name»
       | [c] =>
           if c ≤ #";" then
             if c ≤ #")" then
               if c ≤ #"'" then
                 if c = #"#" then HashT else
                 if c = #"'" then TyvarT (implode s) else
                 SymbolT (implode s)
               else
                 if c = #"(" then LparT else
                 if c = #")" then RparT else
                 SymbolT (implode s)
             else
               if c ≤ #"," then
                 if c = #"*" then StarT else
                 if c = #"," then CommaT else
                 SymbolT (implode s)
               else
                 if c = #":" then ColonT else
                 if c = #";" then SemicolonT else
                 SymbolT (implode s)
           else
             if c ≤ #"]" then
               if c ≤ #"Z" then
                 if #"A" ≤ c ∧ c ≤ #"Z" then AlphaT (implode s) else
                 if c = #"=" then EqualsT else
                 SymbolT (implode s)
               else
                 if c = #"[" then LbrackT else
                 if c = #"]" then RbrackT else
                 SymbolT (implode s)
             else
               if c ≤ #"{" then
                 if c = #"_" then UnderbarT else
                 if #"a" ≤ c ∧ c ≤ #"z" then AlphaT (implode s) else
                 if c = #"{" then LbraceT else
                 SymbolT (implode s)
               else
                 if c = #"|" then BarT else
                 if c = #"}" then RbraceT else
                 SymbolT (implode s)
       | c::s' =>
           if c < #"a" then
             if c ≤ #"." then
               if c = #"'" then TyvarT (implode s) else
               if s = "->" then ArrowT else
               if s = "..." then DotsT else
               SymbolT (implode s)
             else
               if s = ":>" then SealT else
               if s = "=>" then DarrowT else
               if #"A" ≤ c ∧ c ≤ #"Z" then AlphaT (implode s) else
               SymbolT (implode s)
           else if c ≤ #"z" then
             if c ≤ #"i" then
               if c ≤ #"e" then
                 if c < #"e" then
                   if s = "and" then AndT else
                   if s = "andalso" then AndalsoT else
                   if s = "as" then AsT else
                   if s = "case" then CaseT else
                   if s = "datatype" then DatatypeT else
                   AlphaT (implode s)
                 else
                   if s = "else" then ElseT else
                   if s = "end" then EndT else
                   if s = "eqtype" then EqtypeT else
                   if s = "exception" then ExceptionT else
                   AlphaT (implode s)
               else
                 if c ≤ #"h" then
                   if s = "fn" then FnT else
                   if s = "fun" then FunT else
                   if s = "handle" then HandleT else
                   AlphaT (implode s)
                 else
                   if s = "if" then IfT else
                   if s = "in" then InT else
                   if s = "include" then IncludeT else
                   AlphaT (implode s)
             else
               if c ≤ #"r" then
                 if c = #"l" then
                   if s = "let" then LetT else
                   if s = "local" then LocalT else
                   AlphaT (implode s)
                 else if c = #"o" then
                   if s = "of" then OfT else
                   if s = "op" then OpT else
                   if s = "open" then OpenT else
                   if s = "orelse" then OrelseT else
                   AlphaT (implode s)
                 else
                   if s = "raise" then RaiseT else
                   if s = "rec" then RecT else
                   AlphaT (implode s)
               else
                 if c = #"s" then
                   if s = "sharing" then SharingT else
                   if s = "sig" then SigT else
                   if s = "signature" then SignatureT else
                   if s = "struct" then StructT else
                   if s = "structure" then StructureT else
                   AlphaT (implode s)
                 else if c < #"w" then
                   if s = "then" then ThenT else
                   if s = "type" then TypeT else
                   if s = "val" then ValT else
                   AlphaT (implode s)
                 else
                   if s = "where" then WhereT else
                   if s = "with" then WithT else
                   if s = "withtype" then WithtypeT else
                   AlphaT (implode s)
           else
             SymbolT (implode s)
Proof
 strip_tac >>
 Cases_on `s` >>
 simp_tac (srw_ss()) []
 >- srw_tac [] [processIdent_def, get_token_def] >>
 MAP_EVERY (fn c =>
               Cases_on `h = ^c` >-
               tac >>
               full_simp_tac (srw_ss()) [])
           [``#"a"``, ``#"c"``, ``#"d"``, ``#"e"``, ``#"f"``, ``#"h"``,
            “#"i"”, ``#"l"``, ``#"o"``, ``#"r"``, ``#"s"``, ``#"t"``, ``#"w"``,
            “#"v"”, ``#"'"``, ``#"."``, ``#":"``, ``#"-"``, ``#"="``, ``#"#"``,
            “#"("”, ``#")"``, ``#"*"``, ``#","``, ``#";"``, ``#"|"``, ``#"["``,
            “#"]"”, ``#"_"``, ``#"{"``, ``#"}"``] >>
 full_simp_tac (srw_ss()) [get_token_def] >>
 rw [processIdent_def, isAlphaNum_def, isAlpha_def, isDigit_def,
     isLower_def, isUpper_def] >>
 full_simp_tac (srw_ss()++ARITH_ss) [char_le_def, char_lt_def] >>
 Cases_on `t` >>
 rw []
QED

val _ = computeLib.add_persistent_funs(["get_token_eqn"]);

(* The same function on mlstrings *)

Definition get_token_impl_def:
  get_token_impl s =
    if strlen s = 0 then LexErrorT «empty name» else
    let c = strsub s 0 in
      if strlen s = 1 then
        if c ≤ #";" then
          if c ≤ #")" then
            if c ≤ #"'" then
              if c = #"#" then HashT else
              if c = #"'" then TyvarT s else
              SymbolT s
            else
              if c = #"(" then LparT else
              if c = #")" then RparT else
              SymbolT s
          else
            if c ≤ #"," then
              if c = #"*" then StarT else
              if c = #"," then CommaT else
              SymbolT s
            else
              if c = #":" then ColonT else
              if c = #";" then SemicolonT else
              SymbolT s
        else
          if c ≤ #"]" then
            if c ≤ #"Z" then
              if #"A" ≤ c ∧ c ≤ #"Z" then AlphaT s else
              if c = #"=" then EqualsT else
              SymbolT s
            else
              if c = #"[" then LbrackT else
              if c = #"]" then RbrackT else
              SymbolT s
          else
            if c ≤ #"{" then
              if c = #"_" then UnderbarT else
              if #"a" ≤ c ∧ c ≤ #"z" then AlphaT s else
              if c = #"{" then LbraceT else
              SymbolT s
            else
              if c = #"|" then BarT else
              if c = #"}" then RbraceT else
              SymbolT s
      else
        if c < #"a" then
          if c ≤ #"." then
            if c = #"'" then TyvarT s else
            if s = «->» then ArrowT else
            if s = «...» then DotsT else
            SymbolT s
          else
            if s = «:>» then SealT else
            if s = «=>» then DarrowT else
            if #"A" ≤ c ∧ c ≤ #"Z" then AlphaT s else
            SymbolT s
        else if c ≤ #"z" then
          if c ≤ #"i" then
            if c ≤ #"e" then
              if c < #"e" then
                if s = «and» then AndT else
                if s = «andalso» then AndalsoT else
                if s = «as» then AsT else
                if s = «case» then CaseT else
                if s = «datatype» then DatatypeT else
                AlphaT s
              else
                if s = «else» then ElseT else
                if s = «end» then EndT else
                if s = «eqtype» then EqtypeT else
                if s = «exception» then ExceptionT else
                AlphaT s
            else
              if c ≤ #"h" then
                if s = «fn» then FnT else
                if s = «fun» then FunT else
                if s = «handle» then HandleT else
                AlphaT s
              else
                if s = «if» then IfT else
                if s = «in» then InT else
                if s = «include» then IncludeT else
                AlphaT s
          else
            if c ≤ #"r" then
              if c = #"l" then
                if s = «let» then LetT else
                if s = «local» then LocalT else
                AlphaT s
              else if c = #"o" then
                if s = «of» then OfT else
                if s = «op» then OpT else
                if s = «open» then OpenT else
                if s = «orelse» then OrelseT else
                AlphaT s
              else
                if s = «raise» then RaiseT else
                if s = «rec» then RecT else
                AlphaT s
            else
              if c = #"s" then
                if s = «sharing» then SharingT else
                if s = «sig» then SigT else
                if s = «signature» then SignatureT else
                if s = «struct» then StructT else
                if s = «structure» then StructureT else
                AlphaT s
              else if c < #"w" then
                if s = «then» then ThenT else
                if s = «type» then TypeT else
                if s = «val» then ValT else
                AlphaT s
              else
                if s = «where» then WhereT else
                if s = «with» then WithT else
                if s = «withtype» then WithtypeT else
                AlphaT s
        else
          SymbolT s
End

Theorem get_token_impl_thm:
  get_token_impl s = get_token (explode s)
Proof
  Cases_on ‘s’ >> rename1 ‘implode l’ >>
  ‘∀h t. EL 0 (STRING h t) = h ∧ STRING h t ≠ "" ∧
         (LENGTH (STRING h t) = 0 ⇔ F) ∧
         (LENGTH (STRING h t) = 1 ⇔ t = "")’ by simp [] >>
  Cases_on ‘l’ >- EVAL_TAC >>
  rename1 ‘STRING h t’ >> Cases_on ‘t’ >>
  rewrite_tac [get_token_impl_def, explode_thm] >>
  once_rewrite_tac [get_token_eqn] >>
  asm_simp_tac pure_ss
    [strlen_def, strsub_def, LET_THM, mlstring_11, list_case_def,
     NOT_CONS_NIL, COND_CLAUSES, REFL_CLAUSE]
QED

Definition unhex_alt_def:
  unhex_alt x = (if isHexDigit x then UNHEX x else 0n)
End

Definition num_from_dec_string_alt_def:
  num_from_dec_string_alt = s2n 10 unhex_alt
End

(* The lexer below walks over the input, an mlstring s, using an index i.
   The part of the input that is yet to be read is always
   DROP i (explode s). *)

(* the character at index i, or the null character if beyond the end *)
Definition peek_def:
  peek s i = if i < strlen s then strsub s i else #"\000"
End

(* the first index, from i onwards, where P does not hold *)
Definition scan_while_def:
  scan_while P s i =
    if i < strlen s ∧ P (strsub s i) then scan_while P s (i + 1) else i:num
Termination
  WF_REL_TAC ‘measure (λ(P,s,i). strlen s - i)’
End

(* the index after a decimal point and its digits; i if there are none at i *)
Definition scan_frac_part_def:
  scan_frac_part s i =
    if peek s i = #"." ∧ isDigit (peek s (i + 1)) then
      scan_while isDigit s (i + 1)
    else i
End

(* reads a number in base b, returns the number and the index after it *)
Definition read_num_def:
  read_num b P s i n =
    if i < strlen s then
      let c = strsub s i in
        if P c then read_num b P s (i + 1) (n * b + unhex_alt c) else (n:num,i)
    else (n,i)
Termination
  WF_REL_TAC ‘measure (λ(b,P,s,i,n). strlen s - i)’
End

(* The functions that read string literals and FFI names collect chunks of
   text in reverse order in acc. The current chunk, which is not yet in acc,
   is the part of s from index k up to index i. *)
Definition join_chunks_def:
  join_chunks s k i acc =
    let chunk = substring s k (i - k) in
      if NULL acc then chunk else concat (REVERSE (chunk::acc))
End

Definition read_3digits_def:
  read_3digits s i =
    if i + 2 < strlen s then
      let d1 = strsub s i in
      let d2 = strsub s (i + 1) in
      let d3 = strsub s (i + 2) in
        if isDigit d1 ∧ isDigit d2 ∧ isDigit d3 then
          let n = 100 * (ORD d1 - 48) + 10 * (ORD d2 - 48) + (ORD d3 - 48) in
            if n < 256 then SOME (CHR n) else NONE
        else NONE
    else NONE
End

Definition escape_char_def:
  escape_char c =
    if c = #"\\" then SOME #"\\" else
    if c = #"\"" then SOME #"\"" else
    if c = #"a" then SOME (CHR 7) else
    if c = #"b" then SOME (CHR 8) else
    if c = #"t" then SOME (CHR 9) else
    if c = #"n" then SOME (CHR 10) else
    if c = #"v" then SOME (CHR 11) else
    if c = #"f" then SOME (CHR 12) else
    if c = #"r" then SOME (CHR 13) else NONE
End

Definition read_string_impl_def:
  read_string_impl s k i acc loc =
    if strlen s ≤ i then (LexErrorT «unterminated string literal», loc, i) else
    let c = strsub s i in
    if c = #"\"" then (StringT (join_chunks s k i acc), loc, i + 1) else
    if c = #"\n" then (LexErrorT «unterminated string literal», loc, i) else
    if c ≠ #"\\" then read_string_impl s k (i + 1) acc (next_loc 1 loc) else
      case escape_char (peek s (i + 1)) of
      | SOME e =>
          read_string_impl s (i + 2) (i + 2)
            (chr_to_str e :: substring s k (i - k) :: acc) (next_loc 2 loc)
      | NONE =>
          case read_3digits s (i + 1) of
          | SOME e =>
              read_string_impl s (i + 4) (i + 4)
                (chr_to_str e :: substring s k (i - k) :: acc) (next_loc 4 loc)
          | NONE =>
              (LexErrorT (if i + 1 < strlen s
                          then «illegal escape sequence in string literal»
                          else «unterminated string literal»), loc, i + 1n)
Termination
  WF_REL_TAC ‘measure (λ(s,k,i,acc,loc). strlen s - i)’
End

Definition mk_char_token_def:
  mk_char_token t =
    case t of
    | StringT s => if strlen s = 1 then CharT (strsub s 0) else
        LexErrorT «character literal must contain exactly one character»
    | LexErrorT s => LexErrorT s
    | _ => LexErrorT «character literal must contain exactly one character»
End

Definition read_FFIcall_impl_def:
  read_FFIcall_impl s k i acc loc =
    if strlen s ≤ i then (LexErrorT «unterminated FFI name», loc, i) else
    let c = strsub s i in
    if c = #")" then (FFIT (join_chunks s k i acc), loc, i + 1) else
    if c = #"\n" then (LexErrorT «unterminated FFI name», loc, i) else
    if isSpace c then
      read_FFIcall_impl s (i + 1) (i + 1) (substring s k (i - k) :: acc)
        (next_loc 1 loc)
    else read_FFIcall_impl s k (i + 1n) acc (next_loc 1 loc)
Termination
  WF_REL_TAC ‘measure (λ(s,k,i,acc,loc). strlen s - i)’
End

Definition skip_comment_impl_def:
  skip_comment_impl s i d loc =
    if i + 1 < strlen s then
      let c = strsub s i in
      let c1 = strsub s (i + 1) in
        if c = #"(" ∧ c1 = #"*" then
          skip_comment_impl s (i + 2) (d + 1n) (next_loc 2 loc)
        else if c = #"*" ∧ c1 = #")" then
          (if d = 0 then SOME (i + 2, next_loc 2 loc)
           else skip_comment_impl s (i + 2) (d - 1) (next_loc 2 loc))
        else if c = #"\n" then
          skip_comment_impl s (i + 1) d (next_line loc)
        else skip_comment_impl s (i + 1) d (next_loc 1 loc)
    else NONE
Termination
  WF_REL_TAC ‘measure (λ(s,i,d,loc). strlen s - i)’
End

Definition ident_token_def:
  ident_token acc n =
    if NULL acc then get_token_impl n else LongidT (to_path (REVERSE acc)) n
End

Theorem scan_while_LESS_EQ:
  ∀P s i. i ≤ scan_while P s i
Proof
  ho_match_mp_tac scan_while_ind >> rw [] >>
  simp [Once scan_while_def] >> rw [] >> gvs []
QED

Theorem scan_while_strlen:
  ∀P s i. i ≤ strlen s ⇒ scan_while P s i ≤ strlen s
Proof
  ho_match_mp_tac scan_while_ind >> rw [] >>
  simp [Once scan_while_def] >> rw [] >> gvs []
QED

Definition read_Ident_impl_def:
  read_Ident_impl s i loc acc =
    if strlen s ≤ i then (LexErrorT «expected a name after the dot», loc, i) else
    let c = strsub s i in
    if is_single_char_symbol c then
      if NULL acc then
        (get_token_impl (substring s i 1), loc, i + 1)
      else (LexErrorT «expected a name after the dot», loc, i + 1)
    else if isSymbol c then
      let j = scan_while isSymbol s (i + 1) in
        (ident_token acc (substring s i (j - i)), next_loc (j - i - 1) loc, j)
    else if isAlpha c then
      let j = scan_while isAlphaNumPrime s (i + 1) in
      let n = substring s i (j - i) in
        if peek s j = #"." then
          read_Ident_impl s (j + 1) (next_loc (j - i + 1) loc) (n::acc)
        else (ident_token acc n, next_loc (j - i - 1) loc, j)
    else (LexErrorT «illegal character», loc, i + 1)
Termination
  WF_REL_TAC ‘measure (λ(s,i,loc,acc). strlen s - i)’ >> rw [] >>
  qspecl_then [‘isAlphaNumPrime’,‘s’,‘i+1’] assume_tac scan_while_LESS_EQ >>
  simp []
End

Theorem skip_comment_impl_LESS_EQ:
  ∀s i d loc j l. skip_comment_impl s i d loc = SOME (j,l) ⇒ i ≤ j
Proof
  ho_match_mp_tac skip_comment_impl_ind >> rpt gen_tac >> strip_tac >>
  simp [Once skip_comment_impl_def] >> rw [] >> gvs []
QED

Theorem scan_frac_part_LESS_EQ:
  ∀s i. i ≤ scan_frac_part s i
Proof
  rw [scan_frac_part_def] >>
  qspecl_then [‘isDigit’,‘s’,‘i+1’] assume_tac scan_while_LESS_EQ >>
  simp []
QED

Theorem LESS_scan_frac_part[local]:
  i < j ⇒ i < scan_frac_part s j
Proof
  metis_tac [scan_frac_part_LESS_EQ, LESS_LESS_EQ_TRANS]
QED

(* reads the next token starting from index i, returns NONE at end of input *)
Definition next_token_impl_def:
  next_token_impl s i loc =
    if strlen s ≤ i then NONE else
    let c = strsub s i in
    if c = #"\n" then (* skip new line *)
      next_token_impl s (i + 1) (next_line loc)
    else if isSpace c then (* skip blank space *)
      next_token_impl s (i + 1) (next_loc 1 loc)
    else let c1 = peek s (i + 1) in
    if isDigit c then (* read number *)
      if c = #"0" ∧ c1 = #"w" then
        let c2 = peek s (i + 2) in
        if isDigit c2 then
          let (n,j) = read_num 10 isDigit s (i + 2) 0 in
            SOME (WordT n, Locs loc (next_loc (j - i - 1) loc), j)
        else if c2 = #"x" then
          let (n,j) = read_num 16 isHexDigit s (i + 3) 0 in
            SOME (WordT n, Locs loc (next_loc (j - i - 1) loc), j)
        else
          SOME (LexErrorT «expected digits after 0w», Locs loc (next_loc 1 loc), i + 2)
      else if c = #"0" ∧ c1 = #"x" then
        let (n,j) = read_num 16 isHexDigit s (i + 2) 0 in
          SOME (IntT (& n), Locs loc (next_loc (j - i - 1) loc), j)
      else
        let (n,j) = read_num 10 isDigit s (i + 1) (unhex_alt c) in
        let k = scan_frac_part s j in
          if k = j then
            SOME (IntT (& n), Locs loc (next_loc (j - i - 1) loc), j)
          else
            SOME (DoubleT (string_to_fp64 (substring s i (k - i))),
                  Locs loc (next_loc (k - i - 1) loc), k)
    else if c = #"~" ∧ isDigit c1 then (* read negative number *)
      let (n,j) = read_num 10 isDigit s (i + 1) 0 in
      let k = scan_frac_part s j in
        if k = j then
          SOME (IntT (0 - & n), Locs loc (next_loc (j - i - 1) loc), j)
        else
          SOME (DoubleT (string_to_fp64 (substring s i (k - i))),
                Locs loc (next_loc (k - i - 1) loc), k)
    else if c = #"'" then (* read type variable *)
      let j = scan_while isAlphaNumPrime s (i + 1) in
        SOME (TyvarT (substring s i (j - i)),
              Locs loc (next_loc (j - i - 1) loc), j)
    else if c = #"\"" then (* read string *)
      let (t,loc',j) = read_string_impl s (i + 1) (i + 1) [] (next_loc 1 loc) in
        SOME (t, Locs loc loc', j)
    else if c = #"*" ∧ c1 = #")" then
      SOME (LexErrorT «unmatched end of comment», Locs loc (next_loc 1 loc), i + 2)
    else if c = #"#" ∧ c1 = #"\"" then
      let (t,loc',j) = read_string_impl s (i + 2) (i + 2) [] (next_loc 2 loc) in
        SOME (mk_char_token t, Locs loc loc', j)
    else if c = #"#" ∧ c1 = #"(" then
      let (t,loc',j) =
            read_FFIcall_impl s (i + 2) (i + 2) [] (next_loc 2 loc)
      in
        SOME (t, Locs loc loc', j)
    else if c = #"(" ∧ c1 = #"*" then
      case skip_comment_impl s (i + 2) 0 (next_loc 2 loc) of
      | NONE =>
          SOME (LexErrorT «unterminated comment», Locs loc (next_loc 1 loc), strlen s)
      | SOME (j,loc') => next_token_impl s j loc'
    else if c = #"_" then SOME (UnderbarT, Locs loc loc, i + 1)
    else
      let (t,loc',j) = read_Ident_impl s i loc [] in
        SOME (t, Locs loc loc', j)
Termination
  WF_REL_TAC ‘measure (λ(s,i,loc). strlen s - i)’ >> rw [] >>
  imp_res_tac skip_comment_impl_LESS_EQ >> simp []
End

(* every token consumes some input *)

Theorem read_num_LESS_EQ:
  ∀b P s i n m j. read_num b P s i n = (m,j) ⇒ i ≤ j
Proof
  ho_match_mp_tac read_num_ind >> rpt gen_tac >> strip_tac >>
  simp [Once read_num_def] >> rw [] >> gvs []
QED

Theorem read_string_impl_LESS_EQ[local]:
  ∀s k i acc loc t l j. read_string_impl s k i acc loc = (t,l,j) ⇒ i ≤ j
Proof
  ho_match_mp_tac read_string_impl_ind >> rpt gen_tac >> strip_tac >>
  simp [Once read_string_impl_def] >> rw [] >> gvs [AllCaseEqs()]
QED

Theorem read_FFIcall_impl_LESS_EQ[local]:
  ∀s k i acc loc t l j. read_FFIcall_impl s k i acc loc = (t,l,j) ⇒ i ≤ j
Proof
  ho_match_mp_tac read_FFIcall_impl_ind >> rpt gen_tac >> strip_tac >>
  simp [Once read_FFIcall_impl_def] >> rw [] >> gvs []
QED

Theorem read_Ident_impl_LESS[local]:
  ∀s i loc acc t l j.
    read_Ident_impl s i loc acc = (t,l,j) ⇒ i ≤ j ∧ (i < strlen s ⇒ i < j)
Proof
  ho_match_mp_tac read_Ident_impl_ind >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >>
  qspecl_then [‘isAlphaNumPrime’,‘s’,‘i+1’] assume_tac scan_while_LESS_EQ >>
  qspecl_then [‘isSymbol’,‘s’,‘i+1’] assume_tac scan_while_LESS_EQ >>
  simp [Once read_Ident_impl_def] >> rw [] >> gvs []
QED

Theorem next_token_impl_LESS:
  ∀s i loc t l j. next_token_impl s i loc = SOME (t,l,j) ⇒ i < j ∧ i < strlen s
Proof
  ho_match_mp_tac next_token_impl_ind >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >>
  qspecl_then [‘isAlphaNumPrime’,‘s’,‘i+1’] assume_tac scan_while_LESS_EQ >>
  simp [Once next_token_impl_def] >> strip_tac >>
  gvs [AllCaseEqs()] >>
  rpt (pairarg_tac >> gvs [AllCaseEqs()]) >>
  imp_res_tac read_num_LESS_EQ >>
  imp_res_tac read_string_impl_LESS_EQ >>
  imp_res_tac read_FFIcall_impl_LESS_EQ >>
  imp_res_tac read_Ident_impl_LESS >>
  imp_res_tac skip_comment_impl_LESS_EQ >> gvs [LESS_scan_frac_part]
QED

Definition lexer_impl_aux_def:
  lexer_impl_aux s i loc =
    case next_token_impl s i loc of
    | NONE => []
    | SOME (token, Locs loc' loc'', j) =>
        (token, Locs loc' loc'') :: lexer_impl_aux s j (next_loc 1 loc'')
Termination
  WF_REL_TAC ‘measure (λ(s,i,loc). strlen s - i)’ >> rw [] >>
  imp_res_tac next_token_impl_LESS >> simp []
End

Definition lexer_impl_def:
  lexer_impl s = lexer_impl_aux s 0 init_loc
End

(* correctness: lexer_impl computes lexer_fun *)

Theorem explode_substring[local]:
  explode (substring s i n) = TAKE n (DROP i (explode s))
Proof
  Cases_on ‘s’ >> rw [mlstringTheory.substring_def] >>
  simp [SEG_TAKE_DROP, TAKE_LENGTH_TOO_LONG, DROP_LENGTH_TOO_LONG]
QED

Theorem DROP_explode:
  DROP i (explode s) =
    if i < strlen s then strsub s i :: DROP (i + 1) (explode s) else []
Proof
  Cases_on ‘s’ >> rw [DROP_LENGTH_TOO_LONG] >>
  irule DROP_EL_CONS >> simp []
QED

Theorem DROP_explode_CONS:
  ∀s i.
    i < strlen s ⇒
    DROP i (explode s) = strsub s i :: DROP (i + 1) (explode s)
Proof
  rw [Once DROP_explode]
QED

Theorem DROP_explode_NIL:
  strlen s ≤ i ⇒ DROP i (explode s) = []
Proof
  rw [Once DROP_explode]
QED

Theorem TAKE_DROP_SNOC[local]:
  k ≤ i ∧ i < strlen s ⇒
  TAKE (i + 1 - k) (DROP k (explode s)) =
  TAKE (i - k) (DROP k (explode s)) ++ [strsub s i]
Proof
  Cases_on ‘s’ >> rw [] >>
  ‘i + 1 - k = (i - k) + 1’ by simp [] >>
  asm_rewrite_tac [] >>
  DEP_REWRITE_TAC [TAKE_EL_SNOC] >> simp [EL_DROP, SNOC_APPEND]
QED

Theorem explode_join_chunks[local]:
  explode (join_chunks s k i acc) =
  FLAT (MAP explode (REVERSE acc)) ++ TAKE (i - k) (DROP k (explode s))
Proof
  rw [join_chunks_def, explode_substring, mlstringTheory.concat_thm] >>
  gvs [NULL_EQ, explode_substring]
QED

Theorem read_while_scan_while:
  ∀P s i acc.
    read_while P (DROP i (explode s)) acc =
      (REVERSE acc ++ TAKE (scan_while P s i - i) (DROP i (explode s)),
       DROP (scan_while P s i) (explode s))
Proof
  ho_match_mp_tac scan_while_ind >> rw [] >>
  once_rewrite_tac [scan_while_def] >>
  reverse (Cases_on ‘i < strlen s’)
  >- simp [DROP_explode_NIL, read_while_def, IMPLODE_EXPLODE_I] >>
  ‘DROP i (explode s) = strsub s i :: DROP (i + 1) (explode s)’
    by (irule DROP_explode_CONS >> simp []) >>
  rw [read_while_def, IMPLODE_EXPLODE_I] >> gvs [] >>
  qspecl_then [‘P’,‘s’,‘i+1’] assume_tac scan_while_LESS_EQ >>
  simp [TAKE_def]
QED

Theorem LENGTH_scan_while[local]:
  ∀P s i.
    LENGTH (TAKE (scan_while P s i - i) (DROP i (explode s))) =
    scan_while P s i - i
Proof
  ho_match_mp_tac scan_while_ind >> rw [] >>
  once_rewrite_tac [scan_while_def] >>
  reverse IF_CASES_TAC >- simp [] >>
  qspecl_then [‘P’,‘s’,‘i+1’] assume_tac scan_while_LESS_EQ >>
  gvs [LENGTH_TAKE_EQ]
QED

Theorem EVERY_scan_while[local]:
  ∀P s i. EVERY P (TAKE (scan_while P s i - i) (DROP i (explode s)))
Proof
  ho_match_mp_tac scan_while_ind >> rw [] >>
  once_rewrite_tac [scan_while_def] >>
  reverse IF_CASES_TAC >- simp [] >>
  qspecl_then [‘P’,‘s’,‘i+1’] assume_tac scan_while_LESS_EQ >>
  ‘DROP i (explode s) = strsub s i :: DROP (i + 1) (explode s)’
    by (irule DROP_explode_CONS >> simp []) >>
  gvs [TAKE_def]
QED

Theorem s2n_CONS[local]:
  s2n b f (c::cs) = s2n b f cs + b ** LENGTH cs * (f c MOD b)
Proof
  simp [ASCIInumbersTheory.s2n_def, numposrepTheory.l2n_APPEND,
        numposrepTheory.l2n_def]
QED

Theorem read_num_thm[local]:
  ∀b P s i n.
    (∀c. P c ⇒ unhex_alt c < b) ⇒
    read_num b P s i n =
      (n * b ** (scan_while P s i - i) +
       s2n b unhex_alt (TAKE (scan_while P s i - i) (DROP i (explode s))),
       scan_while P s i)
Proof
  ho_match_mp_tac read_num_ind >> rw [] >>
  once_rewrite_tac [read_num_def, scan_while_def] >>
  Cases_on ‘i < strlen s ∧ P (strsub s i)’ >>
  gvs [ASCIInumbersTheory.s2n_def, numposrepTheory.l2n_def] >>
  qspecl_then [‘P’,‘s’,‘i+1’] assume_tac scan_while_LESS_EQ >>
  ‘DROP i (explode s) = strsub s i :: DROP (i + 1) (explode s)’
    by (irule DROP_explode_CONS >> simp []) >>
  ‘scan_while P s (i + 1) - i = SUC (scan_while P s (i + 1) - (i + 1))’
    by simp [] >>
  asm_rewrite_tac [TAKE_def, GSYM ASCIInumbersTheory.s2n_def] >>
  simp [s2n_CONS, LENGTH_scan_while, EXP, RIGHT_ADD_DISTRIB]
QED

Theorem s2n_UNHEX[local]:
  EVERY isHexDigit l ⇒ s2n b unhex_alt l = s2n b UNHEX l
Proof
  rw [ASCIInumbersTheory.s2n_def] >> AP_TERM_TAC >>
  gvs [MAP_EQ_f, EVERY_MEM, unhex_alt_def]
QED

Theorem isDigit_isHexDigit[local]:
  isDigit c ⇒ isHexDigit c
Proof
  rw [isDigit_def, isHexDigit_def]
QED

Theorem unhex_alt_less[local]:
  (isDigit c ⇒ unhex_alt c < 10) ∧ (isHexDigit c ⇒ unhex_alt c < 16)
Proof
  Cases_on ‘c’ >>
  rw [isDigit_def, isHexDigit_def, unhex_alt_def] >>
  gvs [LESS_OR_EQ, ASCIInumbersTheory.UNHEX_def, NUMERAL_LESS_THM]
QED

Theorem read_num_hex[local]:
  read_num 16 isHexDigit s i 0 =
    (num_from_hex_string
       (TAKE (scan_while isHexDigit s i - i) (DROP i (explode s))),
     scan_while isHexDigit s i)
Proof
  simp [read_num_thm, unhex_alt_less, s2n_UNHEX, EVERY_scan_while,
        ASCIInumbersTheory.num_from_hex_string_def]
QED

Theorem EVERY_isHexDigit_scan_while[local]:
  EVERY isHexDigit
    (TAKE (scan_while isDigit s i - i) (DROP i (explode s)))
Proof
  irule EVERY_MONOTONIC >> irule_at Any EVERY_scan_while >>
  simp [isDigit_isHexDigit]
QED

Theorem read_num_dec[local]:
  read_num 10 isDigit s i 0 =
    (num_from_dec_string
       (TAKE (scan_while isDigit s i - i) (DROP i (explode s))),
     scan_while isDigit s i)
Proof
  simp [read_num_thm, unhex_alt_less, s2n_UNHEX, EVERY_isHexDigit_scan_while,
        ASCIInumbersTheory.num_from_dec_string_def]
QED

Theorem read_num_dec_cons[local]:
  isDigit c ⇒
  read_num 10 isDigit s i (unhex_alt c) =
    (num_from_dec_string
       (c :: TAKE (scan_while isDigit s i - i) (DROP i (explode s))),
     scan_while isDigit s i)
Proof
  rw [ASCIInumbersTheory.num_from_dec_string_def] >>
  ‘unhex_alt c < 10 ∧ UNHEX c = unhex_alt c’
    by simp [unhex_alt_less, unhex_alt_def, isDigit_isHexDigit] >>
  simp [read_num_thm, unhex_alt_less, s2n_UNHEX, EVERY_isHexDigit_scan_while,
        s2n_CONS, LENGTH_scan_while]
QED

Theorem join_chunks_SNOC:
  k ≤ i ∧ i < strlen s ⇒
  explode (join_chunks s k (i + 1) acc) =
  explode (join_chunks s k i acc) ++ [strsub s i]
Proof
  simp [explode_join_chunks, TAKE_DROP_SNOC]
QED

Theorem join_chunks_new:
  explode (join_chunks s j j (substring s k (i - k) :: acc)) =
    explode (join_chunks s k i acc) ∧
  explode (join_chunks s j j (chr_to_str c :: substring s k (i - k) :: acc)) =
    explode (join_chunks s k i acc) ++ [c]
Proof
  rewrite_tac [explode_join_chunks] >>
  simp [explode_substring, mlstringTheory.chr_to_str_def]
QED

Theorem join_chunks_nil:
  join_chunks s k k acc = concat (REVERSE acc)
Proof
  rewrite_tac [GSYM explode_11, explode_join_chunks] >>
  simp [concat_thm]
QED

Theorem read_char_as_3digits_eq[local]:
  ∀s i.
    read_char_as_3digits (DROP i (explode s)) =
    OPTION_MAP (λc. (c, DROP (i + 3) (explode s))) (read_3digits s i)
Proof
  rpt gen_tac >> reverse (Cases_on ‘i + 2 < strlen s’)
  >- simp [read_char_as_3digits_def, read_3digits_def, LENGTH_TAKE_EQ] >>
  ‘DROP i (explode s) =
     strsub s i :: strsub s (i + 1) :: strsub s (i + 2) ::
     DROP (i + 3) (explode s)’ by (
    map_every (fn q => qspecl_then [‘s’,q] mp_tac DROP_explode_CONS)
      [‘i’,‘i+1’,‘i+2’] >> simp []) >>
  simp [read_char_as_3digits_def, read_3digits_def] >>
  Cases_on ‘isDigit (strsub s i)’ >> simp [] >>
  Cases_on ‘isDigit (strsub s (i + 1))’ >> simp [] >>
  Cases_on ‘isDigit (strsub s (i + 2))’ >> simp [LEFT_ADD_DISTRIB] >>
  IF_CASES_TAC >> simp []
QED

Theorem read_string_impl_thm[local]:
  ∀s k i acc loc.
    k ≤ i ⇒
    ∃t l j.
      read_string (DROP i (explode s)) (explode (join_chunks s k i acc)) loc =
        (t, l, DROP j (explode s)) ∧
      read_string_impl s k i acc loc = (token_of_sym t, l, j) ∧
      ∀n. t ≠ OtherS n
Proof
  ho_match_mp_tac read_string_impl_ind >> rpt gen_tac >> strip_tac >>
  strip_tac >>
  once_rewrite_tac [read_string_impl_def, read_string_def] >>
  Cases_on ‘strlen s ≤ i’
  >- (
    simp [DROP_explode_NIL, token_of_sym_def] >> qexists_tac ‘i’ >>
    simp [DROP_explode_NIL]) >>
  ‘DROP i (explode s) = strsub s i :: DROP (i + 1) (explode s)’
    by (irule DROP_explode_CONS >> simp []) >>
  gvs [join_chunks_new] >>
  IF_CASES_TAC >- simp [token_of_sym_def] >>
  IF_CASES_TAC >- simp [token_of_sym_def] >>
  IF_CASES_TAC >- gvs [join_chunks_SNOC] >>
  gvs [] >>
  qspecl_then [‘s’,‘i+1’] assume_tac read_char_as_3digits_eq >>
  reverse (Cases_on ‘i + 1 < strlen s’)
  >- (
    simp [DROP_explode_NIL, peek_def, escape_char_def, read_3digits_def,
          token_of_sym_def] >>
    qexists_tac ‘i+1’ >> simp [DROP_explode_NIL]) >>
  ‘DROP (i + 1) (explode s) = strsub s (i + 1) :: DROP (i + 2) (explode s)’
    by (qspecl_then [‘s’,‘i+1’] mp_tac DROP_explode_CONS >> simp []) >>
  gvs [peek_def] >>
  reverse (Cases_on ‘escape_char (strsub s (i + 1))’)
  >- gvs [escape_char_def, AllCaseEqs()] >>
  gvs [escape_char_def, AllCaseEqs()] >>
  Cases_on ‘read_3digits s (i + 1)’ >>
  Cases_on ‘isDigit (strsub s (i + 1))’ >>
  gvs [token_of_sym_def] >> gvs [read_3digits_def]
QED

Theorem read_FFIcall_impl_thm[local]:
  ∀s k i acc loc.
    k ≤ i ⇒
    ∃t l j.
      read_FFIcall (DROP i (explode s))
        (REVERSE (explode (join_chunks s k i acc))) loc =
        (t, l, DROP j (explode s)) ∧
      read_FFIcall_impl s k i acc loc = (token_of_sym t, l, j)
Proof
  ho_match_mp_tac read_FFIcall_impl_ind >> rw [] >>
  once_rewrite_tac [read_FFIcall_impl_def] >>
  Cases_on ‘strlen s ≤ i’
  >- (
    simp [DROP_explode_NIL, token_of_sym_def, read_FFIcall_def] >>
    qexists_tac ‘i’ >> simp [DROP_explode_NIL]) >>
  ‘DROP i (explode s) = strsub s i :: DROP (i + 1) (explode s)’
    by (irule DROP_explode_CONS >> simp []) >>
  gvs [read_FFIcall_def] >>
  IF_CASES_TAC >- simp [token_of_sym_def, SF SFY_ss] >>
  IF_CASES_TAC >- simp [token_of_sym_def, SF SFY_ss] >>
  IF_CASES_TAC >- gvs [join_chunks_new] >>
  gvs [join_chunks_SNOC, REVERSE_APPEND]
QED

Theorem skip_comment_impl_thm[local]:
  ∀s i d loc.
    skip_comment (DROP i (explode s)) d loc =
      OPTION_MAP (λ(j,l). (DROP j (explode s), l)) (skip_comment_impl s i d loc)
Proof
  ho_match_mp_tac skip_comment_impl_ind >> rw [] >>
  once_rewrite_tac [skip_comment_impl_def] >>
  reverse (Cases_on ‘i + 1 < strlen s’)
  >- (
    ‘DROP (i + 1) (explode s) = []’ by simp [DROP_explode_NIL] >>
    once_rewrite_tac [DROP_explode] >> rw [skip_comment_def]) >>
  ‘DROP i (explode s) =
     strsub s i :: strsub s (i + 1) :: DROP (i + 2) (explode s) ∧
   DROP (i + 1) (explode s) = strsub s (i + 1) :: DROP (i + 2) (explode s)’ by (
    map_every (fn q => qspecl_then [‘s’,q] mp_tac DROP_explode_CONS)
      [‘i’,‘i+1’] >> simp []) >>
  ‘∀c. ORD c = 10 ⇔ c = #"\n"’ by (Cases >> simp []) >>
  gvs [skip_comment_def] >>
  rw [] >> gvs []
QED

Theorem explode_substring_scan_while:
  ∀P s i.
    i < strlen s ⇒
    strsub s i :: TAKE (scan_while P s (i + 1) - (i + 1))
                       (DROP (i + 1) (explode s)) =
      explode (substring s i (scan_while P s (i + 1) - i)) ∧
    strlen (substring s i (scan_while P s (i + 1) - i)) =
      scan_while P s (i + 1) - i
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [‘P’,‘s’,‘i+1’] assume_tac scan_while_LESS_EQ >>
  conj_asm1_tac
  >- (
    ‘DROP i (explode s) = strsub s i :: DROP (i + 1) (explode s)’
      by (irule DROP_explode_CONS >> simp []) >>
    simp [explode_substring, TAKE_def]) >>
  rewrite_tac [GSYM LENGTH_explode] >>
  pop_assum (rewrite_tac o single o GSYM) >>
  simp [LENGTH_scan_while]
QED

Theorem ident_token_thm[local]:
  ∀acc n loc rest.
    ∃t. read_Ident_ret (MAP explode acc) (explode n) loc rest = (t,loc,rest) ∧
        token_of_sym t = ident_token acc n
Proof
  Cases >>
  rw [read_Ident_ret_def, ident_token_def] >>
  simp [token_of_sym_def, get_token_impl_thm, MAP_REVERSE, MAP_MAP_o,
        combinTheory.o_DEF]
QED

Theorem read_Ident_impl_thm[local]:
  ∀s i loc acc.
    ∃t l j.
      read_Ident (DROP i (explode s)) loc (MAP explode acc) =
        (t, l, DROP j (explode s)) ∧
      read_Ident_impl s i loc acc = (token_of_sym t, l, j)
Proof
  ho_match_mp_tac read_Ident_impl_ind >> rpt gen_tac >> strip_tac >>
  once_rewrite_tac [read_Ident_impl_def] >>
  Cases_on ‘strlen s ≤ i’
  >- (
    simp [DROP_explode_NIL, token_of_sym_def, read_Ident_def] >>
    qexists_tac ‘i’ >> simp [DROP_explode_NIL]) >>
  ‘DROP i (explode s) = strsub s i :: DROP (i + 1) (explode s)’
    by (irule DROP_explode_CONS >> simp []) >>
  gvs [read_Ident_def, read_while_scan_while, explode_substring_scan_while] >>
  IF_CASES_TAC
  >- (
    ‘explode (substring s i 1) = [strsub s i]’
      by (asm_rewrite_tac [explode_substring] >> simp []) >>
    IF_CASES_TAC >> simp [token_of_sym_def, get_token_impl_thm]) >>
  IF_CASES_TAC >- (simp [] >> metis_tac [ident_token_thm]) >>
  reverse IF_CASES_TAC >- simp [token_of_sym_def] >>
  qabbrev_tac ‘j = scan_while isAlphaNumPrime s (i + 1)’ >>
  Cases_on ‘strlen s ≤ j’
  >- (
    simp [DROP_explode_NIL, peek_def] >>
    metis_tac [ident_token_thm, DROP_explode_NIL]) >>
  ‘DROP j (explode s) = strsub s j :: DROP (j + 1) (explode s)’
    by (irule DROP_explode_CONS >> simp []) >>
  gvs [peek_def] >>
  IF_CASES_TAC >> gvs [] >> metis_tac [ident_token_thm]
QED

Theorem mk_char_token_thm[local]:
  (∀n. t ≠ OtherS n) ⇒
  mk_char_token (token_of_sym t) = token_of_sym (mkCharS t)
Proof
  Cases_on ‘t’ >>
  simp [token_of_sym_def, mkCharS_def, mk_char_token_def] >>
  rename1 ‘LENGTH l’ >> Cases_on ‘l’ >> rw []
QED

Theorem peek_cases[local]:
  ∀s i.
    peek s i = #"\000" ∧ DROP i (explode s) = [] ∧ strlen s ≤ i ∨
    DROP i (explode s) = peek s i :: DROP (i + 1) (explode s) ∧ i < strlen s
Proof
  rpt gen_tac >> Cases_on ‘strlen s ≤ i’ >- simp [peek_def, DROP_explode_NIL] >>
  disj2_tac >> simp [peek_def] >> irule DROP_explode_CONS >> simp []
QED

(* next_sym in terms of peek *)
Theorem next_sym_peek[local]:
  i < strlen s ⇒
  next_sym (DROP i (explode s)) loc =
    let c = strsub s i in
    let c1 = peek s (i + 1) in
    let c2 = peek s (i + 2) in
    let str1 = DROP (i + 1) (explode s) in
    let str2 = DROP (i + 2) (explode s) in
    let str3 = DROP (i + 3) (explode s) in
    if c = #"\n" then next_sym str1 (next_line loc) else
    if isSpace c then next_sym str1 (next_loc 1 loc) else
    if isDigit c then
      if c = #"0" ∧ c1 = #"w" then
        if isDigit c2 then
          let (n,rest) = read_while isDigit str2 [] in
            SOME (WordS (num_from_dec_string n),
                  Locs loc (next_loc (LENGTH n + 1) loc), rest)
        else if c2 = #"x" then
          let (n,rest) = read_while isHexDigit str3 [] in
            SOME (WordS (num_from_hex_string n),
                  Locs loc (next_loc (LENGTH n + 2) loc), rest)
        else
          SOME (ErrorS "expected digits after 0w", Locs loc (next_loc 1 loc), str2)
      else if c = #"0" ∧ c1 = #"x" then
        let (n,rest) = read_while isHexDigit str2 [] in
          SOME (NumberS (& (num_from_hex_string n)),
                Locs loc (next_loc (LENGTH n + 1) loc), rest)
      else
        let (n,rest) = read_while isDigit str1 [] in
          case read_frac_part rest of
          | NONE => SOME (NumberS (& (num_from_dec_string (c::n))),
                          Locs loc (next_loc (LENGTH n) loc), rest)
          | SOME (f,rest) =>
              SOME (DoubleS (string_to_fp64 (implode (c::n ++ f))),
                    Locs loc (next_loc (LENGTH n + LENGTH f) loc), rest)
    else if c = #"~" ∧ isDigit c1 then
      let (n,rest) = read_while isDigit str1 [] in
        case read_frac_part rest of
        | NONE => SOME (NumberS (0 - & (num_from_dec_string n)),
                        Locs loc (next_loc (LENGTH n) loc), rest)
        | SOME (f,rest) =>
            SOME (DoubleS (string_to_fp64 (implode (c::n ++ f))),
                  Locs loc (next_loc (LENGTH n + LENGTH f) loc), rest)
    else if c = #"'" then
      let (n,rest) = read_while isAlphaNumPrime str1 [c] in
        SOME (OtherS n, Locs loc (next_loc (LENGTH n - 1) loc), rest)
    else if c = #"\"" then
      let (t,loc',rest) = read_string str1 "" (next_loc 1 loc) in
        SOME (t, Locs loc loc', rest)
    else if c = #"*" ∧ c1 = #")" then
      SOME (ErrorS "unmatched end of comment", Locs loc (next_loc 1 loc), str2)
    else if c = #"#" ∧ c1 = #"\"" then
      let (t,loc',rest) = read_string str2 "" (next_loc 2 loc) in
        SOME (mkCharS t, Locs loc loc', rest)
    else if c = #"#" ∧ c1 = #"(" then
      let (t,loc',rest) = read_FFIcall str2 "" (next_loc 2 loc) in
        SOME (t, Locs loc loc', rest)
    else if c = #"(" ∧ c1 = #"*" then
      case skip_comment str2 0 (next_loc 2 loc) of
      | NONE => SOME (ErrorS "unterminated comment", Locs loc (next_loc 1 loc), "")
      | SOME (rest,loc') => next_sym rest loc'
    else if c = #"_" then SOME (OtherS "_", Locs loc loc, str1)
    else
      let (tok,end_loc,rest) = read_Ident (DROP i (explode s)) loc [] in
        SOME (tok, Locs loc end_loc, rest)
Proof
  strip_tac >> drule DROP_explode_CONS >> strip_tac >>
  asm_rewrite_tac [] >>
  qspecl_then [‘s’,‘i+1’] strip_assume_tac peek_cases >>
  qspecl_then [‘s’,‘i+2’] strip_assume_tac peek_cases >>
  gvs [Once next_sym_def, DROP_explode_NIL, EVAL “isDigit #"\000"”] >>
  rewrite_tac [METIS_PROVE [] “CHR n = strsub s i ⇔ strsub s i = CHR n”,
               METIS_PROVE [] “CHR n = peek s i ⇔ peek s i = CHR n”]
QED

Theorem isDigit_HD_DROP[local]:
  DROP i (explode s) ≠ "" ∧ isDigit (HD (DROP i (explode s))) ⇔
  isDigit (peek s i)
Proof
  qspecl_then [‘s’,‘i’] strip_assume_tac peek_cases >>
  asm_rewrite_tac [] >> simp [EVAL “isDigit #"\000"”]
QED

Theorem read_frac_part_thm[local]:
  read_frac_part (DROP i (explode s)) =
    let k = scan_frac_part s i in
      if k = i then NONE else
        SOME (TAKE (k - i) (DROP i (explode s)), DROP k (explode s))
Proof
  qspecl_then [‘isDigit’,‘s’,‘i+1’] assume_tac scan_while_LESS_EQ >>
  qspecl_then [‘s’,‘i’] strip_assume_tac peek_cases
  >- simp [read_frac_part_def, scan_frac_part_def] >>
  asm_rewrite_tac [read_frac_part_def, scan_frac_part_def, TL] >>
  simp [isDigit_HD_DROP, read_while_scan_while] >>
  Cases_on ‘peek s i = #"."’ >> simp [] >>
  IF_CASES_TAC >> simp [TAKE_def]
QED

Theorem LENGTH_scan_frac_part[local]:
  LENGTH (TAKE (scan_frac_part s i - i) (DROP i (explode s))) =
  scan_frac_part s i - i
Proof
  qspecl_then [‘isDigit’,‘s’,‘i+1’] assume_tac scan_while_LESS_EQ >>
  qspecl_then [‘isDigit’,‘s’,‘i+1’] assume_tac LENGTH_scan_while >>
  qspecl_then [‘s’,‘i’] strip_assume_tac peek_cases
  >- simp [scan_frac_part_def] >>
  asm_rewrite_tac [scan_frac_part_def] >>
  IF_CASES_TAC >> gvs [TAKE_def]
QED

(* the text of a number that has a fraction part *)
Theorem explode_substring_append[local]:
  i < strlen s ∧ i < j ∧ j ≤ k ⇒
  strsub s i :: (TAKE (j - (i + 1)) (DROP (i + 1) (explode s)) ++
                 TAKE (k - j) (DROP j (explode s))) =
  explode (substring s i (k - i))
Proof
  strip_tac >>
  ‘∃m n. j = i + 1 + m ∧ k = i + 1 + m + n’
    by (qexistsl_tac [‘j - (i + 1)’, ‘k - j’] >> simp []) >>
  ‘i + 1 + m + n - i = SUC (m + n)’ by simp [] >>
  drule DROP_explode_CONS >> strip_tac >>
  asm_rewrite_tac [explode_substring] >>
  simp [TAKE_SUM, DROP_DROP_T]
QED

Theorem next_token_impl_thm:
  ∀s i loc.
    next_token (DROP i (explode s)) loc =
      OPTION_MAP (λ(t,l,j). (t, l, DROP j (explode s)))
        (next_token_impl s i loc)
Proof
  ho_match_mp_tac next_token_impl_ind >> rpt gen_tac >> strip_tac >>
  once_rewrite_tac [next_token_impl_def] >>
  Cases_on ‘strlen s ≤ i’
  >- simp [DROP_explode_NIL, next_token_def, next_sym_def] >>
  gvs [NOT_LESS_EQUAL, next_token_def] >>
  drule next_sym_peek >> disch_then (rewrite_tac o single) >>
  qabbrev_tac ‘c = strsub s i’ >>
  qabbrev_tac ‘c1 = peek s (i + 1)’ >>
  simp_tac std_ss [LET_THM] >>
  Cases_on ‘c = #"\n"’ >- gvs [] >>
  Cases_on ‘isSpace c’ >- gvs [] >>
  asm_rewrite_tac [] >>
  Cases_on ‘isDigit c’
  >- suspend "digit" >>
  Cases_on ‘c = #"~" ∧ isDigit c1’
  >- suspend "neg" >>
  Cases_on ‘c = #"'"’
  >- suspend "tyvar" >>
  Cases_on ‘c = #"\""’
  >- suspend "string" >>
  Cases_on ‘c = #"*" ∧ c1 = #")"’ >- simp [token_of_sym_def] >>
  Cases_on ‘c = #"#" ∧ c1 = #"\""’
  >- suspend "char" >>
  Cases_on ‘c = #"#" ∧ c1 = #"("’
  >- suspend "ffi" >>
  Cases_on ‘c = #"(" ∧ c1 = #"*"’
  >- suspend "comment" >>
  asm_rewrite_tac [] >>
  Cases_on ‘c = #"_"’ >- simp [token_of_sym_def, get_token_def]
  >- suspend "ident"
QED

Resume next_token_impl_thm[digit]:
  qspecl_then [‘isDigit’,‘s’,‘i+1’] assume_tac scan_while_LESS_EQ >>
  qspecl_then [‘isDigit’,‘s’,‘i+2’] assume_tac scan_while_LESS_EQ >>
  qspecl_then [‘isHexDigit’,‘s’,‘i+2’] assume_tac scan_while_LESS_EQ >>
  qspecl_then [‘isHexDigit’,‘s’,‘i+3’] assume_tac scan_while_LESS_EQ >>
  simp [read_while_scan_while, read_num_dec, read_num_hex, read_num_dec_cons,
        LENGTH_scan_while, read_frac_part_thm] >>
  qabbrev_tac ‘j = scan_while isDigit s (i + 1)’ >>
  qspecl_then [‘s’,‘j’] assume_tac scan_frac_part_LESS_EQ >>
  qspecl_then [‘s’,‘scan_frac_part s j’,‘j’,‘i’] mp_tac
    (Q.GENL [‘s’,‘k’,‘j’,‘i’] explode_substring_append) >>
  simp [] >> strip_tac >>
  rpt IF_CASES_TAC >>
  simp [token_of_sym_def, LENGTH_scan_while, LENGTH_scan_frac_part] >>
  AP_THM_TAC >> AP_TERM_TAC >> simp []
QED

Resume next_token_impl_thm[neg]:
  qspecl_then [‘isDigit’,‘s’,‘i+1’] assume_tac scan_while_LESS_EQ >>
  simp [read_while_scan_while, read_num_dec, LENGTH_scan_while,
        read_frac_part_thm] >>
  qabbrev_tac ‘j = scan_while isDigit s (i + 1)’ >>
  qspecl_then [‘s’,‘j’] assume_tac scan_frac_part_LESS_EQ >>
  qspecl_then [‘s’,‘scan_frac_part s j’,‘j’,‘i’] mp_tac
    (Q.GENL [‘s’,‘k’,‘j’,‘i’] explode_substring_append) >>
  simp [] >> strip_tac >>
  IF_CASES_TAC >> simp [token_of_sym_def, LENGTH_scan_frac_part]
QED

Resume next_token_impl_thm[tyvar]:
  ‘∀x t. #"'"::t = explode x ⇒ get_token (explode x) = TyvarT x’
    by (Cases >> rw [] >> simp [get_token_def]) >>
  qspecl_then [‘isAlphaNumPrime’,‘s’,‘i’] mp_tac explode_substring_scan_while >>
  simp [read_while_scan_while, token_of_sym_def, LENGTH_scan_while] >>
  metis_tac []
QED

Resume next_token_impl_thm[string]:
  qspecl_then [‘s’,‘i+1’,‘i+1’,‘[]’,‘next_loc 1 loc’] strip_assume_tac
    read_string_impl_thm >>
  gvs [join_chunks_nil]
QED

Resume next_token_impl_thm[char]:
  qspecl_then [‘s’,‘i+2’,‘i+2’,‘[]’,‘next_loc 2 loc’] strip_assume_tac
    read_string_impl_thm >>
  gvs [join_chunks_nil, mk_char_token_thm]
QED

Resume next_token_impl_thm[ffi]:
  qspecl_then [‘s’,‘i+2’,‘i+2’,‘[]’,‘next_loc 2 loc’] strip_assume_tac
    read_FFIcall_impl_thm >>
  gvs [join_chunks_nil]
QED

Resume next_token_impl_thm[comment]:
  gvs [skip_comment_impl_thm] >>
  Cases_on ‘skip_comment_impl s (i + 2) 0 (next_loc 2 loc)’
  >- simp [token_of_sym_def, DROP_explode_NIL] >>
  PairCases_on ‘x’ >> gvs []
QED

Resume next_token_impl_thm[ident]:
  qspecl_then [‘s’,‘i’,‘loc’,‘[]’] strip_assume_tac read_Ident_impl_thm >>
  gvs []
QED

Finalise next_token_impl_thm;

Theorem lexer_impl_aux_thm[local]:
  ∀s i loc. lexer_impl_aux s i loc = lexer_fun_aux (DROP i (explode s)) loc
Proof
  ho_match_mp_tac lexer_impl_aux_ind >> rw [] >>
  once_rewrite_tac [lexer_impl_aux_def, lexer_fun_aux_def] >>
  simp [next_token_impl_thm] >>
  Cases_on ‘next_token_impl s i loc’ >> simp [] >>
  PairCases_on ‘x’ >> Cases_on ‘x1’ >> gvs []
QED

Theorem lexer_impl_thm:
  lexer_impl s = lexer_fun (explode s)
Proof
  simp [lexer_impl_def, lexer_fun_def, lexer_impl_aux_thm]
QED

(* lex_until_toplevel_semicolon *)

Definition lex_aux_def:
  lex_aux acc (d:num) input loc =
    case next_token input loc of
    | (* case: end of input *)
      NONE => NONE
    | (* case: token found *)
      SOME (token, Locs loc' loc'', rest) =>
        let new_acc = ((token, Locs loc' loc'')::acc) in
        let newloc = next_loc 1 loc'' in
          if token = SemicolonT /\ (d = 0) then SOME (REVERSE new_acc, newloc, rest)
          else
            if token = LetT then lex_aux new_acc (d + 1) rest newloc
            else if token = StructT then lex_aux new_acc (d + 1) rest newloc
            else if token = SigT then lex_aux new_acc (d + 1) rest newloc
            else if token = LparT then lex_aux new_acc (d + 1) rest newloc
            else if token = EndT then lex_aux new_acc (d - 1) rest newloc
            else if token = RparT then lex_aux new_acc (d - 1) rest newloc
            else lex_aux new_acc d rest newloc
Termination
  WF_REL_TAC `measure (LENGTH o FST o SND o SND)` >> rw[] >>
  imp_res_tac next_token_LESS
End

Definition lex_until_toplevel_semicolon_def:
  lex_until_toplevel_semicolon input = lex_aux [] 0 input
End

Theorem lex_aux_LESS[local]:
  !acc d input l.
      (lex_aux acc d input l = SOME (ts, l', rest)) ==>
      if acc = [] then LENGTH rest < LENGTH input
                  else LENGTH rest <= LENGTH input
Proof
  HO_MATCH_MP_TAC (fetch "-" "lex_aux_ind")
  THEN REPEAT STRIP_TAC THEN POP_ASSUM MP_TAC
  THEN ONCE_REWRITE_TAC [lex_aux_def]
  THEN Cases_on `next_token input l` THEN FULL_SIMP_TAC (srw_ss()) []
  THEN every_case_tac
  THEN FULL_SIMP_TAC (srw_ss()) [LET_DEF]
  THEN SRW_TAC [] [] THEN IMP_RES_TAC next_token_LESS
  THEN FULL_SIMP_TAC std_ss [] THEN RES_TAC
  THEN IMP_RES_TAC arithmeticTheory.LESS_TRANS
  THEN TRY (Cases_on `h`)
  THEN FULL_SIMP_TAC (srw_ss()) []
  THEN RES_TAC THEN IMP_RES_TAC arithmeticTheory.LESS_EQ_LESS_TRANS
  THEN IMP_RES_TAC (DECIDE ``n < m ==> n <= m:num``)
  THEN DECIDE_TAC
QED

Theorem lex_until_toplevel_semicolon_LESS:
   (lex_until_toplevel_semicolon input l = SOME (ts, l', rest)) ==>
    LENGTH rest < LENGTH input
Proof
  SIMP_TAC std_ss [lex_until_toplevel_semicolon_def]
  THEN REPEAT STRIP_TAC THEN IMP_RES_TAC lex_aux_LESS
  THEN FULL_SIMP_TAC std_ss []
QED

(* lex_until_toplevel_semicolon_alt *)

Definition lex_aux_alt_def:
  lex_aux_alt acc (d:num) input l =
    case next_sym input l of
    | (* case: end of input *)
      NONE => NONE
    | (* case: token found *)
      SOME (token, Locs loc' loc'', rest) =>
        let new_acc = ((token, Locs loc' loc'')::acc) in
        let newloc = next_loc 1 loc'' in
          if (token = OtherS ";") /\ (d = 0) then SOME (REVERSE new_acc, newloc, rest)
          else if MEM token [OtherS "let"; OtherS "struct";
                             OtherS "sig"; OtherS "("] then
            lex_aux_alt new_acc (d + 1) rest newloc
          else if MEM token [OtherS ")"; OtherS "end"] then
            lex_aux_alt new_acc (d - 1) rest newloc
          else lex_aux_alt new_acc d rest newloc
Termination
  WF_REL_TAC `measure (LENGTH o FST o SND o SND)` >> rw[] >>
  imp_res_tac next_sym_LESS
End

Definition lex_until_top_semicolon_alt_def:
  lex_until_top_semicolon_alt input = lex_aux_alt [] 0 input
End

Theorem lex_aux_alt_LESS[local]:
  !acc d input l.
      (lex_aux_alt acc d input l = SOME (ts, l', rest)) ==>
      if acc = [] then LENGTH rest < LENGTH input
                  else LENGTH rest <= LENGTH input
Proof
  HO_MATCH_MP_TAC (fetch "-" "lex_aux_alt_ind")
  THEN REPEAT STRIP_TAC THEN POP_ASSUM MP_TAC
  THEN ONCE_REWRITE_TAC [lex_aux_alt_def]
  THEN Cases_on `next_sym inputi l` THEN FULL_SIMP_TAC (srw_ss()) []
  THEN every_case_tac
  THEN FULL_SIMP_TAC (srw_ss()) [LET_DEF]
  THEN SRW_TAC [] [] THEN IMP_RES_TAC next_sym_LESS
  THEN FULL_SIMP_TAC std_ss [] THEN RES_TAC
  THEN IMP_RES_TAC arithmeticTheory.LESS_TRANS
  THEN TRY (Cases_on `h`) THEN FULL_SIMP_TAC (srw_ss()) []
  THEN RES_TAC THEN IMP_RES_TAC arithmeticTheory.LESS_EQ_LESS_TRANS
  THEN IMP_RES_TAC (DECIDE ``n < m ==> n <= m:num``)
  THEN DECIDE_TAC
QED

Theorem lex_until_top_semicolon_alt_LESS:
   (lex_until_top_semicolon_alt input l = SOME (ts, l', rest)) ==>
    LENGTH rest < LENGTH input
Proof
  SIMP_TAC std_ss [lex_until_top_semicolon_alt_def]
  THEN REPEAT STRIP_TAC THEN IMP_RES_TAC lex_aux_alt_LESS
  THEN FULL_SIMP_TAC std_ss []
QED

Theorem token_of_sym_EQ_LEMMA[local]:
  ((token_of_sym q = LetT) = (q = OtherS "let")) /\
  ((token_of_sym q = EndT) = (q = OtherS "end")) /\
  ((token_of_sym q = SigT) = (q = OtherS "sig")) /\
  ((token_of_sym q = StructT) = (q = OtherS "struct")) /\
  ((token_of_sym q = SemicolonT) = (q = OtherS ";")) /\
  ((token_of_sym q = RparT) = (q = OtherS ")")) /\
  ((token_of_sym q = LparT) = (q = OtherS "("))
Proof
  REPEAT STRIP_TAC THEN
  simp[token_of_sym_def,get_token_def,processIdent_def,LET_DEF,
       AllCaseEqs(), UNCURRY]
QED


Definition token_of_sym_loc_def:
  token_of_sym_loc (t, l) = (token_of_sym t, l)
End

val lex_aux_alt_thm = Q.prove(
  `!acc d input l.
      case lex_aux_alt acc d input l of
      | NONE => (lex_aux (MAP token_of_sym_loc acc) d input l = NONE)
      | SOME (ts, rest) => (lex_aux (MAP token_of_sym_loc acc) d input l =
                           SOME (MAP token_of_sym_loc ts,rest))`,
  HO_MATCH_MP_TAC (fetch "-" "lex_aux_alt_ind") THEN REPEAT STRIP_TAC
  THEN ONCE_REWRITE_TAC [lex_aux_alt_def,lex_aux_def]
  THEN SIMP_TAC std_ss [next_token_def]
  THEN Cases_on `next_sym input l` THEN1 EVAL_TAC
  THEN every_case_tac THEN FULL_SIMP_TAC (srw_ss()) [LET_DEF]
  THEN FULL_SIMP_TAC std_ss [token_of_sym_EQ_LEMMA]
  THEN SRW_TAC [] [] THEN FULL_SIMP_TAC (srw_ss()) [rich_listTheory.MAP_REVERSE]
  THEN FULL_SIMP_TAC (srw_ss()) [token_of_sym_loc_def,token_of_sym_def,get_token_def])
  |> Q.SPECL [`[]`,`0`] |> SIMP_RULE std_ss [MAP] ;

Theorem lex_until_top_semicolon_alt_thm:
   case lex_until_top_semicolon_alt input l of
    | NONE => (lex_until_toplevel_semicolon input l = NONE)
    | SOME (ts,rest) =>
        (lex_until_toplevel_semicolon input l = SOME (MAP token_of_sym_loc ts,rest))
Proof
  SIMP_TAC std_ss [lex_until_top_semicolon_alt_def,
    lex_until_toplevel_semicolon_def,lex_aux_alt_thm]
QED

(* lex_impl_all *)

Definition lex_impl_all_def:
  lex_impl_all input l =
    case lex_until_toplevel_semicolon input l of
      | NONE => []
      | SOME (t, loc, input') => t ::lex_impl_all input' loc
Termination
  WF_REL_TAC `measure (LENGTH o FST)` >>
   rw [] >>
   metis_tac [lex_until_toplevel_semicolon_LESS]
End

Definition lex_aux_tokens_def:
  lex_aux_tokens acc (d:num) input =
     case input of
       [] => NONE
     | (token, locs)::rest =>
         let new_acc = (token, locs)::acc in
           if token = SemicolonT /\ (d = 0) then
             SOME (REVERSE (new_acc),rest)
           else
             if token = LetT then
               lex_aux_tokens new_acc (d+1) rest
             else if token = StructT then
               lex_aux_tokens new_acc (d+1) rest
             else if token = SigT then
               lex_aux_tokens new_acc (d+1) rest
             else if token = LparT then
               lex_aux_tokens new_acc (d+1) rest
             else if token = EndT then
               lex_aux_tokens new_acc (d-1) rest
             else if token = RparT then
               lex_aux_tokens new_acc (d-1) rest
             else lex_aux_tokens new_acc d rest
End

Definition lex_until_toplevel_semicolon_tokens_def:
  lex_until_toplevel_semicolon_tokens input = lex_aux_tokens [] 0 input
End

Theorem lex_aux_tokens_LESS[local]:
  !acc d input.
      (lex_aux_tokens acc d input = SOME (t,rest)) ==>
      (if acc = [] then LENGTH rest < LENGTH input
                   else LENGTH rest <= LENGTH input)
Proof
  Induct_on `input`
  THEN1 (EVAL_TAC >> SRW_TAC [] [LENGTH] >> SRW_TAC [] [LENGTH])
  >> SIMP_TAC (srw_ss()) [Once lex_aux_tokens_def,LET_DEF]
  >> SRW_TAC [] [] >> RES_TAC
  >> FULL_SIMP_TAC std_ss [NOT_CONS_NIL]
  >> TRY (Cases_on `h`) >> RES_TAC
  >> FULL_SIMP_TAC (srw_ss()) [] >> RES_TAC
  >> FULL_SIMP_TAC (srw_ss()) [] >> RES_TAC
  >> Cases_on `q` >> Cases_on `d` >> fs[] >> res_tac >> fs[]
QED

Definition lex_impl_all_tokens_def:
  lex_impl_all_tokens input =
     case lex_until_toplevel_semicolon_tokens input of
       NONE => []
     | SOME (t,input) => t::lex_impl_all_tokens input
Termination
  WF_REL_TAC `measure LENGTH`
   >> SIMP_TAC std_ss [lex_until_toplevel_semicolon_tokens_def]
   >> METIS_TAC [lex_aux_tokens_LESS]
End

Theorem lex_aux_tokens_thm_1[local]:
  !input l acc d res1 res2.
      (lex_aux_tokens acc d (lexer_fun_aux input l) = res1) /\
      (lex_aux acc d input l = res2) ==>
      (case res2 of NONE => (res1 = NONE)
          | SOME (ts, l', rest) =>
              (res1 = SOME (ts, lexer_fun_aux rest l')))
Proof
  HO_MATCH_MP_TAC lexer_fun_aux_ind >> SIMP_TAC std_ss []
  >> REPEAT STRIP_TAC >> SIMP_TAC std_ss [Once lex_aux_def]
  >> ONCE_REWRITE_TAC [lexer_fun_aux_def]
  >> ONCE_REWRITE_TAC [lex_aux_tokens_def]
  >> Cases_on `next_token input l ` >> ASM_SIMP_TAC (srw_ss()) []
  >> Cases_on `x`
  >> Q.MATCH_ASSUM_RENAME_TAC `next_token input l = SOME (t,rest)`
  >> Cases_on `rest`
  >> Cases_on `q`
  >> FULL_SIMP_TAC (srw_ss()) []
  >> SRW_TAC [] [] >> SRW_TAC [] []
  >> ASM_SIMP_TAC std_ss [GSYM lexer_fun_aux_def]
  >> gvs[]
QED

Theorem lex_aux_tokens_thm[local] = lex_aux_tokens_thm_1 |> SIMP_RULE std_ss [];

Theorem lex_impl_all_tokens_thm[local]:
  !input l. lex_impl_all input l =
            lex_impl_all_tokens (lexer_fun_aux input l)
Proof
  HO_MATCH_MP_TAC (fetch "-" "lex_impl_all_ind") >> REPEAT STRIP_TAC
  >> SIMP_TAC std_ss [Once lex_impl_all_def,Once lex_impl_all_tokens_def]
  >> fs [lex_until_toplevel_semicolon_tokens_def]
  >> fs [lex_until_toplevel_semicolon_def]
  >> MP_TAC (lex_aux_tokens_thm |> Q.SPECL [`input`, `l`, `[]`,`0`])
  >> Cases_on `lex_aux [] 0 input l` >> fs[]
  >> Cases_on `x` >> Cases_on `r` >> fs[]
QED

Theorem lex_aux_tokens_thm_1[local]:
  !input d acc.
      case lex_aux_tokens acc d input of
        NONE => (toplevel_semi_dex (LENGTH acc) d input = NONE)
      | SOME (toks,rest) =>
          (toplevel_semi_dex (LENGTH acc) d input = SOME (LENGTH toks)) /\
          (REVERSE acc ++ input = toks ++ rest)
Proof
  Induct
  >> SIMP_TAC (srw_ss()) [Once lex_aux_tokens_def]
  >> ONCE_REWRITE_TAC [toplevel_semi_dex_def]
  >> SIMP_TAC std_ss [LET_DEF] >> Cases
  >> rw[]
  >> gvs [Once toplevel_semi_dex_def,LENGTH,arithmeticTheory.ADD1]
  >> qmatch_goalsub_abbrev_tac`lex_aux_tokens accc dd`
  >> first_x_assum (qspecl_then [`dd`,`accc`] assume_tac)
  >> gvs[AllCasePreds(),Abbr`accc`,ADD1,Abbr`dd`]
  >> gvs [Once toplevel_semi_dex_def,LENGTH,arithmeticTheory.ADD1]
  >> rw[]
QED

Theorem lex_aux_tokens_thm[local] = lex_aux_tokens_thm_1
  |> Q.SPECL [`input`,`0`,`[]`] |> SIMP_RULE std_ss [LENGTH];

Theorem split_top_level_semi_thm[local]:
  !input. split_top_level_semi input = lex_impl_all_tokens input
Proof
  HO_MATCH_MP_TAC split_top_level_semi_ind >> REPEAT STRIP_TAC
  >> SIMP_TAC std_ss [Once split_top_level_semi_def,Once lex_impl_all_tokens_def,
      Once lex_until_toplevel_semicolon_tokens_def]
  >> MP_TAC lex_aux_tokens_thm
  >> Cases_on `lex_aux_tokens [] 0 input` >> FULL_SIMP_TAC std_ss []
  >> Cases_on `x` >> FULL_SIMP_TAC (srw_ss()) []
  >> FULL_SIMP_TAC std_ss [TAKE_LENGTH_APPEND,DROP_LENGTH_APPEND]
  >> STRIP_TAC >> RES_TAC >> POP_ASSUM MP_TAC
  >> FULL_SIMP_TAC std_ss [TAKE_LENGTH_APPEND,DROP_LENGTH_APPEND]
QED

Theorem lexer_correct:
   !input. split_top_level_semi (lexer_fun_aux input l) = lex_impl_all input l
Proof
  SIMP_TAC std_ss [lex_impl_all_tokens_thm,split_top_level_semi_thm]
QED
