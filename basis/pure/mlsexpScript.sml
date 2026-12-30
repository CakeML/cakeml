(*
  Definition of a simple mlstring-based s-expression, includes
  parsing and pretty printing for these s-expressions.
*)
Theory mlsexp
Ancestors
  mlstring
Libs
  preamble

(*--------------------------------------------------------------*
   Definition of s-expression
 *--------------------------------------------------------------*)

Datatype:
  sexp = Atom mlstring | Expr (sexp list)
End

(*--------------------------------------------------------------*
   Lexing + parsing
 *--------------------------------------------------------------*)

Datatype:
  token = OPEN | CLOSE | SYMBOL mlstring
End

(* Functions may not consume the entire input (string), so they always return
   the rest of the string, independent of success or failure. *)
Type result[local,pp] = “:(α # string) + (β # string)”

Definition read_string_aux_def:
  read_string_aux [] acc =
    INL («read_string_aux: unterminated string literal», []) ∧
  read_string_aux (c::rest) acc =
    if c = #"\"" then INR (implode (REVERSE acc), rest) else
    if c = #"\\" then
      (case rest of
       | [] => read_string_aux rest acc (* causes error: unterminated string *)
       | (e::rest) =>
           (if e = #"\\" then read_string_aux rest (#"\\"::acc) else
            if e = #"\"" then read_string_aux rest (#"\""::acc) else
            if e = #"0"  then read_string_aux rest (#"\000"::acc) else
            if e = #"n"  then read_string_aux rest (#"\n"::acc) else
            if e = #"r"  then read_string_aux rest (#"\r"::acc) else
            if e = #"t"  then read_string_aux rest (#"\t"::acc) else
              INL («read_string_aux: unrecognised escape», rest)))
    else
      read_string_aux rest (c::acc)
End

(* Returns the string until a closing quote, and the rest of the input.
   Fails with an error message if closing quotes are missing or an
   unrecognised escape sequence occurs. *)
Definition read_string_def:
  read_string (input: string) : (mlstring, mlstring) result =
    read_string_aux input []
End

Theorem read_string_aux_length:
  ∀input acc.
    read_string_aux input acc = INR (s, rest) ⇒ LENGTH rest ≤ LENGTH input
Proof
  ho_match_mp_tac read_string_aux_ind \\ rw[]
  \\ pop_assum mp_tac
  \\ once_rewrite_tac[read_string_aux_def]
  \\ EVERY_CASE_TAC
  \\ rpt strip_tac \\ res_tac \\ gvs[]
QED

Theorem read_string_length:
  read_string input = INR (s, rest) ⇒ LENGTH rest ≤ LENGTH input
Proof
  rw[read_string_def] \\ imp_res_tac read_string_aux_length
QED

(* Returns the string until a closing parenthesis or whitespace, and the
   rest of the input.

   See usage in lex_aux as to why a "non-aux function" is exposing an
   accumulator. *)
Definition read_symbol_def:
  read_symbol [] acc =
    (implode (REVERSE acc), []) ∧
  read_symbol (c::cs) acc =
    if c = #")" ∨ isSpace c then (implode (REVERSE acc), (c::cs))
    else read_symbol cs (c::acc)
End

Theorem read_symbol_length:
  ∀input acc.
    read_symbol input acc = (s, rest) ⇒ LENGTH rest ≤ LENGTH input
Proof
  Induct
  \\ simp[read_symbol_def]
  \\ rw[read_symbol_def] \\ res_tac \\ gvs[]
QED

(* By tracking the depth, we can ensure we only lex one S-expression at a
   time. *)
Definition lex_aux_def:
  lex_aux depth [] acc : (mlstring, token list) result =
    (if depth = 0:num then INR (acc, [])
     else INL («lex_aux: missing closing parenthesis», [])) ∧
  lex_aux depth (c::cs) acc =
    if isSpace c then lex_aux depth cs acc
    else if c = #"(" then lex_aux (depth + 1) cs (OPEN::acc)
    else if c = #")" then
      (if depth = 0 then INL («lex_aux: too many closing parenthesis», cs)
       else if depth = 1 then INR (CLOSE::acc, cs)
       else lex_aux (depth - 1) cs (CLOSE::acc))
    else if c = #"\"" then
      case read_string cs of
      | INL (msg, rest) => INL (msg, rest)
      | INR (s, rest) =>
          if depth = 0 then INR ([SYMBOL s], rest)
          else lex_aux depth rest ((SYMBOL s)::acc)
    else
      (* We know that c is not a closing parenthesis or a space, so read_symbol
         (c::cs) [] is equivalent to read_symbol cs [c].

         The choice is an implementation detail relevant in the context of
         streams: If we interpret the input string as a stream and use the
         latter version of the call, the case split can be seen as consuming the
         first character.  If we insist on the former version, the case split
         can only peek at (not consume) c, and we must add calls to consume c in
         the other branches. *)
      case read_symbol cs [c] of
      | (s, rest) =>
          if depth = 0 then INR ([SYMBOL s], rest)
          else lex_aux depth rest ((SYMBOL s)::acc)
Termination
  wf_rel_tac ‘measure $ (λ(_, input, _). LENGTH input)’ \\ rw[]
  \\ imp_res_tac read_string_length \\ fs[]
  \\ fs[Once read_symbol_def]
  \\ gvs [AllCaseEqs()]
  \\ imp_res_tac read_symbol_length \\ fs[]
End

Theorem lex_aux_length:
  ∀depth input acc e rest.
    lex_aux depth input acc = INR (e,rest) ⇒ LENGTH rest ≤ LENGTH input
Proof
  ho_match_mp_tac lex_aux_ind \\ rw []
  \\ gvs [lex_aux_def,AllCaseEqs()]
  \\ imp_res_tac read_string_length \\ gvs []
  \\ imp_res_tac read_symbol_length \\ gvs []
QED

(* Tokenizes (at most) one S-expression, and returns the rest of the input.
   Fails with an error message if parentheses are unbalanced or
   read_string fails on a string literal. *)
Definition lex_def:
  lex (input: string) : (mlstring, token list) result =
    lex_aux 0 input []
End

Theorem lex_IMP_LENGTH_LESS:
  ∀input x rest. lex input = INR (x,rest) ⇒ LENGTH rest < LENGTH input ∨ x = []
Proof
  simp [AllCaseEqs(),PULL_EXISTS,lex_def]
  \\ rpt gen_tac
  \\ Cases_on ‘input’
  \\ fs [lex_aux_def,AllCaseEqs()]
  \\ CCONTR_TAC \\ gvs []
  \\ imp_res_tac lex_aux_length \\ gvs []
  \\ imp_res_tac read_string_length \\ gvs []
  \\ imp_res_tac read_symbol_length \\ gvs []
QED

Theorem test_lex[local]:
  lex " 1 2   3 " = INR ([SYMBOL «1»]," 2   3 ") ∧
  lex "\"\n \" 2" = INR ([SYMBOL «\n »]," 2") ∧
  lex " (1 2) 3 " = INR ([CLOSE; SYMBOL «2»; SYMBOL «1»; OPEN]," 3 ") ∧
  lex " (1 2) ) " = INR ([CLOSE; SYMBOL «2»; SYMBOL «1»; OPEN]," ) ") ∧
  lex " (1 2    " = INL («lex_aux: missing closing parenthesis», "") ∧
  lex " ) (1 2) " = INL («lex_aux: too many closing parenthesis», " (1 2) ")
Proof
  EVAL_TAC
QED

Definition parse_aux_def:
  parse_aux [] xs s = xs ∧
  parse_aux (CLOSE::rest) xs s = parse_aux rest [] (xs::s) ∧
  parse_aux (OPEN::rest) xs s =
    (case s of
     | [] => parse_aux rest xs s
     | (y::ys) => parse_aux rest ((Expr xs)::y) ys) ∧
  parse_aux ((SYMBOL sy)::rest) xs s = parse_aux rest ((Atom sy)::xs) s
End

(* Parses (at most) one S-expression, and returns the rest of the input.
   Fails exactly when lexing fails. *)
Definition parse_def:
  parse (input: string) : (mlstring, sexp) result =
    case lex input of
    | INL (msg, rest) => INL (msg, rest)
    | INR (rev_toks, rest) =>
        case parse_aux rev_toks [] [] of
        | [] => INL («parse: empty input», rest)
        | (v::_) => INR (v, rest)
End

Theorem parse_IMP_LENGTH_LESS:
  ∀input x rest. parse input = INR (x,rest) ⇒ LENGTH rest < LENGTH input
Proof
  rw [parse_def,AllCaseEqs(),PULL_EXISTS]
  \\ imp_res_tac lex_IMP_LENGTH_LESS
  \\ gvs [parse_aux_def]
QED

Theorem parse_space:
  parse (#"\n" :: xs) = parse xs
Proof
  simp [parse_def,lex_def]
  \\ simp [Once lex_aux_def,EVAL “isSpace #"\n"”]
QED

Theorem test_parse[local]:
  parse " 1 2 3 " = INR (Atom «1»," 2 3 ") ∧
  parse "(1 2 3)" = INR (Expr [Atom «1»; Atom «2»; Atom «3»],"") ∧
  parse "(()) ()" = INR (Expr [Expr []]," ()")
Proof
  EVAL_TAC
QED

Theorem read_string_aux_suffix[local]:
  ∀input acc s rest.
    read_string_aux input acc = INR (s,rest) ⇒ IS_SUFFIX input rest
Proof
  ho_match_mp_tac read_string_aux_ind \\ rpt conj_tac
  >- simp [read_string_aux_def]
  \\ rpt gen_tac \\ strip_tac \\ rpt gen_tac
  \\ simp [Once read_string_aux_def]
  \\ rw [] \\ gvs [AllCaseEqs()]
  \\ simp [IS_SUFFIX_CONS]
QED

Theorem read_symbol_suffix[local]:
  ∀input acc s rest.
    read_symbol input acc = (s,rest) ⇒ IS_SUFFIX input rest
Proof
  Induct \\ rw [read_symbol_def] \\ res_tac \\ simp [IS_SUFFIX_CONS]
QED

Theorem lex_aux_suffix[local]:
  ∀depth input acc toks rest.
    lex_aux depth input acc = INR (toks,rest) ⇒ IS_SUFFIX input rest
Proof
  ho_match_mp_tac lex_aux_ind \\ rw []
  \\ gvs [lex_aux_def, AllCaseEqs(), read_string_def]
  \\ imp_res_tac read_string_aux_suffix
  \\ imp_res_tac read_symbol_suffix
  \\ imp_res_tac IS_SUFFIX_TRANS
  \\ simp [IS_SUFFIX_CONS, IS_SUFFIX_REFL]
QED

(* The rest that parse returns is what is left of the input. *)
Theorem parse_suffix:
  parse input = INR (x,rest) ⇒ IS_SUFFIX input rest
Proof
  rw [parse_def, lex_def, AllCaseEqs()] \\ imp_res_tac lex_aux_suffix
QED

(* Function for parsing in the style of the Standard ML basis library.
   Only whitespace is allowed after the s-expression. *)
Definition fromString_def:
  fromString (input: mlstring) : sexp option =
    case parse (explode input) of
    | INL _ => NONE
    | INR (se, rest) => if EVERY isSpace rest then SOME se else NONE
End

(*--------------------------------------------------------------*
   Parsing by index
 *--------------------------------------------------------------*)

Definition sexp_escape_def:
  sexp_escape e =
    if e = #"\\" then SOME #"\\" else
    if e = #"\"" then SOME #"\"" else
    if e = #"0" then SOME #"\000" else
    if e = #"n" then SOME #"\n" else
    if e = #"r" then SOME #"\r" else
    if e = #"t" then SOME #"\t" else NONE
End

(* Reads a string literal from index i, and returns the index after its closing
   quote. The content is collected as chunks of the input: acc has the finished
   ones in reverse order, and the current one is from index k up to index i. *)
Definition sexp_string_impl_def:
  sexp_string_impl s k i acc =
    if strlen s ≤ i then
      INL «read_string_aux: unterminated string literal»
    else
      let c = strsub s i in
        if c = #"\"" then
          let chunk = substring s k (i - k) in
            INR (if NULL acc then chunk else concat (REVERSE (chunk::acc)),
                 i + 1)
        else if c ≠ #"\\" then sexp_string_impl s k (i + 1) acc else
        if strlen s ≤ i + 1 then
          INL «read_string_aux: unterminated string literal»
        else
          case sexp_escape (strsub s (i + 1)) of
          | NONE => INL «read_string_aux: unrecognised escape»
          | SOME e =>
              sexp_string_impl s (i + 2) (i + 2n)
                (chr_to_str e :: substring s k (i - k) :: acc)
Termination
  WF_REL_TAC ‘measure (λ(s,k,i,acc). strlen s - i)’
End

Definition is_symbol_end_def:
  is_symbol_end c ⇔ c = #")" ∨ isSpace c
End

(* The first index from i on that has a closing parenthesis or whitespace, or
   the length of s if there is none. *)
Definition symbol_end_def:
  symbol_end s i =
    case str_findi is_symbol_end i s of
    | NONE => strlen s
    | SOME j => j
End

Theorem symbol_end_bounds:
  i ≤ strlen s ⇒ i ≤ symbol_end s i ∧ symbol_end s i ≤ strlen s
Proof
  rw [symbol_end_def] \\ CASE_TAC \\ imp_res_tac str_findi_range \\ gvs []
QED

Theorem sexp_string_impl_bounds[local]:
  ∀s k i acc x j.
    sexp_string_impl s k i acc = INR (x,j) ⇒ i < j ∧ j ≤ strlen s
Proof
  ho_match_mp_tac sexp_string_impl_ind \\ rpt gen_tac \\ strip_tac
  \\ simp [Once sexp_string_impl_def] \\ rw [] \\ gvs [AllCaseEqs()]
QED

(* xs is the content, in reverse order, of the innermost open parenthesis;
   st has the content of the enclosing ones. *)
Definition parse_sexp_aux_def:
  parse_sexp_aux s i xs st =
    if strlen s ≤ i then
      INL (if NULL st then «parse: empty input»
           else «lex_aux: missing closing parenthesis»)
    else
      let c = strsub s i in
        if isSpace c then parse_sexp_aux s (i + 1) xs st
        else if c = #"(" then parse_sexp_aux s (i + 1) [] (xs::st)
        else if c = #")" then
          case st of
          | [] => INL «lex_aux: too many closing parenthesis»
          | ys::st =>
              let e = Expr (REVERSE xs) in
                if NULL st then INR (e, i + 1)
                else parse_sexp_aux s (i + 1) (e::ys) st
        else if c = #"\"" then
          case sexp_string_impl s (i + 1) (i + 1) [] of
          | INL msg => INL msg
          | INR (a,j) =>
              if NULL st then INR (Atom a, j)
              else parse_sexp_aux s j (Atom a::xs) st
        else
          let j = symbol_end s (i + 1) in
          let a = Atom (substring s i (j - i)) in
            if NULL st then INR (a, j) else parse_sexp_aux s j (a::xs) st
Termination
  WF_REL_TAC ‘measure (λ(s,i,xs,st). strlen s - i)’ \\ rw []
  \\ imp_res_tac sexp_string_impl_bounds \\ simp []
  \\ ‘i + 1 ≤ strlen s’ by simp []
  \\ imp_res_tac symbol_end_bounds \\ simp []
End

(* Parses one s-expression from index i, and returns the index after it. *)
Definition parse_sexp_impl_def:
  parse_sexp_impl s i = parse_sexp_aux s i [] []
End

(* Parses a string that has one s-expression, and whitespace around it. *)
Definition parse_sexp_whole_def:
  parse_sexp_whole s =
    case parse_sexp_impl s 0 of
    | INL msg => INL msg
    | INR (x,j) =>
        case str_findi (λc. ¬isSpace c) j s of
        | NONE => INR x
        | SOME _ => INL «unexpected input after s-expression»
End

(* parse_sexp_impl computes parse *)

Theorem explode_substring[local]:
  explode (substring s i n) = TAKE n (DROP i (explode s))
Proof
  Cases_on ‘s’ \\ rw [substring_def]
  \\ simp [SEG_TAKE_DROP, TAKE_LENGTH_TOO_LONG, DROP_LENGTH_TOO_LONG]
QED

Theorem DROP_explode_CONS[local]:
  i < strlen s ⇒
  DROP i (explode s) = strsub s i :: DROP (i + 1) (explode s)
Proof
  Cases_on ‘s’ \\ rw [] \\ irule DROP_EL_CONS \\ simp []
QED

Theorem DROP_explode_NIL[local]:
  strlen s ≤ i ⇒ DROP i (explode s) = []
Proof
  Cases_on ‘s’ \\ rw [DROP_LENGTH_TOO_LONG]
QED

Theorem symbol_end_step[local]:
  i < strlen s ⇒
  symbol_end s i =
    if is_symbol_end (strsub s i) then i else symbol_end s (i + 1)
Proof
  strip_tac \\ rewrite_tac [symbol_end_def]
  \\ CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [str_findi_def])) \\ rw []
QED

Theorem read_symbol_symbol_end[local]:
  ∀n s i acc.
    strlen s - i = n ∧ i ≤ strlen s ⇒
    read_symbol (DROP i (explode s)) acc =
      (implode (REVERSE acc ++
                TAKE (symbol_end s i - i) (DROP i (explode s))),
       DROP (symbol_end s i) (explode s))
Proof
  Induct \\ rpt strip_tac
  >- (
    ‘symbol_end s i = strlen s’
      by (imp_res_tac symbol_end_bounds \\ simp [])
    \\ simp [DROP_explode_NIL, read_symbol_def])
  \\ ‘i < strlen s’ by simp []
  \\ drule_then assume_tac DROP_explode_CONS
  \\ drule_then assume_tac symbol_end_step
  \\ Cases_on ‘is_symbol_end (strsub s i)’
  >- gvs [read_symbol_def, is_symbol_end_def]
  \\ last_x_assum $ qspecl_then [‘s’,‘i + 1’,‘strsub s i::acc’] mp_tac
  \\ qspecl_then [‘s’,‘i + 1’] mp_tac (GEN_ALL symbol_end_bounds)
  \\ gvs [read_symbol_def, is_symbol_end_def, TAKE_def]
QED

Theorem TAKE_DROP_SNOC[local]:
  k ≤ i ∧ i < strlen s ⇒
  TAKE (i + 1 - k) (DROP k (explode s)) =
  TAKE (i - k) (DROP k (explode s)) ++ [strsub s i]
Proof
  Cases_on ‘s’ \\ rw []
  \\ ‘i + 1 - k = (i - k) + 1’ by simp []
  \\ asm_rewrite_tac []
  \\ DEP_REWRITE_TAC [TAKE_EL_SNOC] \\ simp [EL_DROP, SNOC_APPEND]
QED

Theorem sexp_string_impl_thm[local]:
  ∀s k i acc.
    k ≤ i ⇒
    case sexp_string_impl s k i acc of
    | INL msg =>
        ∃rest. read_string_aux (DROP i (explode s))
                 (REVERSE (FLAT (MAP explode (REVERSE acc)) ++
                           TAKE (i - k) (DROP k (explode s)))) = INL (msg,rest)
    | INR (x,j) =>
        read_string_aux (DROP i (explode s))
          (REVERSE (FLAT (MAP explode (REVERSE acc)) ++
                    TAKE (i - k) (DROP k (explode s)))) =
        INR (x, DROP j (explode s))
Proof
  ho_match_mp_tac sexp_string_impl_ind \\ rw []
  \\ once_rewrite_tac [sexp_string_impl_def]
  \\ Cases_on ‘strlen s ≤ i’
  >- simp [DROP_explode_NIL, read_string_aux_def]
  \\ ‘DROP i (explode s) = strsub s i :: DROP (i + 1) (explode s)’
    by (irule DROP_explode_CONS \\ simp [])
  \\ gvs [read_string_aux_def]
  \\ Cases_on ‘strsub s i = #"\""’
  >- (
    rw [concat_thm, explode_substring]
    \\ gvs [NULL_EQ, GSYM explode_substring])
  \\ reverse (Cases_on ‘strsub s i = #"\\"’)
  >- gvs [TAKE_DROP_SNOC, REVERSE_APPEND]
  \\ gvs []
  \\ Cases_on ‘strlen s ≤ i + 1’
  >- simp [DROP_explode_NIL, read_string_aux_def]
  \\ ‘DROP (i + 1) (explode s) = strsub s (i + 1) :: DROP (i + 2) (explode s)’
    by (qspecl_then [‘s’,‘i + 1’] mp_tac (GEN_ALL DROP_explode_CONS)
        \\ simp [])
  \\ gvs [explode_substring, REVERSE_APPEND]
  \\ Cases_on ‘sexp_escape (strsub s (i + 1))’
  \\ gvs [sexp_escape_def, AllCaseEqs()]
QED

(* what parse_aux makes of the tokens that have been read, given the
   content xs and st of the open parentheses *)
Definition parse_aux_unwind_def:
  parse_aux_unwind xs [] ys s = REVERSE xs ++ ys ∧
  parse_aux_unwind xs (f::fs) ys s =
    case s of
    | [] => []
    | z::zs => parse_aux_unwind f fs (Expr (REVERSE xs ++ ys)::z) zs
End

Theorem parse_aux_unwind_CONS[local]:
  parse_aux_unwind (x::xs) st ys s = parse_aux_unwind xs st (x::ys) s
Proof
  Cases_on ‘st’ \\ simp [parse_aux_unwind_def]
  \\ once_rewrite_tac [GSYM APPEND_ASSOC] \\ simp []
QED

Theorem parse_sexp_aux_thm[local]:
  ∀s i xs st toks.
    (∀ys s.
       LENGTH st ≤ LENGTH s ⇒
       parse_aux toks ys s = parse_aux_unwind xs st ys s) ∧
    LAST (xs::st) = [] ⇒
    parse_sexp_aux s i xs st =
      case lex_aux (LENGTH st) (DROP i (explode s)) toks of
      | INL (msg,_) => INL msg
      | INR (toks,rest) =>
          case parse_aux toks [] [] of
          | [] => INL «parse: empty input»
          | (v::_) => INR (v, strlen s - LENGTH rest)
Proof
  ho_match_mp_tac parse_sexp_aux_ind \\ rw []
  \\ once_rewrite_tac [parse_sexp_aux_def]
  \\ Cases_on ‘strlen s ≤ i’
  >- (
    Cases_on ‘st’
    \\ gvs [DROP_explode_NIL, lex_aux_def, parse_aux_unwind_def])
  \\ ‘DROP i (explode s) = strsub s i :: DROP (i + 1) (explode s)’
    by (irule DROP_explode_CONS \\ simp [])
  \\ gvs [lex_aux_def]
  \\ Cases_on ‘isSpace (strsub s i)’
  >- gvs []
  \\ Cases_on ‘strsub s i = #"("’
  >- (
    gvs [ADD1]
    \\ first_x_assum irule \\ rw []
    \\ rename1 ‘parse_aux _ _ stk’ \\ Cases_on ‘stk’
    \\ gvs [parse_aux_def, parse_aux_unwind_def])
  \\ Cases_on ‘strsub s i = #")"’
  >- (
    namedCases_on ‘st’ ["","ys st1"] \\ gvs []
    \\ Cases_on ‘st1’
    \\ gvs [parse_aux_def, parse_aux_unwind_def, parse_aux_unwind_CONS])
  \\ Cases_on ‘strsub s i = #"\""’
  >- (
    qspecl_then [‘s’,‘i + 1’,‘i + 1’,‘[]’] mp_tac sexp_string_impl_thm
    \\ simp [read_string_def]
    \\ namedCases_on ‘sexp_string_impl s (i + 1) (i + 1) []’ ["msg","res"]
    >- (rw [] \\ simp [])
    \\ PairCases_on ‘res’ \\ simp [] \\ strip_tac
    \\ imp_res_tac sexp_string_impl_bounds
    \\ Cases_on ‘st’ >- simp [parse_aux_def]
    \\ gvs [] \\ first_x_assum irule \\ rw []
    \\ simp [parse_aux_def, parse_aux_unwind_CONS])
  \\ ‘i + 1 ≤ strlen s’ by simp []
  \\ drule_then strip_assume_tac symbol_end_bounds
  \\ ‘read_symbol (DROP (i + 1) (explode s)) [strsub s i] =
      (substring s i (symbol_end s (i + 1) - i),
       DROP (symbol_end s (i + 1)) (explode s))’ by (
    simp [read_symbol_symbol_end]
    \\ rewrite_tac [GSYM explode_11, explode_substring]
    \\ simp [TAKE_def])
  \\ gvs []
  \\ Cases_on ‘st’ >- simp [parse_aux_def]
  \\ gvs [] \\ first_x_assum irule \\ rw []
  \\ simp [parse_aux_def, parse_aux_unwind_CONS]
QED

Theorem parse_sexp_impl_thm:
  parse_sexp_impl s i =
    case parse (DROP i (explode s)) of
    | INL (msg,_) => INL msg
    | INR (x,rest) => INR (x, strlen s - LENGTH rest)
Proof
  simp [parse_sexp_impl_def, parse_def, lex_def]
  \\ qspecl_then [‘s’,‘i’,‘[]’,‘[]’,‘[]’] mp_tac parse_sexp_aux_thm
  \\ simp [parse_aux_def, parse_aux_unwind_def] \\ rw []
  \\ rpt (CASE_TAC \\ gvs [])
QED

(* The returned index is after the start index, and what is left of the input
   from there is what parse returns. *)
Theorem parse_sexp_impl_INR:
  parse_sexp_impl s i = INR (x,j) ⇒
  i < j ∧ j ≤ strlen s ∧
  parse (DROP i (explode s)) = INR (x, DROP j (explode s))
Proof
  simp [parse_sexp_impl_thm, AllCaseEqs()] \\ strip_tac \\ gvs []
  \\ drule parse_IMP_LENGTH_LESS
  \\ drule parse_suffix
  \\ simp [IS_SUFFIX_APPEND]
  \\ disch_then $ qx_choose_then ‘pre’ assume_tac \\ strip_tac
  \\ ‘LENGTH (DROP i (explode s)) = LENGTH pre + LENGTH rest’
    by asm_rewrite_tac [LENGTH_APPEND]
  \\ ‘DROP (LENGTH pre) (DROP i (explode s)) = rest’
    by asm_rewrite_tac [DROP_LENGTH_APPEND]
  \\ ‘strlen s - LENGTH rest = LENGTH pre + i’ by fs []
  \\ fs [DROP_DROP_T]
QED

Theorem str_findi_not_space[local]:
  ∀n s i.
    strlen s - i = n ⇒
    (str_findi (λc. ¬isSpace c) i s = NONE ⇔ EVERY isSpace (DROP i (explode s)))
Proof
  Induct \\ rpt strip_tac \\ simp [Once str_findi_def]
  >- simp [DROP_explode_NIL]
  \\ ‘i < strlen s’ by simp []
  \\ drule_then assume_tac DROP_explode_CONS
  \\ rw []
QED

Theorem parse_sexp_whole_thm:
  parse_sexp_whole s =
    case parse (explode s) of
    | INL (msg,_) => INL msg
    | INR (x,rest) =>
        if EVERY isSpace rest then INR x
        else INL «unexpected input after s-expression»
Proof
  simp [parse_sexp_whole_def]
  \\ namedCases_on ‘parse_sexp_impl s 0’ ["msg","res"]
  >- gvs [parse_sexp_impl_thm, AllCaseEqs()]
  \\ PairCases_on ‘res’
  \\ drule_then strip_assume_tac parse_sexp_impl_INR
  \\ gvs [GSYM str_findi_not_space]
  \\ Cases_on ‘str_findi (λc. ¬isSpace c) res1 s’ \\ simp []
QED

Theorem fromString_eq_parse_sexp_whole:
  fromString s =
    case parse_sexp_whole s of
    | INL _ => NONE
    | INR x => SOME x
Proof
  rw [fromString_def, parse_sexp_whole_thm]
  \\ rpt (CASE_TAC \\ gvs [])
QED

(* parse reports empty input exactly when there is only whitespace *)

Theorem sexp_string_impl_not_empty[local]:
  ∀s k i acc. sexp_string_impl s k i acc ≠ INL «parse: empty input»
Proof
  ho_match_mp_tac sexp_string_impl_ind \\ rw []
  \\ simp [Once sexp_string_impl_def] \\ rw [] \\ gvs []
  \\ CASE_TAC \\ gvs []
QED

Theorem parse_sexp_aux_not_empty[local]:
  ∀s i xs st.
    st ≠ [] ⇒ parse_sexp_aux s i xs st ≠ INL «parse: empty input»
Proof
  ho_match_mp_tac parse_sexp_aux_ind \\ rpt gen_tac \\ strip_tac
  \\ once_rewrite_tac [parse_sexp_aux_def]
  \\ Cases_on ‘st’ \\ gvs []
  \\ rw [] \\ gvs [NULL_EQ]
  \\ namedCases_on ‘sexp_string_impl s (i + 1) (i + 1) []’ ["msg","res"]
  >- (strip_tac \\ gvs [sexp_string_impl_not_empty])
  \\ PairCases_on ‘res’ \\ gvs []
QED

Theorem parse_sexp_aux_empty[local]:
  ∀n s i xs.
    strlen s - i = n ∧
    parse_sexp_aux s i xs [] = INL «parse: empty input» ⇒
    EVERY isSpace (DROP i (explode s))
Proof
  Induct \\ rpt strip_tac
  >- simp [DROP_explode_NIL]
  \\ ‘i < strlen s’ by simp []
  \\ drule_then assume_tac DROP_explode_CONS
  \\ qpat_x_assum ‘parse_sexp_aux _ _ _ _ = _’ mp_tac
  \\ simp [Once parse_sexp_aux_def]
  \\ rw [parse_sexp_aux_not_empty]
  >- (first_x_assum irule \\ simp [] \\ first_assum $ irule_at Any)
  \\ gvs [AllCaseEqs(), sexp_string_impl_not_empty]
QED

Theorem lex_aux_spaces:
  ∀t rest ts depth.
    EVERY isSpace t ⇒
    lex_aux depth (t ++ rest) ts = lex_aux depth rest ts
Proof
  Induct \\ rw [] \\ simp [Once lex_aux_def]
QED

Theorem lex_spaces:
  EVERY isSpace s ⇒ lex s = INR ([],[])
Proof
  strip_tac
  \\ drule_then (qspec_then ‘[]’ assume_tac) lex_aux_spaces
  \\ gvs [lex_def, lex_aux_def]
QED

Theorem parse_empty:
  parse s = INL («parse: empty input»,rest) ⇔ EVERY isSpace s ∧ rest = []
Proof
  reverse eq_tac
  >- simp [parse_def, lex_spaces, parse_aux_def]
  \\ strip_tac
  \\ qspecl_then [‘implode s’,‘0’] mp_tac (GEN_ALL parse_sexp_impl_thm)
  \\ simp [parse_sexp_impl_def] \\ strip_tac
  \\ imp_res_tac parse_sexp_aux_empty
  \\ gvs [parse_def, lex_spaces, parse_aux_def]
QED

Theorem test_parse_sexp_impl[local]:
  parse_sexp_impl «(a b) (c)» 0 = INR (Expr [Atom «a»; Atom «b»], 5) ∧
  parse_sexp_impl «(a b) (c)» 5 = INR (Expr [Atom «c»], 9) ∧
  parse_sexp_impl «(a b) (c)» 9 = INL «parse: empty input» ∧
  parse_sexp_impl «ab \"c\\n\" d» 0 = INR (Atom «ab», 2) ∧
  parse_sexp_impl «ab \"c\\n\" d» 2 = INR (Atom «c\n», 8) ∧
  parse_sexp_impl «a» 5 = INL «parse: empty input» ∧
  parse_sexp_impl «\"\"» 0 = INR (Atom «», 2) ∧
  parse_sexp_impl «(a b» 0 = INL «lex_aux: missing closing parenthesis» ∧
  parse_sexp_impl «)» 0 = INL «lex_aux: too many closing parenthesis» ∧
  parse_sexp_impl «\"a» 0 =
    INL «read_string_aux: unterminated string literal» ∧
  parse_sexp_impl «\"\\x\"» 0 = INL «read_string_aux: unrecognised escape»
Proof
  EVAL_TAC
QED

Theorem test_fromString[local]:
  fromString «(a b)» = SOME (Expr [Atom «a»; Atom «b»]) ∧
  fromString « (a b) \r\n» = SOME (Expr [Atom «a»; Atom «b»]) ∧
  fromString «(a b) junk» = NONE ∧
  fromString «(a b))» = NONE ∧
  fromString «a b» = NONE ∧
  parse_sexp_whole «a b» = INL «unexpected input after s-expression»
Proof
  EVAL_TAC
QED

(*--------------------------------------------------------------*
   Pretty printing of str_tree
 *--------------------------------------------------------------*)

Datatype:
  str_tree = Str mlstring
           | Trees (str_tree list)
           | GrabLine str_tree
End

Datatype:
  pretty = Parenthesis pretty
         | String mlstring
         | Append pretty bool pretty
         | Size num pretty
End

Definition newlines_def:
  newlines [] = String «» ∧
  newlines [x] = x ∧
  newlines (x::xs) = Append x T (newlines xs)
End

Definition v2pretty_def:
  (v2pretty v =
     case v of
     | Str s => String s
     | GrabLine w => Size 100000 (v2pretty w)
     | Trees l => Parenthesis (newlines (vs2pretty l))) ∧
  (vs2pretty vs =
     case vs of
     | [] => []
     | (v::vs) => v2pretty v :: vs2pretty vs)
End

Definition get_size_def:
  get_size (Size n x) = n ∧
  get_size (Append x _ y) = get_size x + get_size y + 1 ∧
  get_size (Parenthesis x) = get_size x + 2 ∧
  get_size _ = 0
End

Definition get_next_size_def:
  get_next_size (Size n x) = n ∧
  get_next_size (Append x _ y) = get_next_size x ∧
  get_next_size (Parenthesis x) = get_next_size x + 2 ∧
  get_next_size _ = 0
End

Definition annotate_def:
  annotate (String s) = Size (strlen s) (String s) ∧
  annotate (Parenthesis b) =
    (let b = annotate b in
       Size (get_size b + 2) (Parenthesis b)) ∧
  annotate (Append b1 n b2) =
    (let b1 = annotate b1 in
     let b2 = annotate b2 in
       (* Size (get_size b1 + get_size b2 + 1) *) (Append b1 n b2)) ∧
  annotate (Size n b) = Size n (annotate b)
End

Definition remove_all_def:
  remove_all (Parenthesis v) = Parenthesis (remove_all v) ∧
  remove_all (String v1) = String v1 ∧
  remove_all (Append v2 _ v3) = Append (remove_all v2) F (remove_all v3) ∧
  remove_all (Size v4 v5) = remove_all v5
End

Definition smart_remove_def:
  smart_remove i k (Size n b) =
    (if k + n < 70 then remove_all b else smart_remove i k b) ∧
  smart_remove i k (Parenthesis v) = Parenthesis (smart_remove (i+1) (k+1) v) ∧
  smart_remove i k (String v1) = String v1 ∧
  smart_remove i k (Append v2 b v3) =
    let n2 = get_size v2 in
    let n3 = get_next_size v3 in
      if k + n2 + n3 < 50 then
        Append (smart_remove i k v2) F (smart_remove i (k+n2) v3)
      else
        Append (smart_remove i k v2) T (smart_remove i i v3)
End

Definition flatten_def:
  flatten indent (Size n p) s = flatten indent p s ∧
  flatten indent (Parenthesis p) s =
    «(» :: flatten (concat [indent; «   »]) p («)» :: s) ∧
  flatten indent (String t) s = t :: s ∧
  flatten indent (Append p1 b p2) s =
    flatten indent p1 ((if b then indent else « ») :: flatten indent p2 s)
End

Definition str_tree_to_strs_def:
  str_tree_to_strs end v = flatten «\n» (smart_remove 0 0 (annotate (v2pretty v))) [end]
End

Theorem test1_str_tree_to_strs[local]:
  concat (str_tree_to_strs «»
                           (Trees [Str «hello»;
                                   Str «there»])) =
  «(hello there)»
Proof
  EVAL_TAC
QED

Theorem test2_str_tree_to_strs[local]:
  concat (str_tree_to_strs «»
                           (Trees [Str «test»;
                                   GrabLine (Str «hi»);
                                   GrabLine (Str «there»)])) =
  «(test\n   hi\n   there)»
Proof
  EVAL_TAC
QED

(*--------------------------------------------------------------*
   Pretty printing of sexp
 *--------------------------------------------------------------*)

Definition is_safe_char_def:
  is_safe_char c ⇔ ~MEM c "()\"\000" ∧ ¬isSpace c
End

Definition str_every_def:
  str_every p n s =
    if n = 0 then T else
      p (strsub s (n-1)) ∧ str_every p (n-1:num) s
End

Definition make_str_safe_def:
  make_str_safe s =
    if s = «» then strlit "\"\"" else
    if str_every is_safe_char (strlen s) s then s else escape_str s
End

Definition sexp2tree_def:
  sexp2tree (Atom s) = Str (make_str_safe s) ∧
  sexp2tree (Expr l) = Trees (sexp2trees l) ∧
  sexp2trees [] = [] ∧
  sexp2trees (v::vs) = sexp2tree v :: sexp2trees vs
End

Definition sexp_to_app_list_def:
  sexp_to_app_list (Atom s) = List [make_str_safe s] ∧
  sexp_to_app_list (Expr l) =
    Append (List [«(»])
           (Append (sexps_to_app_list l) (List [«)»])) ∧
  sexps_to_app_list [] = List [] ∧
  sexps_to_app_list (v::vs) =
    if NULL vs then sexp_to_app_list v
    else Append (sexp_to_app_list v)
                (Append (List [« »]) (sexps_to_app_list vs))
End

Definition sexp_to_string_def:
  sexp_to_string s = concat (append (sexp_to_app_list s))
End

Definition sexp_to_pretty_string_def:
  sexp_to_pretty_string s = concat (str_tree_to_strs «\n» (sexp2tree s))
End

(*--------------------------------------------------------------*
   Proofs relating parsing with pretty prniting
 *--------------------------------------------------------------*)

Definition to_tokens_def:
  to_tokens (Atom a)  = [SYMBOL a] ∧
  to_tokens (Expr xs) = [OPEN] ++ FLAT (MAP (λx. to_tokens x) xs) ++ [CLOSE]
End

Theorem parse_aux_to_tokens_lemma[local]:
  ∀x xs s rest.
    parse_aux (REVERSE (to_tokens x) ++ rest) xs s =
    parse_aux rest (x::xs) s
Proof
  ho_match_mp_tac to_tokens_ind \\ rpt strip_tac
  >- fs [to_tokens_def,parse_aux_def]
  \\ fs [to_tokens_def,parse_aux_def]
  \\ qsuff_tac
     ‘∀rest ys s.
        parse_aux (REVERSE (FLAT (MAP (λx. to_tokens x) xs)) ++ rest) ys s =
        parse_aux rest (xs ++ ys) s’
  >-
   (strip_tac
    \\ full_simp_tac std_ss [SF ETA_ss, GSYM APPEND_ASSOC]
    \\ simp [parse_aux_def])
  \\ Induct_on ‘xs’ using SNOC_INDUCT >- fs []
  \\ fs [SF DNF_ss, SNOC_APPEND]
  \\ full_simp_tac std_ss [GSYM APPEND_ASSOC, APPEND]
QED

Theorem parse_aux_to_tokens_thm:
  parse_aux (REVERSE (to_tokens x)) [] [] = [x]
Proof
  CONV_TAC (PATH_CONV "lrl" (ONCE_REWRITE_CONV [GSYM APPEND_NIL |> cj 1]))
  \\ rewrite_tac [parse_aux_to_tokens_lemma] \\ fs [parse_aux_def]
QED

Theorem str_every_thm:
  ∀P i m. str_every P i m ∧ i ≤ strlen m ⇒ ∀k. k < i ⇒ P $ EL k (explode m)
Proof
  Induct_on ‘i’\\ fs []
  \\ simp [Once str_every_def] \\ rw []
  \\ last_x_assum drule \\ gvs []
  \\ ‘k = i ∨ k < i’ by decide_tac
  \\ fs [] \\ Cases_on ‘m’ \\ gvs [strsub_def]
QED

Theorem read_symbol_thm:
  ∀t s acc.
    EVERY is_safe_char t ∧ (s ≠ "" ⇒ isSpace (HD s) ∨ HD s = #")") ⇒
    read_symbol (t ++ s) acc = (implode (REVERSE acc ++ t), s)
Proof
  Induct
  >- (rw [] \\ Cases_on ‘s’ \\ gvs [read_symbol_def])
  \\ gvs [] \\ rw []
  \\ gvs [read_symbol_def]
  \\ simp_tac std_ss [GSYM APPEND_ASSOC,APPEND, AllCaseEqs()]
  \\ gvs [is_safe_char_def]
QED

Theorem read_string_aux_thm:
  ∀xs s acc.
    read_string_aux (STRCAT (STRCAT (CONCAT (MAP char_escaped xs)) "\"") s) acc =
    INR (implode (REVERSE acc ++ xs), s)
Proof
  Induct
  \\ simp [read_string_def,read_string_aux_def]
  \\ gvs [char_escaped_def,char_escape_seq_def]
  \\ rw [] \\ gvs []
  \\ gvs [read_string_aux_def]
  \\ simp_tac std_ss [GSYM APPEND_ASSOC,APPEND]
QED

Theorem lex_aux_make_str_safe:
  ∀m s ts depth.
    (s ≠ "" ⇒ isSpace (HD s) ∨ HD s = #")") ∧
    (depth = 0 ⇒ ts = []) ⇒
    lex_aux depth (STRCAT (case make_str_safe m of strlit x => x) s) ts =
    if depth = 0 then INR (SYMBOL m::ts,s)
    else lex_aux depth s (SYMBOL m::ts)
Proof
  rpt gen_tac
  \\ simp [make_str_safe_def]
  \\ IF_CASES_TAC \\ fs []
  >-
   (simp [Once lex_aux_def, EVAL “isSpace #"\""”]
    \\ simp [Once read_string_def]
    \\ simp [Once read_string_aux_def])
  \\ IF_CASES_TAC \\ fs []
  >-
   (dxrule str_every_thm \\ simp []
    \\ Cases_on ‘m’ \\ gvs []
    \\ rpt strip_tac
    \\ rename [‘lex_aux depth (STRCAT input s) ts’]
    \\ ‘EVERY is_safe_char input’ by gvs [EVERY_EL]
    \\ qpat_x_assum ‘∀_._’ kall_tac
    \\ Cases_on ‘input’ \\ gvs []
    \\ gvs [lex_aux_def,is_safe_char_def]
    \\ DEP_REWRITE_TAC [read_symbol_thm]
    \\ simp [])
  \\ simp [escape_str_def]
  \\ simp [Once lex_aux_def, EVAL “isSpace #"\""”]
  \\ simp [read_string_def,read_string_aux_thm]
QED

Theorem flatten_acc:
  ∀x indent s. flatten indent x s = flatten indent x [] ++ s
Proof
  Induct
  \\ once_rewrite_tac [flatten_def]
  \\ simp_tac std_ss []
  \\ rpt $ pop_assum $ once_rewrite_tac o single
  \\ fs []
QED

Theorem lex_aux_sexp2tree:
  (∀x s ts depth m n indent.
     (s ≠ "" ⇒ isSpace (HD s) ∨ HD s = #")") ∧
     (depth = 0 ⇒ ts = []) ∧
     indent ≠ «» ∧ EVERY isSpace (explode indent) ⇒
     lex_aux depth
             (STRCAT
              (explode
               (concat
                (flatten indent
                         (smart_remove m n (annotate (v2pretty (sexp2tree x))))
                         []))) s) ts =
     (if depth = 0 then INR (REVERSE (to_tokens x) ++ ts,s)
      else lex_aux depth s (REVERSE (to_tokens x) ++ ts)) ∧
     lex_aux depth
             (STRCAT
              (explode
               (concat
                (flatten indent
                         (remove_all (annotate (v2pretty (sexp2tree x))))
                         []))) s) ts =
     (if depth = 0 then INR (REVERSE (to_tokens x) ++ ts,s)
      else lex_aux depth s (REVERSE (to_tokens x) ++ ts))) ∧
  (∀xs s ts depth indent m n.
     (s ≠ "" ⇒ isSpace (HD s) ∨ HD s = #")") ∧ depth ≠ 0 ∧
     indent ≠ «» ∧ EVERY isSpace (explode indent) ⇒
     lex_aux depth
             (STRCAT
              (explode
               (concat
                (flatten indent
                  (smart_remove m n (annotate (newlines (vs2pretty (sexp2trees xs)))))
                  []))) s) ts =
     (lex_aux depth s (REVERSE (FLAT (MAP to_tokens xs)) ++ ts)) ∧
     lex_aux depth
             (STRCAT
              (explode
               (concat
                (flatten indent
                  (remove_all (annotate (newlines (vs2pretty (sexp2trees xs)))))
                  []))) s) ts =
     (lex_aux depth s (REVERSE (FLAT (MAP to_tokens xs)) ++ ts)))
Proof
  ho_match_mp_tac sexp2tree_ind \\ rpt conj_tac
  >- (* Atom *) (
    qx_gen_tac ‘a’
    \\ simp [sexp2tree_def]
    \\ simp [str_tree_to_strs_def,v2pretty_def]
    \\ simp [annotate_def,to_tokens_def]
    \\ simp [smart_remove_def,remove_all_def, flatten_def]
    \\ rpt strip_tac
    \\ drule_all lex_aux_make_str_safe
    \\ Cases_on ‘make_str_safe a’ \\ simp []
    \\ disch_then $ qspec_then ‘a’ mp_tac \\ simp [])
  >- (* Expr *) (
    qx_gen_tac ‘xs’ \\ strip_tac
    \\ rpt gen_tac \\ strip_tac
    \\ simp [sexp2tree_def]
    \\ once_rewrite_tac [v2pretty_def]
    \\ simp [annotate_def,remove_all_def,smart_remove_def]
    \\ IF_CASES_TAC \\ conj_tac
    \\ simp [flatten_def,concat_def]
    \\ namedCases_on ‘indent’ ["ind"] \\ gvs [concat_def]
    \\ simp [Once lex_aux_def, EVAL “isSpace #"("”]
    \\ once_rewrite_tac [flatten_acc] \\ fs []
    \\ simp_tac std_ss [APPEND,GSYM APPEND_ASSOC]
    \\ gvs [SF DNF_ss]
    \\ qabbrev_tac ‘new_indent = strlit (STRCAT ind "   ")’
    \\ rpt $ first_x_assum $ qspecl_then [‘")"++s’,
              ‘OPEN::ts’,‘depth + 1’,‘new_indent’] mp_tac
    \\ ‘new_indent ≠ «» ∧ EVERY isSpace (explode new_indent)’ by
      (gvs [Abbr‘new_indent’] \\ EVAL_TAC)
    \\ simp []
    \\ simp_tac std_ss [APPEND,GSYM APPEND_ASSOC]
    \\ rpt strip_tac
    \\ simp [Once lex_aux_def,EVAL “isSpace #")"”]
    \\ simp [to_tokens_def,REVERSE_APPEND]
    \\ simp_tac std_ss [APPEND,GSYM APPEND_ASSOC, SF ETA_ss])
  >- (* [] *) (
    simp [sexp2tree_def]
    \\ simp [v2pretty_def]
    \\ simp [newlines_def,annotate_def,smart_remove_def,
             remove_all_def,flatten_def,concat_def])
  \\ (* x::xs *)
  qx_genl_tac [‘x’, ‘xs’] \\ strip_tac
  \\ Cases_on ‘xs’ \\ fs []
  \\ simp [REVERSE_APPEND,sexp2tree_def]
  \\ once_rewrite_tac [v2pretty_def |> cj 2] \\ simp []
  \\ once_rewrite_tac [v2pretty_def |> cj 2] \\ simp []
  \\ simp [newlines_def]
  \\ simp [annotate_def,remove_all_def,smart_remove_def]
  \\ rpt gen_tac
  \\ strip_tac
  \\ IF_CASES_TAC \\ conj_tac
  \\ simp [Once flatten_def]
  \\ once_rewrite_tac [flatten_acc]
  \\ gvs [concat_def]
  \\ simp_tac std_ss [APPEND,GSYM APPEND_ASSOC]
  \\ gvs [SF DNF_ss]
  \\ simp_tac std_ss [APPEND,GSYM APPEND_ASSOC]
  \\ last_x_assum $ DEP_REWRITE_TAC o single
  \\ last_x_assum $ DEP_REWRITE_TAC o single
  \\ simp []
  \\ Cases_on ‘indent’
  \\ rename [‘EVERY isSpace (explode (strlit t))’]
  \\ (conj_tac >- (gvs [EVAL “isSpace #" "”] \\ Cases_on ‘t’ \\ fs []))
  \\ simp [Once lex_aux_def, EVAL “isSpace #" "”]
  \\ simp_tac std_ss [APPEND,GSYM APPEND_ASSOC]
  \\ gvs [sexp2tree_def,lex_aux_spaces]
  \\ gvs [v2pretty_def |> cj 2 |> Q.SPEC ‘_ :: _’ |> SRULE []]
  \\ simp [REVERSE_APPEND]
QED

Theorem lex_aux_sexp_to_list:
  (∀x s ts depth.
     (s ≠ "" ⇒ isSpace (HD s) ∨ HD s = #")") ∧
     (depth = 0 ⇒ ts = []) ⇒
     lex_aux depth (explode (concat (append (sexp_to_app_list x))) ++ s) ts =
     if depth = 0 then
       INR (REVERSE (to_tokens x) ++ ts, s)
     else
       lex_aux depth s (REVERSE (to_tokens x) ++ ts)) ∧
  (∀xs s ts depth.
     (s ≠ "" ⇒ isSpace (HD s) ∨ HD s = #")") ∧ depth ≠ 0 ⇒
     lex_aux depth (explode (concat (append (sexps_to_app_list xs))) ++ s) ts =
     lex_aux depth s (REVERSE (FLAT (MAP (λx. to_tokens x) xs)) ++ ts))
Proof
  ho_match_mp_tac sexp_to_app_list_ind \\ rpt conj_tac
  >- (* Atom *) (
    qx_gen_tac ‘a’
    \\ fs [to_tokens_def]
    \\ simp [sexp_to_app_list_def,concat_def]
    \\ rpt strip_tac
    \\ drule_all lex_aux_make_str_safe
    \\ disch_then $ qspec_then ‘a’ assume_tac
    \\ simp [])
  >- (* Expr *) (
    qx_gen_tac ‘xs’ \\ strip_tac
    \\ simp [sexp_to_app_list_def,concat_def] \\ fs [concat_def]
    \\ rw [] \\ simp [Once lex_aux_def, EVAL “isSpace #"("”]
    \\ simp_tac std_ss [APPEND,GSYM APPEND_ASSOC]
    \\ last_x_assum $ DEP_REWRITE_TAC o single
    \\ fs [] \\ simp [Once lex_aux_def, EVAL “isSpace #")"”]
    \\ simp [to_tokens_def] \\ fs [REVERSE_APPEND]
    \\ simp_tac std_ss [APPEND,GSYM APPEND_ASSOC])
  >- (* [] *) simp [sexp_to_app_list_def]
  \\ (* x::xs *)
  qx_genl_tac [‘x’, ‘xs’] \\ strip_tac
  \\ simp [sexp_to_app_list_def] \\ rw []
  >- gvs [NULL_EQ]
  \\ fs [concat_def]
  \\ simp_tac std_ss [APPEND,GSYM APPEND_ASSOC]
  \\ last_x_assum $ DEP_REWRITE_TAC o single
  \\ fs [EVAL “isSpace #" "”]
  \\ simp [Once lex_aux_def, EVAL “isSpace #" "”]
  \\ fs [REVERSE_APPEND]
QED

Theorem parse_sexp_to_string:
  ∀s x.
    (s ≠ "" ⇒ isSpace (HD s)) ⇒
    parse (explode (sexp_to_string x) ++ s) = INR (x, s)
Proof
  fs [sexp_to_string_def,parse_def,lex_def]
  \\ rpt strip_tac
  \\ DEP_REWRITE_TAC [cj 1 lex_aux_sexp_to_list] \\ fs []
  \\ simp [parse_aux_to_tokens_thm]
QED

Theorem parse_sexp_to_pretty_string:
  ∀s x.
    parse (explode (sexp_to_pretty_string x) ++ s) = INR (x, "\n" ++ s)
Proof
  fs [sexp_to_pretty_string_def,parse_def,lex_def,str_tree_to_strs_def]
  \\ rpt strip_tac
  \\ once_rewrite_tac [flatten_acc] \\ simp []
  \\ gvs [concat_append]
  \\ simp_tac std_ss [APPEND,GSYM APPEND_ASSOC]
  \\ DEP_REWRITE_TAC [lex_aux_sexp2tree |> cj 1 |> cj 1]
  \\ simp [parse_aux_to_tokens_thm] \\ EVAL_TAC
QED

Theorem fromString_sexp_to_string:
  fromString (sexp_to_string x) = SOME x
Proof
  fs [fromString_def,AllCaseEqs(),PULL_EXISTS]
  \\ qspec_then ‘[]’ mp_tac parse_sexp_to_string \\ fs []
QED

Theorem fromString_sexp_to_pretty_string:
  fromString (sexp_to_pretty_string x) = SOME x
Proof
  fs [fromString_def,AllCaseEqs(),PULL_EXISTS]
  \\ qspec_then ‘[]’ mp_tac parse_sexp_to_pretty_string
  \\ simp [EVAL “isSpace #"\n"”]
QED
