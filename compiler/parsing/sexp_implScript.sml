(*
  Definition of the compiler's s-expression parser: it walks over an mlstring
  using an index and is proved to compute the same result as mlsexp$parse.
*)
Theory sexp_impl
Ancestors
  mlstring mlsexp lexer_impl
Libs
  preamble

Definition sexp_escape_def:
  sexp_escape e =
    if e = #"\\" then SOME #"\\" else
    if e = #"\"" then SOME #"\"" else
    if e = #"0" then SOME #"\000" else
    if e = #"n" then SOME #"\n" else
    if e = #"r" then SOME #"\r" else
    if e = #"t" then SOME #"\t" else NONE
End

(* the current chunk of the string literal is from index k up to index i *)
Definition sexp_string_impl_def:
  sexp_string_impl s k i acc =
    if strlen s ≤ i then
      INL «read_string_aux: unterminated string literal»
    else
      let c = strsub s i in
        if c = #"\"" then INR (join_chunks s k i acc, i + 1) else
        if c ≠ #"\\" then sexp_string_impl s k (i + 1) acc else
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

Definition not_symbol_end_def:
  not_symbol_end c = ~(c = #")" ∨ isSpace c)
End

Theorem sexp_string_impl_LESS_EQ:
  ∀s k i acc x j. sexp_string_impl s k i acc = INR (x,j) ⇒ i ≤ j
Proof
  ho_match_mp_tac sexp_string_impl_ind >> rpt gen_tac >> strip_tac >>
  simp [Once sexp_string_impl_def] >> rw [] >> gvs [AllCaseEqs()]
QED

(* xs is the content, in reverse order, of the innermost open parenthesis;
   st has the content of the enclosing ones *)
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
                if NULL st then INR e
                else parse_sexp_aux s (i + 1) (e::ys) st
        else if c = #"\"" then
          case sexp_string_impl s (i + 1) (i + 1) [] of
          | INL msg => INL msg
          | INR (a,j) =>
              if NULL st then INR (Atom a)
              else parse_sexp_aux s j (Atom a::xs) st
        else
          let j = scan_while not_symbol_end s (i + 1) in
          let a = Atom (substring s i (j - i)) in
            if NULL st then INR a else parse_sexp_aux s j (a::xs) st
Termination
  WF_REL_TAC ‘measure (λ(s,i,xs,st). strlen s - i)’ >> rw [] >>
  imp_res_tac sexp_string_impl_LESS_EQ >> simp [] >>
  qspecl_then [‘not_symbol_end’,‘s’,‘i+1’] assume_tac scan_while_LESS_EQ >>
  simp []
End

Definition parse_sexp_impl_def:
  parse_sexp_impl s = parse_sexp_aux s 0 [] []
End

(* correctness *)

Theorem read_symbol_scan_while[local]:
  ∀s i acc.
    read_symbol (DROP i (explode s)) acc =
      (implode (REVERSE acc ++
                TAKE (scan_while not_symbol_end s i - i) (DROP i (explode s))),
       DROP (scan_while not_symbol_end s i) (explode s))
Proof
  ‘∀l acc.
     read_symbol l acc = (implode ## I) (read_while not_symbol_end l acc)’ by (
    Induct >>
    rw [read_symbol_def, lexer_funTheory.read_while_def, not_symbol_end_def,
        IMPLODE_EXPLODE_I] >>
    gvs []) >>
  simp [read_while_scan_while]
QED

Theorem sexp_string_impl_thm[local]:
  ∀s k i acc.
    k ≤ i ⇒
    case sexp_string_impl s k i acc of
    | INL msg =>
        ∃rest. read_string_aux (DROP i (explode s))
                 (REVERSE (explode (join_chunks s k i acc))) = INL (msg,rest)
    | INR (x,j) =>
        read_string_aux (DROP i (explode s))
          (REVERSE (explode (join_chunks s k i acc))) =
        INR (x, DROP j (explode s))
Proof
  ho_match_mp_tac sexp_string_impl_ind >> rw [] >>
  once_rewrite_tac [sexp_string_impl_def] >>
  Cases_on ‘strlen s ≤ i’
  >- simp [DROP_explode_NIL, read_string_aux_def] >>
  ‘DROP i (explode s) = strsub s i :: DROP (i + 1) (explode s)’
    by (irule DROP_explode_CONS >> simp []) >>
  gvs [read_string_aux_def] >>
  Cases_on ‘strsub s i = #"\""’ >- simp [] >>
  reverse (Cases_on ‘strsub s i = #"\\"’)
  >- gvs [join_chunks_SNOC, REVERSE_APPEND] >>
  gvs [] >>
  Cases_on ‘strlen s ≤ i + 1’
  >- simp [DROP_explode_NIL, read_string_aux_def] >>
  ‘DROP (i + 1) (explode s) = strsub s (i + 1) :: DROP (i + 2) (explode s)’
    by (qspecl_then [‘s’,‘i+1’] mp_tac DROP_explode_CONS >> simp []) >>
  gvs [join_chunks_new, REVERSE_APPEND] >>
  Cases_on ‘sexp_escape (strsub s (i + 1))’ >>
  gvs [sexp_escape_def, AllCaseEqs()]
QED

(* what parse_aux makes of the tokens that have been read, given the
   content xs and st of the open parentheses *)
Definition unwind_def:
  unwind xs [] ys s = REVERSE xs ++ ys ∧
  unwind xs (f::fs) ys s =
    case s of
    | [] => []
    | z::zs => unwind f fs (Expr (REVERSE xs ++ ys)::z) zs
End

Theorem unwind_CONS[local]:
  unwind (x::xs) st ys s = unwind xs st (x::ys) s
Proof
  Cases_on ‘st’ >> simp [unwind_def] >>
  once_rewrite_tac [GSYM APPEND_ASSOC] >> simp []
QED

Theorem parse_sexp_aux_thm[local]:
  ∀s i xs st toks.
    (∀ys s. LENGTH st ≤ LENGTH s ⇒ parse_aux toks ys s = unwind xs st ys s) ∧
    LAST (xs::st) = [] ⇒
    parse_sexp_aux s i xs st =
      case lex_aux (LENGTH st) (DROP i (explode s)) toks of
      | INL (msg,_) => INL msg
      | INR (toks,_) =>
          case parse_aux toks [] [] of
          | [] => INL «parse: empty input»
          | (v::_) => INR v
Proof
  ho_match_mp_tac parse_sexp_aux_ind >> rw [] >>
  once_rewrite_tac [parse_sexp_aux_def] >>
  Cases_on ‘strlen s ≤ i’
  >- (
    Cases_on ‘st’ >>
    gvs [DROP_explode_NIL, mlsexpTheory.lex_aux_def, unwind_def]) >>
  ‘DROP i (explode s) = strsub s i :: DROP (i + 1) (explode s)’
    by (irule DROP_explode_CONS >> simp []) >>
  gvs [mlsexpTheory.lex_aux_def] >>
  Cases_on ‘isSpace (strsub s i)’
  >- suspend "space" >>
  Cases_on ‘strsub s i = #"("’
  >- suspend "open" >>
  Cases_on ‘strsub s i = #")"’
  >- suspend "close" >>
  Cases_on ‘strsub s i = #"\""’
  >- suspend "string"
  >- suspend "symbol"
QED

Resume parse_sexp_aux_thm[space]:
  gvs []
QED

Resume parse_sexp_aux_thm[open]:
  gvs [ADD1] >>
  first_x_assum irule >> rw [] >>
  rename1 ‘parse_aux _ _ stk’ >> Cases_on ‘stk’ >>
  gvs [parse_aux_def, unwind_def]
QED

Resume parse_sexp_aux_thm[close]:
  namedCases_on ‘st’ ["","ys st'"] >> gvs [] >>
  Cases_on ‘st'’ >- gvs [parse_aux_def, unwind_def] >>
  gvs [parse_aux_def, unwind_def, unwind_CONS]
QED

Resume parse_sexp_aux_thm[string]:
  qspecl_then [‘s’,‘i+1’,‘i+1’,‘[]’] mp_tac sexp_string_impl_thm >>
  simp [join_chunks_nil, mlsexpTheory.read_string_def] >>
  namedCases_on ‘sexp_string_impl s (i + 1) (i + 1) []’ ["msg","res"]
  >- (rw [] >> simp []) >>
  PairCases_on ‘res’ >> simp [] >> strip_tac >>
  Cases_on ‘st’ >- simp [parse_aux_def] >>
  gvs [] >> first_x_assum irule >> rw [] >>
  simp [parse_aux_def, unwind_CONS]
QED

Resume parse_sexp_aux_thm[symbol]:
  gvs [read_symbol_scan_while, explode_substring_scan_while] >>
  Cases_on ‘st’ >- simp [parse_aux_def] >>
  gvs [] >> first_x_assum irule >> rw [] >>
  simp [parse_aux_def, unwind_CONS]
QED

Finalise parse_sexp_aux_thm;

Theorem parse_sexp_impl_thm:
  parse_sexp_impl s =
    case mlsexp$parse (explode s) of
    | INL (msg,_) => INL msg
    | INR (x,_) => INR x
Proof
  simp [parse_sexp_impl_def, mlsexpTheory.parse_def, mlsexpTheory.lex_def] >>
  qspecl_then [‘s’,‘0’,‘[]’,‘[]’,‘[]’] mp_tac parse_sexp_aux_thm >>
  simp [parse_aux_def, unwind_def] >> rw [] >>
  rpt (CASE_TAC >> gvs [])
QED
