(*
  SML version of the definitions in semantics/lexer_funScript.sml.
*)
structure lexer_funML =
struct

open hol_preludeML locationML tokensML ml_doubleML

val isAlpha = Char.isAlpha
val isAlphaNum = Char.isAlphaNum
val isDigit = Char.isDigit
val isHexDigit = Char.isHexDigit
val isSpace = Char.isSpace

(* intermediate symbols *)

datatype symbol = StringS of char list
                | CharS of char
                | NumberS of LargeInt.int
                | DoubleS of Word64.word
                | WordS of LargeInt.int
                | LongS of char list list * char list
                | FFIS of char list
                | OtherS of char list
                | ErrorS of char list (* explains the error *)

(* helper functions *)
fun mkCharS (StringS s) = if length s = 1 then CharS (hd s)
                          else ErrorS (explode "character literal must contain exactly one character")
  | mkCharS (ErrorS s) = ErrorS s
  | mkCharS _ = ErrorS (explode "character literal must contain exactly one character")

fun read_while P [] s = (rev s,[])
  | read_while P (c::cs) s =
      if P c then read_while P cs (c :: s)
             else (rev s,c::cs)

fun is_single_char_symbol c = MEM c (explode "()[]{},;")

fun isSymbol c = MEM c (chr 96 (* backquote *) :: explode "!%&$#+-/:<=>?@\\~^|*")

fun next_loc n (POSN (r,c)) = POSN (r,c+n)
  | next_loc n x = x

fun next_line (POSN (r,c)) = POSN (r+1,0)
  | next_line x = x

fun read_char_as_3digits str =
  if length str < 3 then NONE
  else
    let val ds = List.take (str,3)
        val rest = List.drop (str,3)
    in
      case FOLDL (fn A => fn d => case A of
                                    NONE => NONE
                                  | SOME A0 => if isDigit d then
                                                 SOME (10 * A0 + (ord d - 48))
                                               else NONE)
                 (SOME 0) ds of
        NONE => NONE
      | SOME ci =>
          if ci < 256 then SOME (chr ci, rest)
          else NONE
    end

(* the characters read so far, s, are kept in reverse order here *)
fun read_string str s loc =
  if str = [] then (ErrorS (explode "unterminated string literal"), loc, []) else
  if hd str = #"\"" then (StringS (rev s), loc, tl str) else
  if hd str = #"\n" then (ErrorS (explode "unterminated string literal"), loc, str) else
  if hd str <> #"\\" then
    read_string (tl str) (hd str :: s) (next_loc 1 loc)
  else
    case tl str of
      #"\\"::cs => read_string cs (#"\\" :: s) (next_loc 2 loc)
    | #"\""::cs => read_string cs (#"\"" :: s) (next_loc 2 loc)
    | #"a"::cs => read_string cs (chr 7 :: s) (next_loc 2 loc)
    | #"b"::cs => read_string cs (chr 8 :: s) (next_loc 2 loc)
    | #"t"::cs => read_string cs (chr 9 :: s) (next_loc 2 loc)
    | #"n"::cs => read_string cs (chr 10 :: s) (next_loc 2 loc)
    | #"v"::cs => read_string cs (chr 11 :: s) (next_loc 2 loc)
    | #"f"::cs => read_string cs (chr 12 :: s) (next_loc 2 loc)
    | #"r"::cs => read_string cs (chr 13 :: s) (next_loc 2 loc)
    | c::cs => if isDigit c then
                 case read_char_as_3digits (c::cs) of
                   NONE => (ErrorS (explode "illegal escape sequence in string literal"), loc, c::cs)
                 | SOME (c, cs') => read_string cs' (c :: s)
                                                    (next_loc 4 loc)
               else (ErrorS (explode "illegal escape sequence in string literal"), loc, tl str)
    | _ => (ErrorS (explode "unterminated string literal"), loc, tl str)

fun skip_comment [] d _ = NONE
  | skip_comment [x] d _ = NONE
  | skip_comment (x::y::xs) d loc =
      if x = #"(" andalso y = #"*" then
        skip_comment xs (d+1) (next_loc 2 loc)
      else if x = #"*" andalso y = #")" then
        (if d = 0 then SOME (xs, next_loc 2 loc)
         else skip_comment xs (d-1) (next_loc 2 loc))
      else if ord x = 10 then
        skip_comment (y::xs) d (next_line loc)
      else skip_comment (y::xs) d (next_loc 1 loc)

fun read_FFIcall [] acc loc = (ErrorS (explode "unterminated FFI name"), loc, [])
  | read_FFIcall (c::s0) acc loc =
      if c = #")" then
        (FFIS (rev acc), loc, s0)
      else if c = #"\n" then (ErrorS (explode "unterminated FFI name"), loc, c::s0)
      else if isSpace c then
        read_FFIcall s0 acc (next_loc 1 loc)
      else
        read_FFIcall s0 (c::acc) (next_loc 1 loc)

fun isAlphaNumPrime c = isAlphaNum c orelse c = #"'" orelse c = #"_"

fun read_Ident_ret acc n new_loc rest =
  if null acc then
    (OtherS n, new_loc, rest)
  else
    (LongS (rev acc, n), new_loc, rest)

fun read_Ident [] loc acc = (ErrorS (explode "expected a name after the dot"), loc, [])
  | read_Ident (c::str) loc acc =
      if is_single_char_symbol c then (* single character tokens, i.e. delimiters *)
        if null acc then
          (OtherS [c], loc, str)
        else
          (ErrorS (explode "expected a name after the dot"), loc, str)
      else if isSymbol c then
        let val (n,rest) = read_while isSymbol str [c]
            val new_loc = next_loc (length n - 1) loc in
          read_Ident_ret acc n new_loc rest end
      else if isAlpha c then
        let val (n,rest) = read_while isAlphaNumPrime str [c]
            val new_loc = next_loc (length n - 1) loc in
          case rest of
            [] => read_Ident_ret acc n new_loc rest
          | c1::rest1 =>
              if c1 = #"." then
                read_Ident rest1 (next_loc (length n + 1) loc) (n::acc)
              else read_Ident_ret acc n new_loc rest end
      else (* input not recognised *)
        (ErrorS (explode "illegal character"), loc, str)

(* reads a decimal point and the digits after it, if there are any digits *)
fun read_frac_part str =
  if isPREFIX [#"."] str andalso tl str <> [] andalso isDigit (hd (tl str)) then
    let val (n,rest) = read_while isDigit (tl str) [] in
      SOME (#"."::n, rest) end
  else NONE

(* next_sym reads the next symbol from a string, returning NONE if at eof;
   the locations returned are those of the first and last characters *)
fun next_sym [] _ = NONE
  | next_sym (c::str) loc =
     if c = #"\n" then (* skip new line *)
        next_sym str (next_line loc)
     else if isSpace c then (* skip blank space *)
       next_sym str (next_loc 1 loc)
     else if isDigit c then (* read number *)
       if str <> [] andalso c = #"0" andalso hd str = #"w" then
         if tl str = [] then
           SOME (ErrorS (explode "expected digits after 0w"), Locs (loc, next_loc 1 loc), [])
         else if isDigit (hd (tl str)) then
           let val (n,rest) = read_while isDigit (tl str) [] in
             SOME (WordS (num_from_dec_string n),
                   Locs (loc, next_loc (length n + 1) loc),
                   rest) end
         else if hd (tl str) = #"x" then
           let val (n,rest) = read_while isHexDigit (tl (tl str)) [] in
             SOME (WordS (num_from_hex_string n),
                   Locs (loc, next_loc (length n + 2) loc),
                   rest) end
         else
           SOME (ErrorS (explode "expected digits after 0w"),
                 Locs (loc, next_loc 1 loc), tl str)
       else
         if str <> [] andalso c = #"0" andalso hd str = #"x" then
           let val (n,rest) = read_while isHexDigit (tl str) [] in
             SOME (NumberS (num_from_hex_string n),
                   Locs (loc, next_loc (length n + 1) loc),
                   rest) end
         else
           let val (n,rest) = read_while isDigit str [] in
             case read_frac_part rest of
               NONE => SOME (NumberS (num_from_dec_string (c::n)),
                             Locs (loc, next_loc (length n) loc),
                             rest)
             | SOME (f,rest) =>
                 SOME (DoubleS (string_to_fp64 (implode (c::n @ f))),
                       Locs (loc, next_loc (length n + length f) loc),
                       rest) end
     else if c = #"~" andalso str <> [] andalso isDigit (hd str) then (* read negative number *)
       let val (n,rest) = read_while isDigit str [] in
         case read_frac_part rest of
           NONE => SOME (NumberS (0 - num_from_dec_string n),
                         Locs (loc, next_loc (length n) loc),
                         rest)
         | SOME (f,rest) =>
             SOME (DoubleS (string_to_fp64 (implode (c::n @ f))),
                   Locs (loc, next_loc (length n + length f) loc),
                   rest) end
     else if c = #"'" then (* read type variable *)
       let val (n,rest) = read_while isAlphaNumPrime str [c] in
         SOME (OtherS n, Locs (loc, next_loc (length n - 1) loc),
               rest) end
     else if c = #"\"" then (* read string *)
       let val (t, loc', rest) = read_string str [] (next_loc 1 loc) in
         SOME (t, Locs (loc,loc'), rest) end
     else if isPREFIX (explode "*)") (c::str) then
       SOME (ErrorS (explode "unmatched end of comment"), Locs (loc, next_loc 1 loc), tl str)
     else if isPREFIX (explode "#\"") (c::str) then
       let val (t, loc', rest) = read_string (tl str) [] (next_loc 2 loc) in
         SOME (mkCharS t, Locs (loc,loc'), rest) end
     else if isPREFIX (explode "#(") (c::str) then
       let val (t, loc', rest) = read_FFIcall (tl str) [] (next_loc 2 loc) in
         SOME (t, Locs (loc,loc'), rest) end
     else if isPREFIX (explode "(*") (c::str) then
       case skip_comment (tl str) 0 (next_loc 2 loc) of
         NONE => SOME (ErrorS (explode "unterminated comment"), Locs (loc, next_loc 1 loc), [])
       | SOME (rest, loc') => next_sym rest loc'
     else if c = #"_" then SOME (OtherS [#"_"], Locs (loc,loc), str)
     else
       let val (tok,end_loc,rest) = read_Ident (c::str) loc [] in
         SOME (tok, Locs (loc,end_loc), rest) end

val init_loc = POSN (0,0)

(* next_token reads the next token from a string *)

fun processIdent s =
  case s of
    [] => LexErrorT "empty name"
  | c::s =>
      if isAlpha c then
        AlphaT (implode (c::s))
      else
        SymbolT (implode (c::s))

fun get_token s =
  case implode s of
    "#" => HashT
  | "(" => LparT
  | ")" => RparT
  | "*" => StarT
  | "," => CommaT
  | "->" => ArrowT
  | "..." => DotsT
  | ":" => ColonT
  | ":>" => SealT
  | ";" => SemicolonT
  | "=" => EqualsT
  | "=>" => DarrowT
  | "[" => LbrackT
  | "]" => RbrackT
  | "_" => UnderbarT
  | "{" => LbraceT
  | "}" => RbraceT
  | "|" => BarT
  | "and" => AndT
  | "andalso" => AndalsoT
  | "as" => AsT
  | "case" => CaseT
  | "datatype" => DatatypeT
  | "else" => ElseT
  | "end" => EndT
  | "eqtype" => EqtypeT
  | "exception" => ExceptionT
  | "fn" => FnT
  | "fun" => FunT
  | "handle" => HandleT
  | "if" => IfT
  | "in" => InT
  | "include" => IncludeT
  | "let" => LetT
  | "local" => LocalT
  | "of" => OfT
  | "op" => OpT
  | "open" => OpenT
  | "orelse" => OrelseT
  | "raise" => RaiseT
  | "rec" => RecT
  | "sharing" => SharingT
  | "sig" => SigT
  | "signature" => SignatureT
  | "struct" => StructT
  | "structure" => StructureT
  | "then" => ThenT
  | "type" => TypeT
  | "val" => ValT
  | "where" => WhereT
  | "with" => WithT
  | "withtype" => WithtypeT
  | _ =>
    if s <> [] andalso hd s = #"'" then TyvarT (implode s) else
    processIdent s

fun to_path [] = End
  | to_path (x::xs) = Mod (x, to_path xs)

fun token_of_sym s =
  case s of
    ErrorS s  => LexErrorT (implode s)
  | StringS s => StringT (implode s)
  | CharS c => CharT c
  | NumberS i => IntT i
  | DoubleS w => DoubleT w
  | WordS n => WordT n
  | LongS (xs,s) => LongidT (to_path (map implode xs), implode s)
  | FFIS s => FFIT (implode s)
  | OtherS s  => get_token s

fun next_token input loc =
  case next_sym input loc of
    NONE => NONE
  | SOME (sym, locs, rest_of_input) =>
      SOME (token_of_sym sym, locs, rest_of_input)

(* top-level lexer specification *)

fun lexer_fun_aux input loc =
  case next_token input loc of
    NONE => []
  | SOME (token, Locs (loc',loc''), rest_of_input) =>
      (token, Locs (loc',loc'')) ::
          lexer_fun_aux rest_of_input (next_loc 1 loc'')

fun lexer_fun input = lexer_fun_aux input init_loc

end
