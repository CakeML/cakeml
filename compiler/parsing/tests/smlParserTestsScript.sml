(*
  Tests that check that the SML version of the parser, in ../sml, agrees with
  the parser that is defined in the logic.
*)
Theory smlParserTests
Ancestors
  cmlPEG gram cmlPtreeConversion grammar lexer_fun lexer_impl cmlParse
Libs
  preamble ASCIInumbersLib[qualified] stringSyntax[qualified]
  cmlParseML[qualified]

(* ----------------------------------------------------------------------
    Running the parser that is defined in the logic
   ---------------------------------------------------------------------- *)

fun hol_parse nt sem s = let
  val s_tm = stringSyntax.fromMLstring s
  val res = “case peg_exec cmlPEG (pnt ^nt) (lexer_fun ^s_tm)
                    [] NONE [] done failed of
             | Result (Success [] [x] _) => ^sem x
             | _ => NONE” |> EVAL |> concl |> rhs
  in if optionSyntax.is_some res then SOME (optionSyntax.dest_some res) else
     if optionSyntax.is_none res then NONE else
       raise Fail ("EVAL got stuck on: " ^ s) end

val hol_exp = hol_parse “nE” “ptree_Expr nE”
val hol_decl = hol_parse “nDecl” “ptree_Decl”
val hol_topdecs = hol_parse “nTopLevelDecs” “ptree_TopLevelDecs”

(* ----------------------------------------------------------------------
    Comparing the parsers
   ---------------------------------------------------------------------- *)

fun check should_parse hol_version sml_version s = let
  val r1 = hol_version s
  val r2 = SOME (sml_version [QUOTE s]) handle HOL_ERR _ => NONE
  val _ = isSome r1 = should_parse orelse
          raise Fail ("Unexpected result from the HOL version on: " ^ s)
  in case (r1,r2) of
       (NONE, NONE) => ()
     | (SOME t1, SOME t2) =>
         if aconv t1 t2 then () else
           raise Fail ("SML version of parser differs from HOL version on: " ^ s ^
                       "\nSML version: " ^ term_to_string t2 ^
                       "\nHOL version: " ^ term_to_string t1)
     | _ => raise Fail ("Only one version of the parser succeeds on: " ^ s)
  end

val exp_ok = app (check true hol_exp cmlParseML.parse_exp)
val exp_fail = app (check false hol_exp cmlParseML.parse_exp)
val decl_ok = app (check true hol_decl cmlParseML.parse_decl)
val topdecs_ok = app (check true hol_topdecs cmlParseML.parse_topdecs)
val topdecs_fail = app (check false hol_topdecs cmlParseML.parse_topdecs)

(* ----------------------------------------------------------------------
    Tests: literals and lexing
   ---------------------------------------------------------------------- *)

val _ = exp_ok [
  "0", "123456789012345678901234567890", "~4", "~0", "0x1fA", "0x",
  "0w10", "0wx1A", "0wx",
  "4.0", "~0.25", "0.1", "~0.1", "3.14159265358979", "0.0", "~0.0",
  "17976931348623157" ^ String.implode (List.tabulate (292, K #"0")) ^ ".0",
  "1" ^ String.implode (List.tabulate (310, K #"0")) ^ ".5",
  "0." ^ String.implode (List.tabulate (323, K #"0")) ^ "49",
  "9007199254740993.0", "9007199254740995.0",
  "\"\"", "\"abc\"", "\"a\\n\\t\\\\\\\"\\a\\b\\v\\f\\r\\065\\255z\"",
  "#\"a\"", "#\"\\n\"", "#\"\\\"\"", "#(foo) x y", "#(f o) x",
  "(* a (* nested *) comment\n *) x", "x (* comment *)",
  "\n\n   f\n  x", "\"\195\169\"", "a'_1"
  ]

(* The SML version reduces word literals modulo 2 ** 64, while EVAL does not:
   the results are equal, but they are not the same term. *)
Theorem large_word_literal[local]:
  ^(valOf (hol_exp "0w18446744073709551617")) =
  ^(cmlParseML.parse_exp [QUOTE "0w18446744073709551617"])
Proof
  EVAL_TAC
QED

val _ = exp_fail [
  "", "0w", "0wq", "1.", "\"abc", "\"a\nb\"", "\"\\q\"", "\"\\999\"",
  "\"\\12\"", "#\"ab\"", "#\"\"", "#(foo", "(* open", "*)", "\195\169",
  "a.", "a.1", "a.(b)", "4.0.1", "x )", "(x", "1 +", "if x then y",
  "fn => x", "case x of", "let val x = 1 in end", "f.g.", "op"
  ]

(* ----------------------------------------------------------------------
    Tests: expressions, patterns and types
   ---------------------------------------------------------------------- *)

val _ = exp_ok [
  "x", "M.x", "M.N.x", "C", "M.C", "f x y", "C x", "C (x,y)", "C x y", "M.C x",
  "Ref x", "Ref", "ref x", "!x", "~x", "()", "(x)", "(x,y,z)", "(x;y;z)",
  "[]", "[1]", "[1,2,3]", "x::y::[]", "xs @ ys", "op +", "op ::", "op *",
  "op =", "op M.+", "op M.C", "op C", "op x", "(op ::) (1,[])",
  "1 + 2 * 3 - 4 div 5 mod 6", "a / b & c", "a ^ b", "a || b",
  "x < y", "x <= y", "x = y", "x <> y", "x >= y andalso y > z orelse w",
  "x ~= y", "r := 1", "f o g o h", "a before b before c", "x : int",
  "(x : 'a list)", "x : ('a,'b) M.t -> int * bool -> (int * int) list",
  "(x : (int))", "raise Fail \"x\"", "raise C handle C => 1",
  "x handle C => 1 | D y => 2 | _ => 3",
  "if a then b else c", "if a then b else if c then d else e",
  "fn x => x", "fn (x,y) => x", "fn _ => fn C => 1", "fn x => fn y => x y",
  "case x of [] => 1 | (y::ys) => 2",
  "case x of C => case y of D => 1 | E => 2",
  "case x of C => raise x | D => fn y => y",
  "case x of C => if a then b else c | D => 1",
  "case x of C => if a then b else raise c | D => 1",
  "case x of C => y handle D => 1 | E => 2",
  "case x of 1 => 1 | ~2 => 2 | \"s\" => 3 | #\"c\" => 4 | () => 5 | _ => 6",
  "case x of (a,b,c) => a | [a,b] => b | [] => c | C a b => 1 | M.C a => 2",
  "case x of Ref y => y | Ref (C z) => z",
  "case x of y as (a::b) => y | (z : int) => z | op + => 1 | (a) => 2",
  "case x of op :: => 1 | op C => 2",
  "let val x = 1 val y = 2 in x + y end", "let in 1 end",
  "let val (x,y) = p; fun f x y = x and g (a,b) c = b in f x; g y end",
  "let val _ = print \"x\" in () end",
  "let fun f x : int = x in f end", "let open M val x = 1 open M.N in x end",
  "(raise x; y)", "f (fn x => x) (if a then b else c)"
  ]

(* ----------------------------------------------------------------------
    Tests: declarations
   ---------------------------------------------------------------------- *)

val _ = decl_ok [
  "val x = 1", "val (x,y) = z", "fun f x = x",
  "fun f x y = g x and g (x,y) = f x y", "fun f (x::xs) [] _ : int = x",
  "datatype t = A | B int (int * bool) t | C (int -> int)",
  "datatype 'a t = A 'a and ('a,'b) u = B ('a t) 'b M.u",
  "type t = int", "type 'a t = 'a list", "type ('a,'b) t = 'a * 'b",
  "exception Foo", "exception Foo int", "open M", "open M.N",
  "local val x = 1 in val y = x end", "local in end",
  "structure M = struct end",
  "structure M = struct val x = 1; fun f x = x structure N = struct end end",
  "structure M :> sig end = struct end",
  "structure M :> sig val x : int; type t type 'a u = 'a t \
  \ exception E int datatype d = D end = struct val x = 1 end"
  ]

val _ = topdecs_ok [
  "", ";", ";;", "val x = 1", "val x = 1;", "val x = 1; val y = 2",
  "val x = 1 val y = 2;", "x;", "f x; val y = 1; g y;",
  "val x = 1; f x;",
  "fun fib n = if n < 2 then n else fib (n-1) + fib (n-2);\n\n\
  \(* a comment *)\nval _ = print (Int.toString (fib 10));\n",
  "structure M = struct\n  val x = 4.0\n  local fun f x = x in fun g y = f y end\nend;\n"
  ]

val _ = topdecs_fail [
  "x", "val x", "val = 1", "fun f = 1", "structure M = struct", "val x = 1 end",
  "open", "open m.val.x", "datatype t =", "exception foo", "val x = 1 )"
  ]
