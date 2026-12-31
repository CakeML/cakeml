(*
  Some tests for the compiler's lexer.
*)
Theory lexerTests
Ancestors
  lexer_fun lexer_impl
Libs
  ASCIInumbersLib intLib preamble

fun run_test test expected =
  let val result = EVAL (Term`MAP FST (lexer_fun ^test)`) |> concl |> rhs;
      val ok = term_eq expected result
  in
    if ok then
      ()
    else
      raise (Fail ("Failed lexer test: " ^ term_to_string test ^ "\n" ^ term_to_string result))
  end


val test1 = run_test ``"a"`` ``[AlphaT «a»]``;

val test2 = run_test ``"+"`` ``[SymbolT «+»]``;

val test3 = run_test ``"a+b"`` ``[AlphaT «a»; SymbolT «+»; AlphaT «b»]``;

val test4 = run_test ``"a_'_3''"`` ``[AlphaT «a_'_3''»]``;

val test5 = run_test ``"a_'_3''||bg+++l"`` ``[AlphaT «a_'_3''»; SymbolT «||»; AlphaT «bg»; SymbolT «+++»; AlphaT «l»]``;

val test6 = run_test ``"a_1'.b_2'"`` ``[LongidT (Mod «a_1'» End) «b_2'»]``;

val test7 = run_test ``"a1_'.++"`` ``[LongidT (Mod «a1_'» End) «++»]``;

val test10 = run_test ``"a.b.c"`` ``[LongidT (Mod «a» (Mod «b» End)) «c»]``

val test11 = run_test ``"a{"`` ``[AlphaT «a»; LbraceT]``

val test12 = run_test ``"1"`` ``[IntT 1]``

val test13 = run_test ``"~1~1a~12"`` ``[IntT ~1; IntT ~1; AlphaT «a»; IntT ~12]``

val test14 = run_test ``"'"`` ``[TyvarT «'»]``;

val test15 = run_test ``"+'4a--"`` ``[SymbolT «+»; TyvarT «'4a»; SymbolT «--»]``;

val test16 = run_test ``"l'4a--"`` ``[AlphaT «l'4a»; SymbolT «--»]``;

val test17 = run_test ``"++a.b%$"`` ``[SymbolT «++»; LongidT (Mod «a» End) «b»; SymbolT «%$»]``;

val test19 = run_test ``"~55+~4"`` ``[IntT ~55; SymbolT «+~»; IntT 4]``;

val test20 = run_test ``"a."`` ``[LexErrorT «expected a name after the dot»]``;

val test21 = run_test “"\"1a\\001\\nb\""” “[StringT «1a\001\nb»]”

val test22 = run_test “"\"\\a\\b\\r\""” “[StringT «\a\b\r»]”

val test23 = run_test “"#\"\\n\""” “[CharT #"\n"]”

val test24 = run_test “"4.0"” “[DoubleT 0x4010000000000000w]”

val test25 = run_test “"~0.250+1.5)"”
  “[DoubleT 0xBFD0000000000000w; SymbolT «+»;
    DoubleT 0x3FF8000000000000w; RparT]”

val test26 = run_test “"4.x"” “[IntT 4; LexErrorT «illegal character»; AlphaT «x»]”

(* Locations: these are the locations of the first and last characters *)

fun run_loc_test test expected =
  let val result = EVAL “MAP SND (lexer_fun ^test)” |> concl |> rhs
      val exp_tm = listSyntax.mk_list
        (map (fn (c1,c2) =>
           “Locs (POSN 0 ^(numSyntax.term_of_int c1))
                 (POSN 0 ^(numSyntax.term_of_int c2))”) expected, “:locs”)
  in
    if aconv exp_tm result then ()
    else raise Fail ("Failed lexer location test: " ^ term_to_string test ^
                     "\n" ^ term_to_string result)
  end

val _ = run_loc_test “"ab c (d,ef)"”
  [(0,1), (3,3), (5,5), (6,6), (7,7), (8,9), (10,10)]

val _ = run_loc_test “"M.xy + N.O.- z"”
  [(0,3), (5,5), (7,11), (13,13)]

val _ = run_loc_test “"12 ~34 0x1F 0w5 0wxAB 1.25 ~1.5 z"”
  [(0,1), (3,5), (7,10), (12,14), (16,20), (22,25), (27,30), (32,32)]

val _ = run_loc_test “"\"a\\n\" #\"b\" #(cd) 'a _ => z"”
  [(0,4), (6,9), (11,15), (17,18), (20,20), (22,23), (25,25)]

val _ = run_loc_test “"(* c *) 0w ( *) z"”
  [(8,9), (11,11), (13,14), (16,16)]
