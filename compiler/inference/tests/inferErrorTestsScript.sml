(*
  Tests of the error messages of the type inferencer: each ill-typed program
  must give exactly the expected location and message.
*)
Theory inferErrorTests[no_sig_docs]
Ancestors
  infer_cv
Libs
  preamble cv_transLib cmlParseML

val _ = cv_auto_trans inferTheory.init_config_def;

(* A few operators from the basis, with the right types. *)
Definition prelude_def:
  prelude =
    let int = Atapp [] (Short «int») in
    let bool = Atapp [] (Short «bool») in
    let string = Atapp [] (Short «string») in
    let op = (λn t1 t2 t. Dlet NoLocs (Pvar n)
               (Tannot (Fun «x» (Raise (Con (SOME (Short «Bind»)) [])))
                       (Atfun t1 (Atfun t2 t)))) in
      [op «+» int int int; op «-» int int int; op «*» int int int;
       op «<» int int bool; op «^» string string string]
End

val prelude = EVAL “prelude” |> concl |> rhs;

fun infer_error s = let
  val decs = cmlParseML.parse_topdecs [QUOTE s]
  val res = cv_eval “infertype_prog init_config (APPEND ^prelude ^decs)”
              |> concl |> rhs
  in case strip_comb res of
       (c,[x]) =>
         if same_const c “M_success” then "no error" else
         if same_const c “M_failure” then let
           val (l,m) = pairSyntax.dest_pair x
           val num = Arbint.toInt o intSyntax.int_of_term
           fun pos t = let val (r,c) = pairSyntax.dest_pair t in
             Int.toString (num r + 1) ^ ":" ^ Int.toString (num c + 1) end
           val loc = if optionSyntax.is_none l then "no location" else
             case strip_comb (optionSyntax.dest_some l) of
               (_,[x,y]) => pos x ^ "-" ^ pos y
             | _ => "no location"
           in loc ^ ": " ^ stringSyntax.fromHOLstring (rand m) end
         else raise Fail ("Not fully evaluated: " ^ term_to_string res)
     | _ => raise Fail ("Not fully evaluated: " ^ term_to_string res)
  end;

fun check_error (s,expected) = let
  val actual = infer_error s
  in if actual = expected then () else
       raise Fail ("Type inference of:\n" ^ s ^ "\nexpected: " ^ expected ^
                   "\nactual:   " ^ actual)
  end;

(* function applications *)

val _ = List.app check_error
  [("val x = 1 + \"a\";",
    "1:13-1:15: Type mismatch: the argument has type string, \
    \but the function expects int"),
   ("fun f x = x + 1;\nval y = f 1 2;",
    "2:9-2:11: Type mismatch: this is not a function, it has type int, \
    \but is applied to an argument of type int"),
   ("fun fst (x,y) = x;\nval z = fst 1;",
    "2:13-2:13: Type mismatch: the argument has type int, \
    \but the function expects _0 * _1"),
   ("fun f x = x x;",
    "1:11-1:11: Type mismatch: this has type _0, but is applied to an \
    \argument of type _0; this would require an infinite type"),
   (* the location of an expression at the start of a program *)
   ("1 + \"a\";\nval x = 5;",
    "1:5-1:7: Type mismatch: the argument has type string, \
    \but the function expects int")];

(* other expressions *)

val _ = List.app check_error
  [("val x = if 1 then 2 else 3;",
    "1:12-1:12: Type mismatch: the condition has type int, \
    \but the expected type is bool"),
   ("val x = if True then 1 else \"b\";",
    "1:29-1:31: Type mismatch: the then-branch has type int, \
    \but the else-branch has type string"),
   ("val x = True orelse 2;",
    "1:21-1:21: Type mismatch: this operand has type int, \
    \but the expected type is bool"),
   ("val x = raise 3;",
    "1:15-1:15: Type mismatch: the raised value has type int, \
    \but the expected type is exn"),
   ("val x = (1 : string);",
    "1:10-1:10: Type mismatch: this has type int, \
    \but its annotation is string"),
   ("val x = [1, \"a\", 3];",
    "1:9-1:19: Type mismatch: the rest of the list has type int list, \
    \but its first element requires string list"),
   ("datatype t = A int | B;\nval y = A \"s\";",
    "2:9-2:13: Type mismatch: an argument of A has type string, \
    \but the expected type is int"),
   ("datatype t = A int | B;\nval x = A;",
    "2:9-2:9: Constructor A given 0 arguments, but expected 1"),
   ("val x = foo;",
    "1:9-1:11: Undefined variable: foo")];

(* patterns; case and handle expressions must have locations *)

val _ = List.app check_error
  [("fun f x = case x of [] => 0 | (y::ys) => \"a\";",
    "1:42-1:44: Type mismatch: the previous results have type int, \
    \but this one has type string"),
   ("fun f x = case x of 0 => 1 | \"a\" => 2;",
    "1:37-1:37: Type mismatch: the value being matched has type int, \
    \but the pattern before this expression has type string"),
   ("val x = 1 handle Bind => \"a\";",
    "1:26-1:28: Type mismatch: the previous results have type int, \
    \but this one has type string"),
   ("val x = let val (a,b) = (1,2,3) in a end;",
    "1:25-1:31: Type mismatch: the value being matched has type \
    \int * int * int, but the pattern has type _0 * _1"),
   ("val (a,b) = 5;",
    "1:13-1:13: Type mismatch: the right-hand side has type int, \
    \but the pattern has type _0 * _1"),
   ("fun f x = case x of Foo y => y;",
    "1:16-1:16: Undefined constructor: Foo"),
   ("fun f x = case x of (a,a) => a;",
    "1:16-1:16: Duplicate variable a in pattern")];

(* declarations *)

val _ = List.app check_error
  [("fun f x = f;",
    "1:1-1:11: Type mismatch: a use of a recursive function requires type \
    \_0, but its definition has type _1 -> _0; \
    \this would require an infinite type"),
   ("fun f x = 1 and g y = f y ^ \"a\";",
    "1:1-1:31: Type mismatch: a use of a recursive function requires type \
    \_0 -> string, but its definition has type _1 -> int"),
   ("fun f x = 1 and f y = 2;",
    "1:1-1:23: Duplicate function name f in a mutually recursive function \
    \definition"),
   ("fun f x = x;\nval g = f f;",
    "2:1-2:11: Value restriction violated: this definition would have a \
    \polymorphic type, but its right-hand side is not a function or another \
    \value"),
   ("datatype t = A 'b;",
    "1:1-1:17: Unbound type variable 'b in type definition with \
    \constructor A")];

(* type names *)

val _ = List.app check_error
  [(* an abbreviation for int t is not used as the name of t *)
   ("datatype 'a t = A 'a;\ntype u = int t;\nval y = A True + 1;",
    "3:9-3:14: Type mismatch: the argument has type bool t, \
    \but the function expects int"),
   ("datatype t = A;\nval x = A;\ndatatype t = B;\nval y = [x, B];",
    "4:9-4:14: Type mismatch: the rest of the list has type t list, but its \
    \first element requires t list; these are different types with the same \
    \name")];

(* a well-typed program *)

val _ = check_error ("fun f x = case x of [] => 0 | (y::ys) => y + f ys;",
                     "no error");
