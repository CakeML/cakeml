(*
  Definition of CakeML abstract syntax (AST).
*)
Theory ast
Ancestors
  integer[qualified] words[qualified] string[qualified] mlstring[qualified] namespace

(* Literal constants *)
Datatype:
  lit =
    IntLit int
  | Char char
  | StrLit mlstring
  | Word8 word8
  | Word64 word64
  | Float64 word64
End

Datatype:
  shift = Lsl | Lsr | Asr | Ror
End

(* Rounding mode for integer division and modulus: TowardsZero gives
   quot/rem (truncating), RoundDown gives div/mod (flooring) *)
Datatype:
  div_round = TowardsZero | RoundDown
End

Datatype:
  arith = Add | Sub | Mul | Div div_round | Mod div_round | Neg | And | Xor | Or | Not
        | Absolute  (* Abs is reserved for Candle *)
        | Sqrt | FMA | Shift shift
End

(* Module names *)
Type modN = “:mlstring”

(* Variable names *)
Type varN = “:mlstring”

(* Constructor names (from datatype definitions) *)
Type conN = ``: mlstring``

(* Type names *)
Type typeN = ``: mlstring``

(* Type variable names *)
Type tvarN = ``: mlstring``

Datatype:
  word_size = W8 | W64
End

Datatype:
  thunk_mode = Evaluated | NotEvaluated
End

Datatype:
  thunk_op =
    AllocThunk thunk_mode
  | UpdateThunk thunk_mode
  | ForceThunk
End

Datatype:
  opb = Lt | Gt | Leq | Geq
End

Datatype:
  test = Equal | Compare opb | AltCompare opb
End

Datatype:
  prim_type = BoolT
            | IntT
            | CharT
            | StrT
            | WordT word_size
            | Float64T
End

Datatype:
  op =
  (* primitive operations for the primitive types: +, -, and, sqrt, etc. *)
    Arith arith prim_type
  (* Bounded integer operations; the witness is an optional third argument. *)
  | UnsafeIndexArith arith
  | UnsafeIndexTest test
  (* conversions between primitive types: char<->int, word<->double, word<->int *)
  | FromTo prim_type prim_type
  (* Equality and comparisons *)
  | Equality
  | PolyCompare
  (* Pointer equality: true implies structural equality, but may
     spuriously return false for structurally equal values *)
  | PtrEq
  | Test test prim_type
  (* Function application *)
  | Opapp
  (* Reference operations *)
  | Opassign
  | Opref
  | Opderef
  (* Word8Array operations *)
  | Aw8alloc
  | Aw8sub
  | Aw8length
  | Aw8ScanEq
  | Aw8ScanNeq
  | Aw8update
  | Aw8subBit
  | Aw8updateBit
  (* string/bytearray conversions *)
  | CopyStrStr
  | CopyStrAw8
  | CopyAw8Str
  | CopyAw8Aw8
  (* vector/array conversions *)
  | CopyVecVec
  | CopyVecArr
  | CopyArrVec
  | CopyArrArr
  | XorAw8Str_unsafe
  (* String operations *)
  | Implode
  | Explode
  | Strsub
  | Strlen
  | StrScanEq
  | StrScanNeq
  | Strcat
  (* Vector operations *)
  | VfromList
  | Vsub
  | Vlength
  (* Array operations *)
  | Aalloc
  | AallocEmpty
  | AallocFixed
  | Asub
  | Alength
  | Aupdate
  (* Unsafe string/vector/array accesses *)
  | Strsub_unsafe
  | Vsub_unsafe
  | Asub_unsafe
  | Aupdate_unsafe
  | Aw8sub_unsafe
  | Aw8update_unsafe
  | Aw8subBit_unsafe
  | Aw8updateBit_unsafe
  (* thunk operations *)
  | ThunkOp thunk_op
  (* List operations *)
  | ListAppend
  (* Configure the GC *)
  | ConfigGC
  (* Call a given foreign function *)
  | FFI mlstring
  (* Evaluate new code in a given env *)
  | Eval
  (* Get the identifier of an env object *)
  | Env_id
End

(* Types used in type annotations *)
Datatype:
 ast_t =
  (* Type variables that the user writes down ('a, 'b, etc.) *)
    Atvar tvarN
  (* Function type *)
  | Atfun ast_t ast_t
  (* Tuple type *)
  | Attup (ast_t list)
  (* Type constructor applications.
    0-ary type applications represent unparameterised types (e.g., num or string) *)
  | Atapp (ast_t list) ((modN, typeN) id)
End

(* Patterns *)
Datatype:
 pat =
    Pany
  | Pvar varN
  | Plit lit
  (* Constructor applications.
     A Nothing constructor indicates a tuple pattern. *)
  | Pcon (((modN, conN) id) option) (pat list)
  | Pref pat
  (* Pattern alias. *)
  | Pas pat varN
  (* Or pattern: the left pattern is tried first. Both sides must bind the
     same names. *)
  | Por pat pat
  | Ptannot pat ast_t
End

(* Short circuiting logical operations *)
Datatype:
  lop = Andalso | Orelse
End

Datatype:
  locs = NoLocs | Locs (int # int) (int # int)
End

(* Shape assertions: checks on the shape of a value that can only fail with
   a type error. ListA is the only check that walks a recursive structure. *)
Datatype:
  shape_assert =
    AnyA
  | PrimA prim_type
  (* Equivalent to a match against the constructor (applied to as many
     wildcards as its arity) followed by a catch-all wildcard. *)
  | ConsA ((modN, conN) id)
  | TupleA (shape_assert list)
  (* Checks that the value is a list and each element has the given shape. *)
  | ListA shape_assert
End

(* Expressions *)
Datatype:
 exp =
    Raise exp
  (* Each row is a pattern, an optional guard and a body, see Mat. *)
  | Handle exp ((pat # exp option # exp) list)
  | Lit lit
  (* Constructor application.
     A Nothing constructor indicates a tuple pattern. *)
  | Con (((modN, conN)id)option) (exp list)
  | Ident ((modN, varN) id)
  | Fun varN exp
  (* Application a primitive operator to arguments.
     Includes function application. *)
  | App op (exp list)
  (* Logical operations (and, or) *)
  | Log lop exp exp
  | If exp exp exp
  (* Pattern matching. Each row is a pattern, an optional guard and a body.
     A guard is evaluated in the scope of the pattern's bindings, and may have
     side effects. If it returns false, then matching continues with the
     next row. *)
  | Mat exp ((pat # exp option # exp) list)
  (* A let expression
     A Nothing value for the binding indicates that this is a
     sequencing expression, that is: (e1; e2). *)
  | Let (varN option) exp exp
  (* Local definition (potentially) mutually recursive
     functions.
     The first varN is the function's name, and the second varN
     is its parameter. *)
  | Letrec ((varN # varN # exp) list) exp
  | Tannot exp ast_t
  (* Location annotated expressions, not expected in source programs *)
  | Lannot exp locs
  (* Open one non-empty module path for the lexical scope of the body. *)
  | Open (modN list) exp
  (* Evaluates the expression and checks the shape of the resulting value.
     Can only fail with a type error, so compilers can treat it as just exp. *)
  | Assert exp shape_assert
End

Overload Var = “Ident”

Type type_def = ``: ( tvarN list # typeN # (conN # ast_t list) list) list``

(* Declarations *)
Datatype:
 dec =
  (* Top-level bindings
   * The pattern allows several names to be bound at once *)
    Dlet locs pat exp
  (* Mutually recursive function definition *)
  | Dletrec locs ((varN # varN # exp) list)
  (* Type definition
     Defines several data types, each which has several
     named variants, which can in turn have several arguments.
   *)
  | Dtype locs type_def
  (* Type abbreviations *)
  | Dtabbrev locs (tvarN list) typeN ast_t
  (* New exceptions *)
  | Dexn locs conN (ast_t list)
  (* Module *)
  | Dmod modN (dec list)
  (* Local: local part, visible part *)
  | Dlocal (dec list) (dec list)
  (* Store current lexical env in an env value *)
  | Denv tvarN
  (* Expose the contents of a non-empty module path as a declaration delta *)
  | Dopen locs (modN list)
End

(* No declaration opens, including inside structures and local declarations.
   Expression-local Open is deliberately allowed. *)
Definition dopen_free_dec_def:
  (dopen_free_dec (Dlet locs p e) = T) /\
  (dopen_free_dec (Dletrec locs funs) = T) /\
  (dopen_free_dec (Dtype locs tdefs) = T) /\
  (dopen_free_dec (Dtabbrev locs tvs tn t) = T) /\
  (dopen_free_dec (Dexn locs cn ts) = T) /\
  (dopen_free_dec (Denv n) = T) /\
  (dopen_free_dec (Dopen locs path) = F) /\
  (dopen_free_dec (Dmod mn ds) = EVERY dopen_free_dec ds) /\
  (dopen_free_dec (Dlocal lds ds) =
     (EVERY dopen_free_dec lds /\ EVERY dopen_free_dec ds))
End

(* Computes the bindings of a pattern *)
Definition pat_bindings_def:
  pat_bindings Pany = [] ∧
  pat_bindings (Pvar n) = [n] ∧
  pat_bindings (Plit l) = [] ∧
  pat_bindings (Pcon v0 ps) = pats_bindings ps ∧
  pat_bindings (Pref p) = pat_bindings p ∧
  pat_bindings (Pas p i) = pat_bindings p ++ [i] ∧
  pat_bindings (Por p1 p2) = pat_bindings p1 ∧
  pat_bindings (Ptannot p v1) = pat_bindings p ∧
  pats_bindings [] = [] ∧
  pats_bindings (p::ps) = pats_bindings ps ++ pat_bindings p
End

Definition every_exp_def[simp]:
  (every_exp p (Raise e) ⇔
             p (Raise e) ∧ every_exp p e) ∧
  (every_exp p (Handle e pes) ⇔
             p (Handle e pes) ∧ every_exp p e ∧ EVERY (λ(pat,g,e). OPTION_ALL (every_exp p) g ∧ every_exp p e) pes) ∧
  (every_exp p (ast$Lit l) ⇔
             p (ast$Lit l)) ∧
  (every_exp p (Con cn es) ⇔
             p (Con cn es) ∧ EVERY (every_exp p) es) ∧
  (every_exp p (Ident v) ⇔
             p (Ident v)) ∧
  (every_exp p (Fun x e) ⇔
             p (Fun x e) ∧ every_exp p e) ∧
  (every_exp p (App op es) ⇔
             p (App op es) ∧ EVERY (every_exp p) es) ∧
  (every_exp p (Log lop e1 e2) ⇔
             p (Log lop e1 e2) ∧ every_exp p e1 ∧ every_exp p e2) ∧
  (every_exp p (If e1 e2 e3) ⇔
             p (If e1 e2 e3) ∧ every_exp p e1 ∧ every_exp p e2 ∧ every_exp p e3) ∧
  (every_exp p (Mat e pes) ⇔
             p (Mat e pes) ∧ every_exp p e ∧ EVERY (λ(pat,g,e). OPTION_ALL (every_exp p) g ∧ every_exp p e) pes) ∧
  (every_exp p (Let x e1 e2) ⇔
             p (Let x e1 e2) ∧ every_exp p e1 ∧ every_exp p e2) ∧
  (every_exp p (Tannot e a) ⇔
             p (Tannot e a) ∧ every_exp p e) ∧
  (every_exp p (Lannot e a) ⇔
             p (Lannot e a) ∧ every_exp p e) ∧
  (every_exp p (Letrec funs e) ⇔
             p (Letrec funs e) ∧ every_exp p e ∧ EVERY (λ(n,v,e). every_exp p e) funs) ∧
  (every_exp p (Open path e) ⇔
             p (Open path e) ∧ every_exp p e) ∧
  (every_exp p (Assert e sa) ⇔
             p (Assert e sa) ∧ every_exp p e)
End

Definition Seqs_def:
  Seqs [] = Con NONE [] ∧
  Seqs (x::xs) = Let NONE x (Seqs xs)
End

Definition Apps_def:
  Apps f [] = f ∧
  Apps f (x::xs) = Apps (App Opapp [f; x]) xs
End

Definition Funs_def:
  Funs [] e = e ∧
  Funs (x::xs) e = Fun x (Funs xs e)
End
