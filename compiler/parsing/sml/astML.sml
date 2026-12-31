(*
  SML version of the datatypes in semantics/astScript.sml. The
  datatypes only have the constructors that can be produced by the parser.
*)
structure astML =
struct

(* Identifiers, from semantics/namespaceScript.sml *)
datatype ('m,'n) id = Short of 'n | Long of 'm * ('m,'n) id

(* Literal constants *)
datatype lit =
    IntLit of LargeInt.int
  | Char of char
  | StrLit of string
  | Word64 of Word64.word
  | Float64 of Word64.word

(* Module names *)
type modN = string

(* Variable names *)
type varN = string

(* Constructor names (from datatype definitions) *)
type conN = string

(* Type names *)
type typeN = string

(* Type variable names *)
type tvarN = string

datatype op_ = (* op is a keyword in SML *)
  (* Function application *)
    Opapp
  (* Reference operations *)
  | Opref
  (* Call a given foreign function *)
  | FFI of string

(* Types used in type annotations *)
datatype ast_t =
  (* Type variables that the user writes down ('a, 'b, etc.) *)
    Atvar of tvarN
  (* Function type *)
  | Atfun of ast_t * ast_t
  (* Tuple type *)
  | Attup of ast_t list
  (* Type constructor applications.
    0-ary type applications represent unparameterised types (e.g., num or string) *)
  | Atapp of ast_t list * (modN, typeN) id

(* Patterns *)
datatype pat =
    Pany
  | Pvar of varN
  | Plit of lit
  (* Constructor applications.
     A Nothing constructor indicates a tuple pattern. *)
  | Pcon of (modN, conN) id option * pat list
  | Pref of pat
  (* Pattern alias. *)
  | Pas of pat * varN
  | Ptannot of pat * ast_t

(* Short circuiting logical operations *)
datatype lop = Andalso | Orelse

datatype locs = NoLocs | Locs of (int * int) * (int * int)

(* Expressions *)
datatype exp =
    Raise of exp
  | Handle of exp * (pat * exp option * exp) list
  | Lit of lit
  (* Constructor application.
     A Nothing constructor indicates a tuple pattern. *)
  | Con of (modN, conN) id option * exp list
  | Ident of (modN, varN) id
  | Fun of varN * exp
  (* Application a primitive operator to arguments.
     Includes function application. *)
  | App of op_ * exp list
  (* Logical operations (and, or) *)
  | Log of lop * exp * exp
  | If of exp * exp * exp
  (* Pattern matching *)
  | Mat of exp * (pat * exp option * exp) list
  (* A let expression
     A Nothing value for the binding indicates that this is a
     sequencing expression, that is: (e1; e2). *)
  | Let of varN option * exp * exp
  (* Local definition (potentially) mutually recursive
     functions.
     The first varN is the function's name, and the second varN
     is its parameter. *)
  | Letrec of (varN * (varN * exp)) list * exp
  | Tannot of exp * ast_t
  (* Location annotated expressions, not expected in source programs *)
  | Lannot of exp * locs
  (* Open one non-empty module path for the lexical scope of the body. *)
  | Open of modN list * exp

type type_def = (tvarN list * typeN * (conN * ast_t list) list) list

(* Declarations *)
datatype dec =
  (* Top-level bindings
   * The pattern allows several names to be bound at once *)
    Dlet of locs * pat * exp
  (* Mutually recursive function definition *)
  | Dletrec of locs * (varN * (varN * exp)) list
  (* Type definition
     Defines several data types, each which has several
     named variants, which can in turn have several arguments.
   *)
  | Dtype of locs * type_def
  (* Type abbreviations *)
  | Dtabbrev of locs * tvarN list * typeN * ast_t
  (* New exceptions *)
  | Dexn of locs * conN * ast_t list
  (* Module *)
  | Dmod of modN * dec list
  (* Local: local part, visible part *)
  | Dlocal of dec list * dec list
  (* Expose the contents of a non-empty module path as a declaration delta *)
  | Dopen of locs * modN list

end
