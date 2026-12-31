(*
  SML version of semantics/tokensScript.sml.
*)
structure tokensML =
struct

datatype path = Mod of string * path | End

datatype token =
    WhitespaceT of int | NewlineT
  | LexErrorT of string (* explains the error *)
  | HashT | LparT | RparT | StarT | CommaT | ArrowT | DotsT | ColonT | SealT
  | SemicolonT | EqualsT | DarrowT | LbrackT | RbrackT | UnderbarT | LbraceT
  | BarT | RbraceT | AndT | AndalsoT | AsT | CaseT | DatatypeT
  | ElseT | EndT | EqtypeT | ExceptionT | FnT | FunT | HandleT | IfT
  | InT | IncludeT | LetT | LocalT | OfT | OpT
  | OpenT | OrelseT | RaiseT | RecT | SharingT | SigT | SignatureT | StructT
  | StructureT | ThenT | TypeT | ValT | WhereT | WhileT | WithT | WithtypeT
  | IntT of LargeInt.int
  | HexintT of string
  | WordT of LargeInt.int
  | DoubleT of Word64.word
  | StringT of string
  | CharT of char
  | TyvarT of string
  | AlphaT of string
  | SymbolT of string
  | LongidT of path * string
  | FFIT of string
  | REPLIDT of string

end
