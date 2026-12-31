(*
  SML version of the definitions in compiler/parsing/cmlPEGErrorScript.sml.
  The function coreloop_step is in pegexecML.sml.
*)
structure cmlPEGErrorML =
struct

open hol_preludeML cmlPEGML tokensML pegML pegexecML
open locationML (* last, so that Locs is the constructor from locationML *)

fun update_furthest s fur =
  case s of
    EV (tok (P,f),i,r,eo,errs,k,fk) =>
      if (case i of [] => false | h::t => P (#1 h)) then fur else
        (case fur of
           NONE => SOME (i,[P])
         | SOME (j,Ps) =>
             if sloc i = sloc j then SOME (j,P::Ps) else
             if locsle (sloc j) (sloc i) then SOME (i,[P]) else fur)
  | _ => fur

fun is_running s =
  case s of
    Result r => false
  | Looped => false
  | _ => true

fun furthest_loop (s,fur) =
  if is_running s then
    furthest_loop (coreloop_step cmlPEG s, update_furthest s fur)
  else fur

fun furthest_failure n toks =
  furthest_loop (EV (pnt n,toks,[],NONE,[],done,failed), NONE)

(* turning a failure into an error message *)

fun path_to_string End = ""
  | path_to_string (Mod (m,p)) = m ^ "." ^ path_to_string p

fun describe_token t =
  case t of
    HashT => "'#'"
  | LparT => "'('"
  | RparT => "')'"
  | StarT => "'*'"
  | CommaT => "','"
  | ArrowT => "'->'"
  | DotsT => "'...'"
  | ColonT => "':'"
  | SealT => "':>'"
  | SemicolonT => "';'"
  | EqualsT => "'='"
  | DarrowT => "'=>'"
  | LbrackT => "'['"
  | RbrackT => "']'"
  | UnderbarT => "'_'"
  | LbraceT => "'{'"
  | BarT => "'|'"
  | RbraceT => "'}'"
  | AndT => "'and'"
  | AndalsoT => "'andalso'"
  | AsT => "'as'"
  | CaseT => "'case'"
  | DatatypeT => "'datatype'"
  | ElseT => "'else'"
  | EndT => "'end'"
  | EqtypeT => "'eqtype'"
  | ExceptionT => "'exception'"
  | FnT => "'fn'"
  | FunT => "'fun'"
  | HandleT => "'handle'"
  | IfT => "'if'"
  | InT => "'in'"
  | IncludeT => "'include'"
  | LetT => "'let'"
  | LocalT => "'local'"
  | OfT => "'of'"
  | OpT => "'op'"
  | OpenT => "'open'"
  | OrelseT => "'orelse'"
  | RaiseT => "'raise'"
  | RecT => "'rec'"
  | SharingT => "'sharing'"
  | SigT => "'sig'"
  | SignatureT => "'signature'"
  | StructT => "'struct'"
  | StructureT => "'structure'"
  | ThenT => "'then'"
  | TypeT => "'type'"
  | ValT => "'val'"
  | WhereT => "'where'"
  | WithT => "'with'"
  | WithtypeT => "'withtype'"
  | IntT _ => "integer literal"
  | WordT _ => "word literal"
  | DoubleT _ => "double literal"
  | StringT _ => "string literal"
  | CharT _ => "character literal"
  | TyvarT s => "type variable " ^ s
  | AlphaT s => "'" ^ s ^ "'"
  | SymbolT s => "'" ^ s ^ "'"
  | LongidT (p,s) => "'" ^ path_to_string p ^ s ^ "'"
  | FFIT _ => "FFI name"
  | _ => "token"

(* Describes what the failed tests Ps would have accepted. A complete
   expression can always be followed by an argument or an infix operator:
   these are not mentioned. *)
fun expected Ps =
  let fun ok t = List.exists (fn P => P t) Ps in
    map describe_token
      (List.filter ok [OfT, ThenT, ElseT, InT, EndT, StructT, SigT, DarrowT,
                       RparT, RbrackT, CommaT, SemicolonT, BarT, AndT]) @
    (if ok AndalsoT then [] (* after a complete expression *) else
     if ok StarT andalso Bool.not (ok ArrowT) then (* after op *)
       ["an identifier", "an operator"]
     else
       map describe_token (List.filter ok [SealT, ColonT, EqualsT]) @
       (if ok UnderbarT then ["a pattern"] else
        if ok (IntT 0) then ["an expression"] else
        if ok (TyvarT "'a") then ["a type"] else
        if ok StarT then [] (* after a complete type *) else
        if ok (AlphaT "x") then ["an identifier"] else
        if ok (AlphaT "X") then ["a constructor name"] else [])) @
    (if ok ValT then ["a declaration"] else [])
  end

fun or_list [] = ""
  | or_list [x] = x
  | or_list [x,y] = x ^ " or " ^ y
  | or_list (x::xs) = x ^ ", " ^ or_list xs

fun error_message i Ps =
  let val exp = expected Ps
      val suffix = if null exp then "" else "; expected " ^ or_list exp in
    case i of
      [] => "unexpected end of input" ^ suffix
    | ((t,l)::_) =>
        case t of
          LexErrorT s => s
        | _ => "unexpected " ^ describe_token t ^ suffix
  end

fun explain_failure n f toks =
  case f toks of
    Success (rest,x,eo) => Success (rest,x,eo)
  | Failure (l,e) =>
      case furthest_failure n toks of
        NONE => Failure (l,e)
      | SOME (i,Ps) => Failure (sloc i, error_message i Ps)

end
