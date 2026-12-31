(*
  SML versions of the general-purpose HOL constants that are used by the
  definitions of the CakeML lexer, parser and parse-tree conversion.
*)
structure hol_preludeML =
struct

(* sum *)

datatype ('a,'b) sum = INL of 'a | INR of 'b

(* combin *)

fun I x = x

(* option: HOL's do x <- e; rest od is written e >>= (fn x => rest), and an
   assertion in a do block is written assert P >>= (fn () => rest) *)

infix 5 >>=
infix 5 ++

fun NONE >>= f = NONE
  | (SOME x) >>= f = f x

fun assert b = if b then SOME () else NONE

fun NONE ++ y = y (* OPTION_CHOICE *)
  | (SOME x) ++ y = SOME x

fun return x = SOME x

val fail = NONE

fun OPTION_MAP f NONE = NONE
  | OPTION_MAP f (SOME x) = SOME (f x)

val lift = OPTION_MAP

fun lift2 f x y = x >>= (fn a => y >>= (fn b => SOME (f a b)))

(* list: HOL strings are represented as values of type char list *)

fun oHD [] = NONE
  | oHD (h::t) = SOME h

fun FOLDL f e [] = e
  | FOLDL f e (x::xs) = FOLDL f (f e x) xs

fun FOLDR f e [] = e
  | FOLDR f e (x::xs) = f x (FOLDR f e xs)

fun MEM x l = List.exists (fn y => x = y) l

fun isPREFIX [] l = true
  | isPREFIX (x::xs) [] = false
  | isPREFIX (x::xs) (y::ys) = x = y andalso isPREFIX xs ys

(* mlstring *)

fun strsub s i = String.sub (s,i)

(* ASCIInumbers *)

fun UNHEX c =
  if Char.isDigit c then ord c - ord #"0"
  else ord (Char.toUpper c) - ord #"A" + 10

fun num_from_string base s =
  FOLDL (fn n => fn c => LargeInt.fromInt base * n +
                         LargeInt.fromInt (UNHEX c)) 0 s

val num_from_dec_string = num_from_string 10
val num_from_hex_string = num_from_string 16

(* words *)

fun n2w n = Word64.fromLargeInt n

end
