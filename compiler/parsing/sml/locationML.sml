(*
  SML version of definitions from locationTheory, which is in HOL's
  examples/formal-languages/context-free.
*)
structure locationML =
struct

datatype locn = UNKNOWNpt | EOFpt | POSN of int * int

datatype locs = Locs of locn * locn

val unknown_loc = Locs (UNKNOWNpt, UNKNOWNpt)

fun locnle l1 l2 =
  l1 = l2 orelse
  (case (l1,l2) of
     (UNKNOWNpt, _) => true
   | (_, EOFpt) => true
   | (POSN (r1,c1), POSN (r2,c2)) => r1 < r2 orelse r1 = r2 andalso c1 < c2
   | _ => false)

fun locsle (Locs (l1,_)) (Locs (l2,_)) = locnle l1 l2

fun merge_locs (Locs (l1,l2)) (Locs (l3,l4)) = Locs (l1,l4)

fun merge_list_locs [] = unknown_loc
  | merge_list_locs [h] = h
  | merge_list_locs [h1,h2] = merge_locs h1 h2
  | merge_list_locs (h1::h2::t) = merge_list_locs (h1::t)

end
