(*
  SML version of the definitions in basis/pure/ml_doubleScript.sml.
*)
structure ml_doubleML =
struct

open hol_preludeML

(* halves q until it fits in 53 bits, doubling d at each step *)
fun find_scale q s d =
  if q < 9007199254740992 (* 2 ** 53 *) then (s,d)
  else find_scale (q div 2) (s + 1) (2 * d)

(* The bits of the non-negative 64-bit float that is nearest to n / d. Here
   n / d is measured in units of 2 ** -1074, the smallest positive float. *)
fun frac_to_bits n d =
  let val n1 = n * IntInf.pow (2, 1074)
      val (s,d1) = find_scale (n1 div d) 0 d
      val q = n1 div d1
      val r = 2 * (n1 mod d1)
      val q1 = if d1 < r orelse r = d1 andalso q mod 2 = 1 then q + 1 else q
      val bits = s * 4503599627370496 (* 2 ** 52 *) + q1
  in if bits < 9218868437227405312 (* infinity *) then bits
     else 9218868437227405312 : LargeInt.int end

(* reads the digits after the decimal point *)
fun read_fraction [] n d = (n,d)
  | read_fraction (c::cs) n d =
      read_fraction cs (10 * n + LargeInt.fromInt (ord c - 48)) (10 * d)

(* reads digits with an optional decimal point as a fraction *)
fun read_decimal [] n = (n,1)
  | read_decimal (c::cs) n =
      if c = #"." then read_fraction cs n 1
      else read_decimal cs (10 * n + LargeInt.fromInt (ord c - 48))

fun string_to_fp64 s =
  case explode s of
    [] => 0w0
  | (c::cs) =>
      if c = #"~" then
        let val (n,d) = read_decimal cs 0 in
          n2w (9223372036854775808 (* sign bit *) + frac_to_bits n d) end
      else
        let val (n,d) = read_decimal (c::cs) 0 in
          n2w (frac_to_bits n d) end

end
