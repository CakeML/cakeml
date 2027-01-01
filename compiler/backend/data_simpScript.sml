(*
  This simple compiler phase cleans up dataLang programs.  The simp
  optimisation removes Skips and deletes some dead code created by
  Raise and Return.

  Example:

    Seq (Seq Skip (Raise n)) anything_here

  translates into

    Raise n

  It also right-associates Seq, e.g.

    Seq (Seq x1 x2) x3 --> Seq x1 (Seq x2 x3)
*)
Theory data_simp
Ancestors
  dataLang
Libs
  preamble

Definition pSeq_def:
  pSeq c1 c2 =
    if c2 = Skip then c1 else Seq c1 c2
End

Definition simp_def:
  (simp Skip c = c) /\
  (simp (Return n) c = Return n) /\
  (simp (Raise n) c = Raise n) /\
  (simp (Seq c1 c2) c = simp c1 (simp c2 c)) /\
  (simp (If n c2 c3) c =
     pSeq (If n (simp c2 Skip) (simp c3 Skip)) c) /\
  (simp (Call ret dest args (SOME (v,handler))) c =
     pSeq (Call ret dest args (SOME (v,simp handler Skip))) c) /\
  (simp (Join l0 c1 l1 c2 l2) c =
     pSeq (Join l0 (simp c1 Skip) l1 (simp c2 Skip) l2) c) /\
  (simp (Exit k) c = Exit k) /\
  (simp c1 c2 = pSeq c1 c2)
End

