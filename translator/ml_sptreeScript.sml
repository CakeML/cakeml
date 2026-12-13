(*
  Versions of sptree functions that use small number arithmetic on the keys,
  and proofs that they are equal to the originals. Used by ml_sptreeLib.
*)
Theory ml_sptree
Ancestors
  sptree mlint arithmetic

Definition lookup_smallnum_def:
  lookup_smallnum (k:num) (t:'a spt) =
    if k = 0 then
      case t of
      | LN => NONE
      | LS a => SOME a
      | BN t1 t2 => NONE
      | BS t1 a t2 => SOME a
    else
      case t of
      | LN => NONE
      | LS a => NONE
      | BN t1 t2 =>
          lookup_smallnum (smallnum_div (smallnum_sub k 1) 2)
            (if smallnum_mod k 2 = 0 then t1 else t2)
      | BS t1 a t2 =>
          lookup_smallnum (smallnum_div (smallnum_sub k 1) 2)
            (if smallnum_mod k 2 = 0 then t1 else t2)
Termination
  WF_REL_TAC ‘measure FST’
  \\ fs [smallnum_div_def, smallnum_sub_def, DIV_LT_X]
End

Theorem lookup_smallnum_thm[local]:
  lookup_smallnum = lookup
Proof
  ‘∀k (t:'a spt). lookup_smallnum k t = lookup k t’ suffices_by simp [FUN_EQ_THM]
  \\ ho_match_mp_tac lookup_smallnum_ind
  \\ rpt strip_tac
  \\ simp [Once lookup_smallnum_def]
  \\ Cases_on ‘t’
  \\ gvs [lookup_def, smallnum_div_def, smallnum_sub_def, smallnum_mod_def,
          EVEN_MOD2]
QED

Theorem lookup_eq:
  lookup (k:num) (t:'a spt) =
    if k < 1073741824 then
      lookup_smallnum k t
    else
      case t of
      | LN => NONE
      | LS a => if k = 0 then SOME a else NONE
      | BN t1 t2 =>
          if k = 0 then NONE
          else lookup ((k − 1) DIV 2) (if k MOD 2 = 0 then t1 else t2)
      | BS t1 a t2 =>
          if k = 0 then SOME a
          else lookup ((k − 1) DIV 2) (if k MOD 2 = 0 then t1 else t2)
Proof
  simp [lookup_smallnum_thm]
  \\ Cases_on ‘t’ \\ rw [lookup_def, EVEN_MOD2] \\ fs []
QED

Definition insert_smallnum_def:
  insert_smallnum (k:num) (a:'a) (t:'a spt) =
    case t of
    | LN =>
        if k = 0 then LS a else
        if smallnum_mod k 2 = 0 then
          BN (insert_smallnum (smallnum_div (smallnum_sub k 1) 2) a LN) LN
        else
          BN LN (insert_smallnum (smallnum_div (smallnum_sub k 1) 2) a LN)
    | LS a' =>
        if k = 0 then LS a else
        if smallnum_mod k 2 = 0 then
          BS (insert_smallnum (smallnum_div (smallnum_sub k 1) 2) a LN) a' LN
        else
          BS LN a' (insert_smallnum (smallnum_div (smallnum_sub k 1) 2) a LN)
    | BN t1 t2 =>
        if k = 0 then BS t1 a t2 else
        if smallnum_mod k 2 = 0 then
          BN (insert_smallnum (smallnum_div (smallnum_sub k 1) 2) a t1) t2
        else
          BN t1 (insert_smallnum (smallnum_div (smallnum_sub k 1) 2) a t2)
    | BS t1 a' t2 =>
        if k = 0 then BS t1 a t2 else
        if smallnum_mod k 2 = 0 then
          BS (insert_smallnum (smallnum_div (smallnum_sub k 1) 2) a t1) a' t2
        else
          BS t1 a' (insert_smallnum (smallnum_div (smallnum_sub k 1) 2) a t2)
Termination
  WF_REL_TAC ‘measure FST’
  \\ fs [smallnum_div_def, smallnum_sub_def, DIV_LT_X]
End

Theorem insert_smallnum_thm[local]:
  insert_smallnum = insert
Proof
  ‘∀k a (t:'a spt). insert_smallnum k a t = insert k a t’
    suffices_by simp [FUN_EQ_THM]
  \\ ho_match_mp_tac insert_smallnum_ind
  \\ rpt strip_tac
  \\ simp [Once insert_smallnum_def]
  \\ Cases_on ‘t’
  \\ once_rewrite_tac [insert_def]
  \\ gvs [smallnum_div_def, smallnum_sub_def, smallnum_mod_def, EVEN_MOD2]
QED

Theorem insert_eq:
  insert (k:num) (a:'a) (t:'a spt) =
    if k < 1073741824 then
      insert_smallnum k a t
    else
      case t of
      | LN =>
          if k = 0 then LS a
          else if k MOD 2 = 0 then BN (insert ((k − 1) DIV 2) a LN) LN
          else BN LN (insert ((k − 1) DIV 2) a LN)
      | LS a' =>
          if k = 0 then LS a
          else if k MOD 2 = 0 then BS (insert ((k − 1) DIV 2) a LN) a' LN
          else BS LN a' (insert ((k − 1) DIV 2) a LN)
      | BN t1 t2 =>
          if k = 0 then BS t1 a t2
          else if k MOD 2 = 0 then BN (insert ((k − 1) DIV 2) a t1) t2
          else BN t1 (insert ((k − 1) DIV 2) a t2)
      | BS t1 a' t2 =>
          if k = 0 then BS t1 a t2
          else if k MOD 2 = 0 then BS (insert ((k − 1) DIV 2) a t1) a' t2
          else BS t1 a' (insert ((k − 1) DIV 2) a t2)
Proof
  simp [insert_smallnum_thm]
  \\ IF_CASES_TAC \\ simp []
  \\ Cases_on ‘t’ \\ simp [Once insert_def, EVEN_MOD2]
QED

Definition delete_smallnum_def:
  delete_smallnum (k:num) (t:'a spt) =
    case t of
    | LN => LN
    | LS a => if k = 0 then LN else LS a
    | BN t1 t2 =>
        if k = 0 then BN t1 t2 else
        if smallnum_mod k 2 = 0 then
          mk_BN (delete_smallnum (smallnum_div (smallnum_sub k 1) 2) t1) t2
        else
          mk_BN t1 (delete_smallnum (smallnum_div (smallnum_sub k 1) 2) t2)
    | BS t1 a t2 =>
        if k = 0 then BN t1 t2 else
        if smallnum_mod k 2 = 0 then
          mk_BS (delete_smallnum (smallnum_div (smallnum_sub k 1) 2) t1) a t2
        else
          mk_BS t1 a (delete_smallnum (smallnum_div (smallnum_sub k 1) 2) t2)
Termination
  WF_REL_TAC ‘measure FST’
  \\ fs [smallnum_div_def, smallnum_sub_def, DIV_LT_X]
End

Theorem delete_smallnum_thm[local]:
  delete_smallnum = delete
Proof
  ‘∀k (t:'a spt). delete_smallnum k t = delete k t’ suffices_by simp [FUN_EQ_THM]
  \\ ho_match_mp_tac delete_smallnum_ind
  \\ rpt strip_tac
  \\ simp [Once delete_smallnum_def]
  \\ Cases_on ‘t’
  \\ gvs [delete_def, smallnum_div_def, smallnum_sub_def, smallnum_mod_def,
          EVEN_MOD2]
QED

Theorem delete_eq:
  delete (k:num) (t:'a spt) =
    if k < 1073741824 then
      delete_smallnum k t
    else
      case t of
      | LN => LN
      | LS a => if k = 0 then LN else LS a
      | BN t1 t2 =>
          if k = 0 then BN t1 t2
          else if k MOD 2 = 0 then mk_BN (delete ((k − 1) DIV 2) t1) t2
          else mk_BN t1 (delete ((k − 1) DIV 2) t2)
      | BS t1 a t2 =>
          if k = 0 then BN t1 t2
          else if k MOD 2 = 0 then mk_BS (delete ((k − 1) DIV 2) t1) a t2
          else mk_BS t1 a (delete ((k − 1) DIV 2) t2)
Proof
  simp [delete_smallnum_thm]
  \\ IF_CASES_TAC \\ simp []
  \\ Cases_on ‘t’ \\ simp [delete_def, EVEN_MOD2]
QED

(* foldi_inc passes inc = lrnext i as an argument instead of recomputing
   lrnext at every node; the additions stay below 2**30 when i < 2**28 *)

Definition foldi_inc_def:
  foldi_inc f (i:num) (inc:num) acc (t:'a spt) =
    case t of
    | LN => acc
    | LS a => f i a acc
    | BN t1 t2 =>
        if i < 268435456 then
          let inc2 = smallnum_add inc inc in
            foldi_inc f (smallnum_add i inc) inc2
              (foldi_inc f (smallnum_add i inc2) inc2 acc t1) t2
        else
          let inc2 = inc + inc in
            foldi_inc f (i + inc) inc2 (foldi_inc f (i + inc2) inc2 acc t1) t2
    | BS t1 a t2 =>
        if i < 268435456 then
          let inc2 = smallnum_add inc inc in
            foldi_inc f (smallnum_add i inc) inc2
              (f i a (foldi_inc f (smallnum_add i inc2) inc2 acc t1)) t2
        else
          let inc2 = inc + inc in
            foldi_inc f (i + inc) inc2
              (f i a (foldi_inc f (i + inc2) inc2 acc t1)) t2
Termination
  WF_REL_TAC ‘measure (λ(f,i,inc,acc,t). spt_size (K 0) t)’
End

Theorem lrnext_step[local]:
  i ≠ 0 ⇒ sptree$lrnext (i + 2 * x) = 2 * sptree$lrnext ((i - 1) DIV 2 + x)
Proof
  strip_tac
  \\ ‘(i + 2 * x - 1) DIV 2 = (i - 1) DIV 2 + x’ by intLib.ARITH_TAC
  \\ simp [Once lrnext_def]
QED

Theorem lrnext_add[local]:
  ∀i. sptree$lrnext (i + sptree$lrnext i) = 2 * sptree$lrnext i ∧
      sptree$lrnext (i + 2 * sptree$lrnext i) = 2 * sptree$lrnext i
Proof
  completeInduct_on ‘i’
  \\ Cases_on ‘i = 0’
  >- simp [lrnext_thm]
  \\ first_x_assum (qspec_then ‘(i - 1) DIV 2’ mp_tac)
  \\ impl_tac
  >- simp [DIV_LT_X]
  \\ mp_tac (lrnext_step |> Q.INST [‘x’|->‘0’])
  \\ mp_tac (lrnext_step |> Q.INST [‘x’|->‘sptree$lrnext ((i - 1) DIV 2)’])
  \\ mp_tac (lrnext_step |> Q.INST [‘x’|->‘2 * sptree$lrnext ((i - 1) DIV 2)’])
  \\ simp []
QED

Theorem lrnext_le:
  ∀i. sptree$lrnext i ≤ i + 1
Proof
  completeInduct_on ‘i’
  \\ rw [Once lrnext_def]
  \\ first_x_assum (qspec_then ‘(i - 1) DIV 2’ mp_tac)
  \\ intLib.ARITH_TAC
QED

Theorem foldi_eq:
  foldi f i acc t = foldi_inc f i (sptree$lrnext i) acc t
Proof
  qid_spec_tac ‘acc’ \\ qid_spec_tac ‘i’
  \\ Induct_on ‘t’
  \\ rpt gen_tac
  \\ once_rewrite_tac [foldi_inc_def]
  \\ simp [foldi_def, smallnum_add_def, lrnext_add]
QED
