(*
  Implement and prove correct monadic version of encoder
*)
Theory monadic_enc32
Ancestors
  state_transformer ml_monadBase asm lab_to_target monadic_enc
Libs
  preamble ml_monadBaseLib

val _ = monadsyntax.temp_add_monadsyntax()
val _ = monadsyntax.temp_disable_monad "state";
val _ = monadsyntax.temp_enable_monad "st_ex";

(* Data type for the exceptions *)
Datatype:
  state_exn_32 = Fail string | Subscript
End

val sub_exn = ``Subscript``;
val update_exn = ``Subscript``;

fun accessor_thm (a,b,c,d,e,f) = LIST_CONJ [b,c,d,e,f]

(* 32 BIT IMPLEMENTATION *)

(* The state is just an array *)
Datatype:
  enc_state_32 = <|
       hash_tab_32 : ((asm # word8 list) list) list
     |>
End

(* Monadic functions to handle the exceptions *)
val exn_functions = define_monad_exception_functions ``:state_exn_32`` ``:enc_state_32``;
Overload failwith[local] = ``raise_Fail``

val accessors = define_monad_access_funs ``:enc_state_32``;

val hash_tab_32_accessors = el 1 accessors;
val (hash_tab_32,get_hash_tab_32_def,set_hash_tab_32_def) = hash_tab_32_accessors;

(* Fixed-size array manipulators *)
val arr_manip = define_MFarray_manip_funs
  [hash_tab_32_accessors] sub_exn update_exn;

val hash_tab_32_manip = el 1 arr_manip;

Theorem hash_tab_32_accessor =
  accessor_thm hash_tab_32_manip

Definition lookup_ins_table_32_def:
  lookup_ins_table_32 enc n a =
  let v = hash_asm n a MOD n in
  do
    ls <- hash_tab_32_sub v;
    case ALOOKUP ls a of
      NONE =>
      do
        encode <- return (enc a);
        update_hash_tab_32 v ((a,encode)::ls);
        return encode
      od
    | SOME res =>
      return res
  od
End

(* The assembler loop of lab_to_target for the target-neutral instance
   (asm_assembler c), with every encoding looked up in the hash table.
   The asm instance has no literals, so no literal positions are
   threaded through. *)

Definition enc_asms_hash_32_def:
  (enc_asms_hash_32 enc n [] = return []) ∧
  (enc_asms_hash_32 enc n (a::as) =
    do
      bs <- lookup_ins_table_32 enc n a;
      rest <- enc_asms_hash_32 enc n as;
      return (bs ++ rest)
    od)
End

Definition enc_code_hash_32_def:
  (enc_code_hash_32 enc n (Asms as) = enc_asms_hash_32 enc n as) ∧
  (enc_code_hash_32 enc n (IEnc i offs) =
    lookup_ins_table_32 enc n (Inst i)) ∧
  (enc_code_hash_32 enc n (CEnc ((cmp,r,ri):asm_cond) off) =
    lookup_ins_table_32 enc n (JumpCmp cmp r ri off))
End

Definition upd_bytes_hash_32_def:
  upd_bytes_hash_32 enc n nop a1 a bs =
    if a1 = a then return bs else
    do
      new <- enc_code_hash_32 enc n a1;
      return (if LENGTH new ≤ LENGTH bs then pad_nops nop (LENGTH bs) new
              else new)
    od
End

Definition upd_instrs_hash_32_def:
  (upd_instrs_hash_32 c n nop ffis labs pos [] = return ([], pos, F)) ∧
  (upd_instrs_hash_32 c n nop ffis labs pos (x::xs) =
    case x of
    | (i,a,bs) =>
      let a1 = instr_code c ffis labs pos (LENGTH bs) [] i in
      do
        bs1 <- upd_bytes_hash_32 c.encode n nop a1 a bs;
        res <- upd_instrs_hash_32 c n nop ffis labs (pos + LENGTH bs1) xs;
        return (case res of
                | (xs1,pos1,ch1) =>
                    ((i,a1,bs1)::xs1, pos1,
                     if LENGTH bs1 = LENGTH bs then ch1 else T))
      od)
End

Definition upd_blocks_hash_32_def:
  (upd_blocks_hash_32 c n nop ffis labs pos [] = return ([], pos, F)) ∧
  (upd_blocks_hash_32 c n nop ffis labs pos (b :: bs) =
    case b of
    | ABlock lo xs tt cs =>
    case tt of
    | (t,ta,tb,pl) =>
    do
      res1 <- upd_instrs_hash_32 c n nop ffis labs pos xs;
      case res1 of
      | (xs1,pos1,ch1) =>
        do
          ta1 <- return (term_code labs pos1 t);
          tb1 <- upd_bytes_hash_32 c.encode n nop ta1 ta tb;
          res2 <- upd_blocks_hash_32 c n nop ffis labs
                    (pos1 + LENGTH tb1 + LENGTH (FLAT pl)) bs;
          return (case res2 of
                  | (bs1,pos2,ch2) =>
                      (ABlock lo xs1 (t,ta1,tb1,pl) cs :: bs1, pos2,
                       if LENGTH tb1 = LENGTH tb then ch1 ∨ ch2 else T))
        od
    od)
End

Definition upd_secs_hash_32_def:
  (upd_secs_hash_32 c n nop ffis labs pos [] = return ([], F)) ∧
  (upd_secs_hash_32 c n nop ffis labs pos (sec :: rest) =
    case sec of
    | ASec k pad bs md =>
    do
      pad1 <- return (sec_pad nop pos);
      res1 <- upd_blocks_hash_32 c n nop ffis labs (pos + LENGTH pad1) bs;
      case res1 of
      | (bs1,pos1,ch1) =>
        do
          res2 <- upd_secs_hash_32 c n nop ffis labs pos1 rest;
          return (case res2 of
                  | (rest1,ch2) =>
                      (ASec k pad1 bs1 md :: rest1,
                       if LENGTH pad1 = LENGTH pad then ch1 ∨ ch2 else T))
        od
    od)
End

Definition remove_labels_loop_hash_32_def:
  remove_labels_loop_hash_32 clock c n nop ffis pos init_labs aprog =
    do
      labs <- return (compute_labels pos aprog init_labs);
      res <- upd_secs_hash_32 c n nop ffis labs pos aprog;
      case res of
      | (aprog1,changed) =>
        if ¬changed then return (SOME (aprog1, labs))
        else if clock = 0:num then return NONE
        else remove_labels_loop_hash_32 (clock - 1) c n nop ffis pos init_labs
               aprog1
    od
End

(* As we are using fixed-size array, we need to define a different record type for the initialization *)
val array_fields_names = ["hash_tab_32"];
val run_ienc_state_32_def = define_run ``:enc_state_32``
                                      array_fields_names
                                      "ienc_state_32";

Definition remove_labels_loop_32_aux_def:
  remove_labels_loop_32_aux clock c n nop ffis pos init_labs aprog =
    run_ienc_state_32
      (remove_labels_loop_hash_32 clock c n nop ffis pos init_labs aprog)
      <| hash_tab_32 := (n, []) |>
End

Definition remove_labels_loop_32_def:
  remove_labels_loop_32 clock c n nop ffis pos init_labs aprog =
    case remove_labels_loop_32_aux clock c (if n = 0 then 1 else n) nop ffis
           pos init_labs aprog of
      M_success r => r
    | M_failure _ => NONE
End

val msimps = [st_ex_bind_def,st_ex_ignore_bind_def,st_ex_return_def];

Theorem Msub_eqn[simp]:
    ∀e n ls v.
  Msub e n ls =
  if n < LENGTH ls then M_success (EL n ls)
                   else M_failure e
Proof
  ho_match_mp_tac Msub_ind>>rw[]>>
  simp[Once Msub_def]>>
  Cases_on`ls`>>fs[]>>
  IF_CASES_TAC>>fs[]>>
  Cases_on`n`>>fs[]
QED

Theorem hash_tab_32_sub_eqn[simp]:
    hash_tab_32_sub n s =
  if n < LENGTH s.hash_tab_32 then
    (M_success (EL n s.hash_tab_32),s)
  else
    (M_failure (Subscript),s)
Proof
  rw[fetch "-" "hash_tab_32_sub_def"]>>
  fs[Marray_sub_def]
QED

Theorem Mupdate_eqn[simp]:
    ∀e x n ls.
  Mupdate e x n ls =
  if n < LENGTH ls then
    M_success (LUPDATE x n ls)
  else
    M_failure e
Proof
  ho_match_mp_tac Mupdate_ind>>rw[]>>
  simp[Once Mupdate_def]>>
  Cases_on`ls`>>fs[]>>
  IF_CASES_TAC>>fs[LUPDATE_def]>>
  Cases_on`n`>>fs[LUPDATE_def]
QED

Theorem update_hash_tab_32_eqn[simp]:
    update_hash_tab_32 n t s =
  if n < LENGTH s.hash_tab_32 then
     (M_success (),s with hash_tab_32 := LUPDATE t n s.hash_tab_32)
  else
     (M_failure (Subscript),s)
Proof
  rw[fetch "-" "update_hash_tab_32_def"]>>
  fs[Marray_update_def]
QED

Definition good_table_32_def:
  good_table_32 enc n s ⇔
  EVERY (λls. EVERY (λ(x,y). enc x = y) ls) s.hash_tab_32 ∧
  LENGTH s.hash_tab_32 = n
End

Theorem lookup_ins_table_32_correct[local]:
  good_table_32 enc n s ∧
  0 < n ⇒
  ∃s'.
  lookup_ins_table_32 enc n aa s = (M_success (enc aa), s') ∧
  good_table_32 enc n s'
Proof
  rw[]>>fs[lookup_ins_table_32_def]>>
  simp msimps>>
  reverse IF_CASES_TAC
  >- (
    fs[good_table_32_def]>>
    rfs[])>>
  simp[]>>
  TOP_CASE_TAC
  >- (
    fs[good_table_32_def]>>
    match_mp_tac IMP_EVERY_LUPDATE>>fs[]>>
    drule EL_MEM>>
    metis_tac[EVERY_MEM])
  >>
  fs[good_table_32_def]>>
  drule EL_MEM>>
  drule ALOOKUP_MEM>>
  fs[EVERY_MEM]>>
  rw[]>> first_x_assum drule>>
  disch_then drule>>
  fs[]
QED

Theorem enc_asms_hash_32_correct[local]:
  ∀as s.
  good_table_32 c.encode n s ∧ 0 < n ⇒
  ∃s'.
  enc_asms_hash_32 c.encode n as s = (M_success (enc_asms c as), s') ∧
  good_table_32 c.encode n s'
Proof
  Induct>>fs[enc_asms_hash_32_def,enc_asms_def]>>
  fs msimps>>
  rw[]>>
  drule_all_then (qspec_then `h` strip_assume_tac) lookup_ins_table_32_correct>>
  simp[]>>
  first_x_assum drule_all>>rw[]>>simp[]>>
  Cases_on`as`>>fs[enc_asms_def]
QED

Theorem enc_code_hash_32_correct[local]:
  good_table_32 c.encode n s ∧ 0 < n ⇒
  ∃s'.
  enc_code_hash_32 c.encode n a s =
    (M_success (enc_code c (asm_assembler c) a), s') ∧
  good_table_32 c.encode n s'
Proof
  Cases_on`a`>>
  fs[enc_code_hash_32_def,enc_code_def,asm_assembler_def]
  >- metis_tac[enc_asms_hash_32_correct]
  >- metis_tac[lookup_ins_table_32_correct]>>
  rename1`CEnc j off`>>PairCases_on`j`>>
  fs[enc_code_hash_32_def,enc_code_def]>>
  metis_tac[lookup_ins_table_32_correct]
QED

Theorem upd_bytes_hash_32_correct[local]:
  good_table_32 c.encode n s ∧ 0 < n ⇒
  ∃s'.
  upd_bytes_hash_32 c.encode n nop a1 a bs s =
    (M_success (upd_bytes c (asm_assembler c) nop a1 a bs), s') ∧
  good_table_32 c.encode n s'
Proof
  rw[upd_bytes_hash_32_def,upd_bytes_def]>>
  fs msimps>>
  drule_all_then (qspec_then `a1` strip_assume_tac) enc_code_hash_32_correct>>
  simp[]
QED

Theorem lit_offsets_asm[local]:
  lit_offsets (asm_assembler c) pos lps i = ([],lps)
Proof
  Cases_on`i`>>simp[lit_offsets_def,asm_assembler_def]
QED

Theorem upd_instrs_hash_32_correct[local]:
  ∀xs pos lps s.
  good_table_32 c.encode n s ∧ 0 < n ⇒
  ∃s'.
  upd_instrs_hash_32 c n nop ffis labs pos xs s =
    (M_success
       (case upd_instrs c (asm_assembler c) nop ffis labs lps pos xs of
        | (xs1,lps1,pos1,ch1) => (xs1,pos1,ch1)), s') ∧
  good_table_32 c.encode n s'
Proof
  Induct>>fs[upd_instrs_hash_32_def,upd_instrs_def]>>
  fs msimps>>
  PairCases>>rw[upd_instrs_hash_32_def,upd_instrs_def,lit_offsets_asm]>>
  qmatch_goalsub_abbrev_tac`upd_bytes_hash_32 _ _ _ a1 h1 h2`>>
  `∃s1. upd_bytes_hash_32 c.encode n nop a1 h1 h2 s =
          (M_success (upd_bytes c (asm_assembler c) nop a1 h1 h2), s1) ∧
        good_table_32 c.encode n s1` by metis_tac[upd_bytes_hash_32_correct]>>
  simp msimps>>
  qmatch_goalsub_abbrev_tac`upd_instrs_hash_32 _ _ _ _ _ p1 xs`>>
  `∃s2. upd_instrs_hash_32 c n nop ffis labs p1 xs s1 =
          (M_success
             (case upd_instrs c (asm_assembler c) nop ffis labs lps p1 xs of
              | (xs1,lps1,pos1,ch1) => (xs1,pos1,ch1)), s2) ∧
        good_table_32 c.encode n s2` by metis_tac[]>>
  `∃r1 r2 r3 r4. upd_instrs c (asm_assembler c) nop ffis labs lps p1 xs =
                 (r1,r2,r3,r4)` by metis_tac[pairTheory.PAIR]>>
  gvs[]
QED

Theorem upd_blocks_hash_32_correct[local]:
  ∀bs pos lps s.
  good_table_32 c.encode n s ∧ 0 < n ⇒
  ∃s'.
  upd_blocks_hash_32 c n nop ffis labs pos bs s =
    (M_success
       (case upd_blocks c (asm_assembler c) nop ffis labs lps pos bs of
        | (bs1,lps1,pos1,ch1) => (bs1,pos1,ch1)), s') ∧
  good_table_32 c.encode n s'
Proof
  Induct>>fs[upd_blocks_hash_32_def,upd_blocks_def]>>
  fs msimps>>
  Cases>>rename1`ABlock lo xs tt cs`>>PairCases_on`tt`>>
  rw[upd_blocks_hash_32_def,upd_blocks_def]>>
  `∃s1. upd_instrs_hash_32 c n nop ffis labs pos xs s =
          (M_success
             (case upd_instrs c (asm_assembler c) nop ffis labs lps pos xs of
              | (xs1,lps1,pos1,ch1) => (xs1,pos1,ch1)), s1) ∧
        good_table_32 c.encode n s1` by metis_tac[upd_instrs_hash_32_correct]>>
  `∃x1 x2 x3 x4. upd_instrs c (asm_assembler c) nop ffis labs lps pos xs =
                 (x1,x2,x3,x4)` by metis_tac[pairTheory.PAIR]>>
  gvs msimps>>
  qmatch_goalsub_abbrev_tac`upd_bytes_hash_32 _ _ _ a1 tt1 tt2`>>
  `∃s2. upd_bytes_hash_32 c.encode n nop a1 tt1 tt2 s1 =
          (M_success (upd_bytes c (asm_assembler c) nop a1 tt1 tt2), s2) ∧
        good_table_32 c.encode n s2` by metis_tac[upd_bytes_hash_32_correct]>>
  simp[]>>
  qmatch_goalsub_abbrev_tac`upd_blocks_hash_32 _ _ _ _ _ p1 bs`>>
  `∃s3. upd_blocks_hash_32 c n nop ffis labs p1 bs s2 =
          (M_success
             (case upd_blocks c (asm_assembler c) nop ffis labs x2 p1 bs of
              | (bs1,lps1,pos1,ch1) => (bs1,pos1,ch1)), s3) ∧
        good_table_32 c.encode n s3` by metis_tac[]>>
  `∃r1 r2 r3 r4. upd_blocks c (asm_assembler c) nop ffis labs x2 p1 bs =
                 (r1,r2,r3,r4)` by metis_tac[pairTheory.PAIR]>>
  gvs[]
QED

Theorem upd_secs_hash_32_correct[local]:
  ∀ss pos lps s.
  good_table_32 c.encode n s ∧ 0 < n ⇒
  ∃s'.
  upd_secs_hash_32 c n nop ffis labs pos ss s =
    (M_success (upd_secs c (asm_assembler c) nop ffis labs lps pos ss), s') ∧
  good_table_32 c.encode n s'
Proof
  Induct>>fs[upd_secs_hash_32_def,upd_secs_def]>>
  fs msimps>>
  Cases>>rename1`ASec k pad l0 md`>>
  rw(upd_secs_hash_32_def::upd_secs_def::msimps)>>
  qmatch_goalsub_abbrev_tac`upd_blocks_hash_32 _ _ _ _ _ p1 l0`>>
  `∃s1. upd_blocks_hash_32 c n nop ffis labs p1 l0 s =
          (M_success
             (case upd_blocks c (asm_assembler c) nop ffis labs lps p1 l0 of
              | (bs1,lps1,pos1,ch1) => (bs1,pos1,ch1)), s1) ∧
        good_table_32 c.encode n s1` by metis_tac[upd_blocks_hash_32_correct]>>
  `∃x1 x2 x3 x4. upd_blocks c (asm_assembler c) nop ffis labs lps p1 l0 =
                 (x1,x2,x3,x4)` by metis_tac[pairTheory.PAIR]>>
  gvs msimps>>
  `∃s2. upd_secs_hash_32 c n nop ffis labs x3 ss s1 =
          (M_success (upd_secs c (asm_assembler c) nop ffis labs x2 x3 ss), s2) ∧
        good_table_32 c.encode n s2` by metis_tac[]>>
  `∃r1 r2. upd_secs c (asm_assembler c) nop ffis labs x2 x3 ss = (r1,r2)`
    by metis_tac[pairTheory.PAIR]>>
  gvs[]
QED

Theorem remove_labels_loop_hash_32_correct[local]:
  ∀clock aprog s.
  good_table_32 c.encode n s ∧ 0 < n ⇒
  ∃s'.
  remove_labels_loop_hash_32 clock c n nop ffis pos init_labs aprog s =
    (M_success (remove_labels_loop clock c (asm_assembler c) nop ffis pos
                  init_labs aprog), s')
Proof
  Induct>>
  ONCE_REWRITE_TAC[remove_labels_loop_hash_32_def,remove_labels_loop_def]>>
  fs msimps>>rw[]>>
  qmatch_goalsub_abbrev_tac`upd_secs_hash_32 _ _ _ _ labs _ aprog`>>
  qmatch_goalsub_abbrev_tac`upd_secs _ _ _ _ labs lps _ aprog`>>
  `∃s1. upd_secs_hash_32 c n nop ffis labs pos aprog s =
          (M_success (upd_secs c (asm_assembler c) nop ffis labs lps pos aprog),
           s1) ∧
        good_table_32 c.encode n s1` by metis_tac[upd_secs_hash_32_correct]>>
  `∃r1 r2. upd_secs c (asm_assembler c) nop ffis labs lps pos aprog = (r1,r2)`
    by metis_tac[pairTheory.PAIR]>>
  gvs[]>>
  rw[]>>metis_tac[]
QED

Theorem remove_labels_loop_32_correct:
  remove_labels_loop_32 clock c n nop ffis pos init_labs aprog =
  remove_labels_loop clock c (asm_assembler c) nop ffis pos init_labs aprog
Proof
  fs[remove_labels_loop_32_def,remove_labels_loop_32_aux_def]>>
  fs[fetch "-" "run_ienc_state_32_def",run_def]>>
  qmatch_goalsub_abbrev_tac `remove_labels_loop_hash_32 _ _ nn _ _ _ _ _ s`>>
  qspecl_then [`clock`,`aprog`,`s`] mp_tac
    (Q.GENL [`c`,`n`,`nop`,`ffis`,`pos`,`init_labs`]
       remove_labels_loop_hash_32_correct
     |> Q.SPECL [`c`,`nn`,`nop`,`ffis`,`pos`,`init_labs`])>>
  impl_tac>-
    (unabbrev_all_tac>>fs[good_table_32_def,EVERY_REPLICATE])>>
  rw[]>>simp[]
QED
