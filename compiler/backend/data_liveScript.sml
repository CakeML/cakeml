(*
  This compiler phase minimises the live-var annotations that are
  attached to MakeSpace, Assign and Call in dataLang programs. This
  phase also locally deletes code that has no observable effect.
*)
Theory data_live
Ancestors
  dataLang
Libs
  preamble

val _ = patternMatchesSyntax.temp_enable_pmatch();

Definition is_pure_def:
  (is_pure (FFI _) = F) /\
  (is_pure (IntOp Add) = F) /\ (* TODO: these would be pure if space usage were not tracked *)
  (is_pure (IntOp Sub) = F) /\ (* which could be a switch in the semantics *)
  (is_pure (IntOp Mult) = F) /\
  (is_pure (IntOp Div) = F) /\
  (is_pure (IntOp Mod) = F) /\
  (is_pure (IntOp Less) = F) /\ (* TODO: are these really impure? *)
  (is_pure (IntOp LessEq) = F) /\
  (is_pure (WordOp (WordOpw W64 _)) = F) /\
  (is_pure (WordOp (WordShift W64 _ _)) = F) /\
  (is_pure (WordOp (WordShiftVar W64 _)) = F) /\
  (is_pure (WordOp WordFromInt) = F) /\
  (is_pure (WordOp WordToInt) = F) /\
  (is_pure (WordOp (WordFromWord b)) = F) /\
  (is_pure (WordOp (FP_uop _)) = F) /\
  (is_pure (WordOp (FP_bop _)) = F) /\
  (is_pure (WordOp (FP_top _)) = F) /\
  (is_pure (BlockOp (Build _)) = F) /\
  (is_pure (BlockOp (Cons _)) = F) /\
  (is_pure (BlockOp (ConsExtend _)) = F) /\
  (is_pure (BlockOp (FromList _)) = F) /\
  (is_pure (BlockOp ListAppend) = F) /\
  (is_pure (BlockOp Equal) = F) /\
  (is_pure (BlockOp PolyCompare) = F) /\
  (is_pure (BlockOp PtrEqual) = F) /\
  (is_pure (GlobOp (SetGlobal _)) = F) /\
  (is_pure (GlobOp SetGlobalsPtr) = F) /\
  (is_pure (MemOp Ref) = F) /\
  (is_pure (MemOp (RefByte _)) = F) /\
  (is_pure (MemOp RefArray) = F) /\
  (is_pure (MemOp Update) = F) /\
  (is_pure (MemOp (MutCons _ _)) = F) /\
  (is_pure (MemOp UpdateCons) = F) /\
  (is_pure (MemOp FinaliseCons) = F) /\
  (is_pure (MemOp UpdateByte) = F) /\
  (is_pure (MemOp UpdateBit) = F) /\
  (is_pure (MemOp FromListByte) = F) /\
  (is_pure (MemOp (CopyWord _)) = F) /\
  (is_pure (MemOp (CopyByte _)) = F) /\
  (is_pure (MemOp XorByte) = F) /\
  (is_pure (MemOp ConfigGC) = F) /\
  (is_pure Install = F) /\
  (is_pure (ThunkOp _) = F) /\
  (is_pure _ = T)
End

Theorem is_pure_pmatch:
  !op.
  is_pure op =
    pmatch op of
    | FFI _ => F
    | GlobOp (SetGlobal _) => F
    | GlobOp SetGlobalsPtr => F
    | WordOp (WordOpw W64 _) => F
    | WordOp (WordShift W64 _ _) => F
    | WordOp (WordShiftVar W64 _) => F
    | WordOp WordFromInt => F
    | WordOp WordToInt => F
    | WordOp (WordFromWord b) => F
    | WordOp (FP_uop _) => F
    | WordOp (FP_bop _) => F
    | WordOp (FP_top _) => F
    | BlockOp (Build _) => F
    | BlockOp (Cons _) => F
    | BlockOp (ConsExtend _) => F
    | BlockOp (FromList _) => F
    | BlockOp ListAppend => F
    | BlockOp Equal => F
    | BlockOp PolyCompare => F
    | BlockOp PtrEqual => F
    | MemOp Ref => F
    | MemOp (RefByte _) => F
    | MemOp RefArray => F
    | MemOp Update => F
    | MemOp (MutCons _ _) => F
    | MemOp UpdateCons => F
    | MemOp FinaliseCons => F
    | MemOp UpdateByte => F
    | MemOp UpdateBit => F
    | MemOp FromListByte => F
    | MemOp (CopyWord _) => F
    | MemOp (CopyByte _) => F
    | MemOp XorByte => F
    | IntOp Add => F
    | IntOp Sub => F
    | IntOp Mult => F
    | IntOp Div => F
    | IntOp Mod => F
    | IntOp Less => F
    | IntOp LessEq => F
    | Install => F
    | MemOp ConfigGC => F
    | ThunkOp _ => F
    | _ => T
Proof
  rpt strip_tac
  >> CONV_TAC(RAND_CONV patternMatchesLib.PMATCH_ELIM_CONV)
  >> every_case_tac >> fs[is_pure_def]
QED

Definition compile_def:
  (compile Skip live = (Skip,live)) /\
  (compile (Return ns) live = (Return ns, fmap_list_insert ns FEMPTY)) /\
  (compile (Raise n) live = (Raise n, FEMPTY |+ (n,()))) /\
  (compile (Move n1 n2) live =
    (Move n1 n2, (live \\ n1) |+ (n2,()))) /\
  (compile (Seq c1 c2) live =
     let (d2,l2) = compile c2 live in
     let (d1,l1) = compile c1 l2 in
       (Seq d1 d2, l1)) /\
  (compile Tick live = (Tick,live)) /\
  (compile (MakeSpace k names) live =
     let l1 = FINTER names live in (MakeSpace k l1,l1)) /\
  (compile (Assign v op vs NONE) live =
     if IS_NONE (FLOOKUP live v) /\ is_pure op then (Skip,live) else
       let l1 = fmap_list_insert vs (live \\ v) in
         (Assign v op vs NONE,l1)) /\
  (compile (Assign v op vs (SOME names)) live =
     let l1 = FINTER names (live \\ v) in
       (Assign v op vs (SOME l1),fmap_list_insert vs l1)) /\
  (compile (If n c2 c3) live =
     let (d3,l3) = compile c3 live in
     let (d2,l2) = compile c2 live in
       (If n d2 d3, FUNION l2 l3 |+ (n,()))) /\
  (compile (Force NONE loc src) live =
     (Force NONE loc src,FEMPTY |+ (src,()))) /\
  (compile (Force (SOME (n,names)) loc src) live =
     let l1 = FINTER names (live \\ n) in
     let l2 = l1 |+ (src,()) in
       (Force (SOME (n,l1)) loc src,l2)) /\
  (compile (Call NONE dest vs handler) live =
     (Call NONE dest vs handler,fmap_list_insert vs FEMPTY)) /\
  (compile (Call (SOME (ns,names)) dest vs NONE) live =
     let l1 = FINTER names (fmap_list_delete ns live) in
     let l2 = fmap_list_insert vs l1 in
       (Call (SOME (ns,l1)) dest vs NONE,l2)) /\
  (compile (Call (SOME (ns,names)) dest vs (SOME (v,c))) live =
     let (d,l3) = compile c live in
     let l0 = FUNION (fmap_list_delete ns live) (l3 \\ v) in
     let l1 = FINTER names l0 in
     let l2 = fmap_list_insert vs l1 in
       (Call (SOME (ns,l1)) dest vs (SOME (v,d)),l2))
End
