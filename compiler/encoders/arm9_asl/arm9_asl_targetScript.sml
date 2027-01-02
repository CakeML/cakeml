(*
  Define the CakeML ARM target on the Armv9.4-A ASL model.
*)
Theory arm9_asl_target
Ancestors
  arm8_target arm64Asl set_sep bitstring ASCIInumbers finite_map
  armv9_types sail2_values sail2_state_monad

Definition arm9_asl_byte_def:
  arm9_asl_byte asl (address : word64) : word8 =
    v2w (MAP (λb. b = B1) (THE (FLOOKUP asl.memstate (w2n address))))
End

Definition arm9_asl_ok_def:
  arm9_asl_ok asl ⇔
    arm64_asl_full asl ∧
    PC_ref.read_from asl.regstate && 3w = 0w ∧
    LENGTH (Z_ref.read_from asl.regstate) = 32 ∧
    ∃mem. asl.memstate = asl_mem mem
End

Definition arm9_asl_target_def:
  arm9_asl_target =
    <| config := arm8_config
     ; next := (λasl. @asl'. arm64_asl_next asl = {(Value (), asl')})
     ; get_pc := (λasl. PC_ref.read_from asl.regstate)
     ; get_reg := (λasl n. asl.regstate.bitvector_64_reg
                            ("R" ++ num_to_dec_string n))
     ; get_fp_reg := (λasl n. w2w
         (w2w (access_list_dec (Z_ref.read_from asl.regstate) (&n)) : word128))
     ; get_byte := arm9_asl_byte
     ; state_ok := arm9_asl_ok
     ; proj := (λdomain asl.
         (asl.regstate, arm9_asl_ok asl, fun2set (arm9_asl_byte asl, domain)))
     |>
End
