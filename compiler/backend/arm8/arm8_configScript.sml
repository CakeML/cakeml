(*
  Define the compiler configuration for ARMv8
*)
Theory arm8_config
Ancestors
  backend arm8_target
Libs
  preamble arm8_targetLib

Definition arm8_names_def:
  arm8_names =
    (* source can use 29 regs (0-28),
       target's r18 should be avoided (platform reserved),
       target's r26 must be avoided (extra encoding register),
       target's r31 must be avoided (stack pointer),
       source 0 must represent r30 (link register),
       source 1-4 must be r0-r3 (1st 4 args),
       top three (26-28) must be callee-saved (in r19-r28) *)
    (insert 0 30 o
     insert 1 0 o
     insert 2 1 o
     insert 3 2 o
     insert 4 3 o
     insert 18 4 o
     insert 25 29 o
     insert 26 25 o
     (* Next ones are for well-formedness only *)
     insert 29 18 o
     insert 30 26) LN:num num_map
End

Theorem arm8_names_def[compute,allow_rebind] =
  CONV_RULE (RAND_CONV EVAL) arm8_names_def

val clos_conf = rconc (EVAL ``clos_to_bvl$default_config``)
val bvl_conf = rconc (EVAL``bvl_to_bvi$default_config``)
val word_to_word_conf = ``<| reg_alg:=2; col_oracle := [] |>``
(* TODO: this config may need to change *)
val arm8_data_conf =
  ``<| tag_bits := 4; len_bits := 4; pad_bits := 2; len_size := 32;
       arch_width := Arch64; has_div := T; has_longdiv := F; has_imul := T; has_idiv := T;
       has_fp_ops := T; has_fp_tern := F; be := F; call_empty_ffi := F;
       gc_kind := Simple; malloc_heap := F |>``
val arm8_word_conf = ``<| bitmaps_length := 0; stack_frame_size := FEMPTY |>``
val arm8_stack_conf = ``<|jump:=F;reg_names:=arm8_names;perf_calls:=F|>``
val arm8_lab_conf = ``<|pos:=0;ffi_names:=NONE;labels:=LN;sec_pos_len:=[];init_clock:=5;hash_size:=104729n;shmem_extra:=[]|>``

Definition arm8_backend_config_def:
  arm8_backend_config =
             <|source_conf:=prim_src_config;
               clos_conf:=^(clos_conf);
               bvl_conf:=^(bvl_conf);
               data_conf:=^(arm8_data_conf);
               word_to_word_conf:=^(word_to_word_conf);
               word_conf:=^(arm8_word_conf);
               stack_conf:=^(arm8_stack_conf);
               lab_conf:=^(arm8_lab_conf);
               symbols:=[];
               tap_conf:=default_tap_config;
               exported:=[]
               |>
End
