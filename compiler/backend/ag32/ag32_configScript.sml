(*
  Define the compiler configuration for ag32
*)
Theory ag32_config
Ancestors
  backend ag32_target
Libs
  preamble ag32_targetLib

Definition ag32_names_def:
  ag32_names = FEMPTY:num |-> num
End

Theorem ag32_names_def[compute,allow_rebind] =
  CONV_RULE (RAND_CONV EVAL) ag32_names_def

val clos_conf = rconc (EVAL ``clos_to_bvl$default_config``)
val bvl_conf = rconc (EVAL``bvl_to_bvi$default_config``)
val word_to_word_conf = ``<| reg_alg:=2; col_oracle := [] |>``
val ag32_data_conf =
  ``<| tag_bits := 0; len_bits := 0; pad_bits := 1; len_size := 20;
       arch_width := Arch32; has_div := F; has_longdiv := F; has_imul := F; has_idiv := F;
       has_fp_ops := F; has_fp_tern := F; be := F; call_empty_ffi := F;
       gc_kind := Simple; malloc_heap := F |>``
val ag32_word_conf = ``<| bitmaps_length := 0; stack_frame_size := FEMPTY |>``
val ag32_stack_conf = ``<|jump:=T;reg_names:=ag32_names;perf_calls:=F|>``
val ag32_lab_conf = ``<|pos:=0;ffi_names:=NONE;labels:=FEMPTY;sec_pos_len:=[];init_clock:=5;hash_size:=104729n;shmem_extra:=[]|>``

Definition ag32_backend_config_def:
  ag32_backend_config =
             <|source_conf:=prim_src_config;
               clos_conf:=^(clos_conf);
               bvl_conf:=^(bvl_conf);
               data_conf:=^(ag32_data_conf);
               word_to_word_conf:=^(word_to_word_conf);
               word_conf:=^(ag32_word_conf);
               stack_conf:=^(ag32_stack_conf);
               lab_conf:=^(ag32_lab_conf);
               symbols:=[];
               tap_conf:=default_tap_config;
               exported:=[]
               |>
End
