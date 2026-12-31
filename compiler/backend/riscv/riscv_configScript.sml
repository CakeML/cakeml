(*
  Define the compiler configuration for RISC-V
*)
Theory riscv_config
Ancestors
  backend riscv_target
Libs
  preamble riscv_targetLib

Definition riscv_names_def:
  riscv_names =
  (* arguments: 10-17
       including return values: 10-11
     temporaries: 5-7, 28-31
     return address: 1
     saved regs: 8-9, 18-27
     3 = global pointer, 4 = thread pointer
     0 avoided (hardwired zero)
     2 avoided (stack pointer)
     3 avoided (global pointer)
     4 avoided (thread pointer)
     31 avoided (used by encoder)
     5 avoid regs means 27 regs available for CakeML
     constraints:
       the last 3 of these (24, 25, 26) must be mapped to callee saved regs
       0 must be mapped to link reg (1)
       1-4 must be mapped to 1st-4st args (10-13)
  *)
  (insert 0 1 o
   insert 1 10 o
   insert 2 11 o
   insert 3 12 o
   insert 4 13 o
   (* the rest to make the mapping well-formed *)
   insert 10 27 o
   insert 11 28 o
   insert 12 29 o
   insert 13 30 o
   insert 27 0 o
   insert 28 2 o
   insert 29 3 o
   insert 30 4) LN:num num_map
End

Theorem riscv_names_def[compute,allow_rebind] =
  CONV_RULE (RAND_CONV EVAL) riscv_names_def

val clos_conf = rconc (EVAL ``clos_to_bvl$default_config``)
val bvl_conf = rconc (EVAL``bvl_to_bvi$default_config``)
val word_to_word_conf = ``<| reg_alg:=3; col_oracle := [] |>``
val riscv_data_conf =
  ``<| tag_bits := 4; len_bits := 4; pad_bits := 2; len_size := 32;
       arch_width := Arch64; has_div := T; has_longdiv := F; has_imul := T; has_idiv := T;
       has_fp_ops := F; has_fp_tern := F; be := F; call_empty_ffi := F;
       gc_kind := Simple; malloc_heap := F |>``
val riscv_word_conf = ``<| bitmaps_length := 0; stack_frame_size := FEMPTY |>``
val riscv_stack_conf = ``<|jump:=F;reg_names:=riscv_names;perf_calls:=F|>``
val riscv_lab_conf = ``<|pos:=0;ffi_names:=NONE;labels:=LN;sec_pos_len:=[];init_clock:=5;hash_size:=104729n;shmem_extra:=[]|>``

Definition riscv_backend_config_def:
  riscv_backend_config =
             <|source_conf:=prim_src_config;
               clos_conf:=^(clos_conf);
               bvl_conf:=^(bvl_conf);
               data_conf:=^(riscv_data_conf);
               word_to_word_conf:=^(word_to_word_conf);
               word_conf:=^(riscv_word_conf);
               stack_conf:=^(riscv_stack_conf);
               lab_conf:=^(riscv_lab_conf);
               symbols:=[];
               tap_conf:=default_tap_config;
               exported:=[]
               |>
End
