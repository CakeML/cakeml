(*
  Define the compiler configuration for x64
*)
Theory x64_config
Ancestors
  backend x64_target
Libs
  preamble x64_targetLib

Definition x64_names_def:
  x64_names =
    (* 16 regs, must avoid 4 and 5, names:
         r0=rax, r1=rcx, r2=rdx, r3=rbx, r4=rsp, r5=rbp, r6=rsi,
         r7=rdi, r8=r8, r9, r10, r11, r12, r13, r14, r15
       The first six arguments are passed in registers. The first
       argument (1) is passed in rdi(r7), the second(2) in rsi(r6),
       the third(3) in rdx(r3), the fourth(4) in rcx(2), the fifth(5)
       in r8 and the sixth in r9.
       Callee-saved regs: r12-r15, rbx
     *)
    (FEMPTY:num |-> num) |++
    [(1,7);  (* arg 1 *)
     (2,6);  (* arg 2 *)
     (3,2);
     (4,1);
     (5,8);
     (6,9);
     (11,14);
     (12,13);
     (13,12);
     (* the rest just ensures that the mapping is well-formed *)
     (7,3);
     (8,15);
     (9,11);
     (14,4);
     (15,5)]
End

Theorem x64_names_def[compute,allow_rebind] =
  CONV_RULE (RAND_CONV EVAL) x64_names_def

val clos_conf = rconc (EVAL ``clos_to_bvl$default_config``)
val bvl_conf = rconc (EVAL``bvl_to_bvi$default_config``)
val word_to_word_conf = ``<| reg_alg:=2; col_oracle := [] |>``

val x64_data_conf =
  ``<| tag_bits := 4; len_bits := 4; pad_bits := 2; len_size := 32;
       arch_width := Arch64; has_div := F; has_longdiv := T; has_imul := T; has_idiv := T;
       has_fp_ops := T; has_fp_tern := F; be := F; call_empty_ffi := F;
       gc_kind := Simple; malloc_heap := F |>``
val x64_word_conf = ``<| bitmaps_length := 0; stack_frame_size := FEMPTY |>``
(* perf_calls=T yields an unverified binary suitable for
   `perf record --call-graph fp` profiling (x64 only). *)
val x64_stack_conf = ``<|jump:=T;reg_names:=x64_names;perf_calls:=F|>``
val x64_lab_conf = ``<|pos:=0;ffi_names:=NONE;labels:=FEMPTY;sec_pos_len:=[];init_clock:=5;hash_size:=104729n;shmem_extra:=[]|>``

Definition x64_backend_config_def:
  x64_backend_config =
             <|source_conf:=prim_src_config;
               clos_conf:=^(clos_conf);
               bvl_conf:=^(bvl_conf);
               data_conf:=^(x64_data_conf);
               word_to_word_conf:=^(word_to_word_conf);
               word_conf:=^(x64_word_conf);
               stack_conf:=^(x64_stack_conf);
               lab_conf:=^(x64_lab_conf);
               symbols:=[];
               tap_conf:=default_tap_config;
               exported:=[]
               |>
End
