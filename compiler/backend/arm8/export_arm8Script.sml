(*
  Define the format of the compiler-generated .S file for ARMv8
*)
Theory export_arm8
Ancestors
  export
Libs
  preamble

(*
CakeML expects 4 arguments in order:

x0 - entry address i.e., the address of cake_main
x1 - first address of heap
x2 - first address of stack
x3 - first address past the stack

In addition, the first address on the heap should store the bitmap pointer read from cml_bitmaps

Note: this set up does NOT account for restoring clobbered registers
*)
Definition startup_def:
  startup ret pk =
    SmartAppend (List
      [«\n»;
       «/* Start up code */\n»;
       «\n»;
       «     .text\n»;
       «     .p2align 16\n»;
       «     .globl  cdecl(cake_text_begin)\n»;
       «cdecl(cake_text_begin):\n»;
       «     .globl  cdecl(cml_main)\n»;
       «     .globl  cdecl(cml_heap)\n»;
       «     .globl  cdecl(cml_stack)\n»;
       «     .globl  cdecl(cml_stackend)\n»;
       «#ifndef __APPLE__\n»;
       «     .type   cml_main, function\n»;
       «#endif\n»;
       «\n»;
       «.macro _ldrel reg sym\n»;
       «#ifdef __APPLE__\n»;
       «adrp \\reg, \\sym@PAGE\n»;
       «add  \\reg, \\reg, \\sym@PAGEOFF\n»;
       «#else\n»;
       «adrp \\reg, \\sym\n»;
       «add  \\reg, \\reg, :lo12:\\sym\n»;
       «#endif\n»;
       «.endm\n»;
       «\n»;
       «cdecl(cml_main):\n»;
       «     _ldrel x0, cake_main            /* arg1: entry address */\n»;
       «     _ldrel x1, cdecl(cml_heap)      /* arg2: first address of heap */\n»;
       «     ldr    x1,[x1]\n»])
    (SmartAppend (List
      (if ~pk then
        [«     _ldrel x2, cdecl(cml_bitmaps)\n»;
         «     ldr    x2,[x2]\n»;
         «     str    x2,[x1]                  /* store bitmap pointer */\n»;
         «     _ldrel x2, cdecl(cml_bitmaps_buffer_begin)\n»;
         «     ldr    x2,[x2]\n»;
         «     str    x2,[x1,#8]               /* bitmap buffer start */\n»;
         «     _ldrel x2, cdecl(cml_bitmaps_buffer_end)\n»;
         «     ldr    x2,[x2]\n»;
         «     str    x2,[x1,#16]              /* bitmap buffer end */\n»;
         «     _ldrel x2, cdecl(cake_codebuffer_begin)\n»;
         «     str    x2,[x1,#24]              /* code buffer start */\n»;
         «     _ldrel x2, cdecl(cake_codebuffer_end)\n»;
         «     str    x2,[x1,#32]              /* code buffer end */\n»]
      else []))
    (SmartAppend (List
      [«     _ldrel x2, cdecl(cml_stack)     /* arg3: first address of stack */\n»;
       «     ldr    x2,[x2]\n»;
       «     _ldrel x3, cdecl(cml_stackend)  /* arg4: first address past the stack */\n»;
       «     ldr    x3,[x3]\n»])
    (SmartAppend (List
      (if ret then
        [«     b      cml_enter\n»]
      else
        [«     b      cake_main\n»]))
    (List
      [«     .ltorg\n»;
       «\n»]))))
End

Definition ffi_asm_def:
  (ffi_asm [] = Nil) /\
  (ffi_asm (ffi::ffis) =
      SmartAppend (List [
       «cake_ffi»; ffi; «:\n»;
       «     b     cdecl(ffi»; ffi; «)\n»;
       «     .p2align 4\n»;
       «\n»]) (ffi_asm ffis))
End

val ffi_code' =
  ``λret. SmartAppend
    (List (MAP (\n. strlit(n ++ "\n"))
     ["/* CakeML FFI interface (each block is 16 bytes long) */";
       "";
       "     .p2align 4";
       ""]))(
    SmartAppend
     (ffi_asm (REVERSE ffi_names))
     (List (MAP (\n. strlit(n ++ "\n"))
      (["cake_free:";
       "     b   cdecl(cml_free)";
       "     .p2align 4";
       "";
       "cake_malloc:";
       "     b   cdecl(cml_malloc)";
       "     .p2align 4";
       "";
       "cake_install:";
       "     b   cdecl(cml_install)";
       "     .p2align 4";
       "";
       "cake_exit:"] ++
       (if ret then
         ["     b   cml_return"]
       else
         ["     b   cdecl(cml_exit)"]) ++
       ["     .p2align 4";
       "";
       "cake_main:";
       "";
       "/* Generated machine code follows */";
       ""]))))``

val (ffi_code_true,ffi_code_false) =
    (``^ffi_code' T`` |> EVAL |> concl |> rand,
     ``^ffi_code' F`` |> EVAL |> concl |> rand);

val ffi_code =
  ``λret. if ret then ^ffi_code_true else ^ffi_code_false``;

val entry_point_code =
  ``(List (MAP (\n. strlit(n ++ "\n"))
    [""; "";
     "cml_enter:";
     "     str    x30, [sp, #-32]!";
     "     str    x29, [sp, #-32]!";
     "     str    x28, [sp, #-32]!";
     "     str    x27, [sp, #-32]!";
     "     str    x26, [sp, #-32]!";
     "     str    x25, [sp, #-32]!";
     "     str    x24, [sp, #-32]!";
     "     str    x23, [sp, #-32]!";
     "     str    x22, [sp, #-32]!";
     "     str    x21, [sp, #-32]!";
     "     str    x20, [sp, #-32]!";
     "     str    x19, [sp, #-32]!";
     "     b      cake_main";
     "     .p2align 4";
     ""; "";
     "cake_enter:";
     "     str    x30, [sp, #-32]!";
     "     str    x29, [sp, #-32]!";
     "     str    x28, [sp, #-32]!";
     "     str    x27, [sp, #-32]!";
     "     str    x26, [sp, #-32]!";
     "     str    x25, [sp, #-32]!";
     "     str    x24, [sp, #-32]!";
     "     str    x23, [sp, #-32]!";
     "     str    x22, [sp, #-32]!";
     "     str    x21, [sp, #-32]!";
     "     str    x20, [sp, #-32]!";
     "     str    x19, [sp, #-32]!";
     "     _ldrel x9, can_enter";
     "     ldr    x11, [x9]";
     "     cbz    x11, cake_err3";
     "     str    xzr, [x9]";
     "     _ldrel x9, ret_base";
     "     ldr    x28, [x9]";
     "     _ldrel x9, ret_stack";
     "     ldr    x25, [x9]";
     "     _ldrel x9, ret_stackend";
     "     ldr    x27, [x9]";
     "     _ldrel x30, cake_return";
     "     br     x10";
     "     .p2align 4";
     ""; "";
     "cml_return:";
     "     _ldrel x9, ret_base";
     "     str    x28, [x9]";
     "     _ldrel x9, ret_stack";
     "     str    x25, [x9]";
     "     _ldrel x9, ret_stackend";
     "     str    x27, [x9]";
     "";
     "cake_return:";
     "     _ldrel x9, can_enter";
     "     mov    x11, #1";
     "     str    x11, [x9]";
     "     mov    x8, x0";
     "     ldr    x19, [sp], #32";
     "     ldr    x20, [sp], #32";
     "     ldr    x21, [sp], #32";
     "     ldr    x22, [sp], #32";
     "     ldr    x23, [sp], #32";
     "     ldr    x24, [sp], #32";
     "     ldr    x25, [sp], #32";
     "     ldr    x26, [sp], #32";
     "     ldr    x27, [sp], #32";
     "     ldr    x28, [sp], #32";
     "     ldr    x29, [sp], #32";
     "     ldr    x30, [sp], #32";
     "     ret";
     "     .p2align 4";
     ""; "";
     "cake_err3:";
     "     mov    x0, #3";
     "     b      cdecl(cml_err)";
     "     .p2align 4";
     ""]))`` |> EVAL |> concl |> rand;

Definition export_func_def:
  export_func appl (name,label,start,len) =
    SmartAppend appl (List
    [«\n    .globl cdecl(»; name; «)\n»;
     «#ifndef __APPLE__\n»;
     «     .type   »; name; «, function\n»;
     «#endif\n»;
     «cdecl(»; name; «):\n»;
     «     _ldrel x10, »; name; «_jmp\n»;
     «     b      cake_enter\n»;
            name; «_jmp:\n»;
     «     b      »; label; «\n»
    ])
End

Definition export_funcs_def:
  export_funcs lsyms exp =
    FOLDL export_func misc$Nil (FILTER ((flip MEM exp) o FST) lsyms)
End

(* ARMv8 supports 4, 16 and 64 KiB pages. Keep the buffer immediately after
   the generated code, with its end on a boundary for all three page sizes. *)
Definition arm8_code_buffer_def:
  arm8_code_buffer =
     MAP (\n. strlit (n ++ "\n"))
       ["     .globl cdecl(cake_codebuffer_begin)";
        "cdecl(cake_codebuffer_begin):";
        "#if defined(EVAL)";
        "     .space CODE_BUFFER_SIZE";
        "#endif";
        "     .p2align 16";
        "     .globl cdecl(cake_codebuffer_end)";
        "cdecl(cake_codebuffer_end):";
        "     .space 4096"]
End

Definition arm8_export_def:
  arm8_export ffi_names bytes (data:num list) syms exp ret pk =
    let lsyms = get_sym_labels syms in
    SmartAppend
      (SmartAppend (List preamble)
      (SmartAppend (List (data_section ".quad" ret))
      (SmartAppend (split16 (words_line «\t.quad » word_to_string) data)
      (SmartAppend (List data_buffer)
      (SmartAppend (startup ret pk) (^ffi_code ret))))))
      (SmartAppend (split16 (words_line «\t.byte » byte_to_string) bytes)
      (SmartAppend (List arm8_code_buffer)
      (SmartAppend (emit_symbols lsyms)
      (if ret then
        (SmartAppend ^entry_point_code (export_funcs lsyms exp))
      else List []))))
End
