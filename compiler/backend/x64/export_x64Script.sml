(*
  Define the format of the compiler-generated .S file for x64
*)
Theory export_x64
Ancestors
  export
Libs
  preamble

(*
CakeML expects 4 arguments in order:

RDI - entry address i.e., the address of cake_main
RSI - first address of heap
RDX - first address of stack
RCX - first address past the stack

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
       «     .p2align 12\n»;
       «     .globl  cdecl(cake_text_begin)\n»;
       «cdecl(cake_text_begin):\n»;
       «     .globl  cdecl(cml_main)\n»;
       «     .globl  cdecl(cml_heap)\n»;
       «     .globl  cdecl(cml_stack)\n»;
       «     .globl  cdecl(cml_stackend)\n»;
       «#if defined(__APPLE__)\n»;
       «\n»;
       «#elif defined(__WIN32)\n»;
       «     .func   cml_main\n»;
       «#else\n»;
       «     .type   cml_main, function\n»;
       «#endif\n»;
       «cdecl(cml_main):\n»;
       «     pushq   %rbp                            # push base pointer\n»;
       «     movq    %rsp, %rbp                      # save stack pointer\n»;
       «     leaq    cake_main(%rip), %rdi           # arg1: entry address\n»;
       «     movq    cdecl(cml_heap)(%rip), %rsi     # arg2: first address of heap\n»])
    (SmartAppend (List
      (if ~pk then
        [«     movq    cdecl(cml_bitmaps)(%rip), %rax\n»;
         «     movq    %rax, 0(%rsi)                   # store bitmap pointer\n»;
         «     movq    cdecl(cml_bitmaps_buffer_begin)(%rip), %rax\n»;
         «     movq    %rax, 8(%rsi)                   # store bitmap mutable start pointer\n»;
         «     movq    cdecl(cml_bitmaps_buffer_end)(%rip), %rax\n»;
         «     movq    %rax, 16(%rsi)                  # store bitmap mutable end pointer\n»;
         «     leaq    cdecl(cake_codebuffer_begin)(%rip), %rax\n»;
         «     movq    %rax, 24(%rsi)                  # store code mutable start pointer\n»;
         «     leaq    cdecl(cake_codebuffer_end)(%rip), %rax\n»;
         «     movq    %rax, 32(%rsi)                  # store code mutable end pointer\n»]
      else []))
    (SmartAppend (List
      [«     movq    cdecl(cml_stack)(%rip), %rdx    # arg3: first address of stack\n»;
       «     movq    cdecl(cml_stackend)(%rip), %rcx # arg4: first address past the stack\n»])
    (SmartAppend (List
      (if ret then
        [«     jmp     cml_enter\n»]
      else
        [«     jmp     cake_main\n»]))
    (List
      [«\n»;
       «#if defined(__WIN32)\n»;
       «     .endfunc\n»;
       «#endif\n»]))))
End

Definition ffi_asm_def:
  (ffi_asm [] = Nil) /\
  (ffi_asm (ffi::ffis) =
      SmartAppend (List [
       «cake_ffi»; ffi; «:\n»;
       «     pushq   %rax\n»;
       «     jmp     wcdecl(ffi»; ffi; «)\n»;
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
       "     pushq   %rax                            # return address";
       "     pushq   %rax                            # keep %rsp 16-byte aligned";
       "     callq   wcdecl(cml_free)";
       "     popq    %rax";
       "     ret";
       "     .p2align 4";
       "";
       "cake_malloc:";
       "     pushq   %rax                            # return address";
       "     pushq   %rax                            # keep %rsp 16-byte aligned";
       "     callq   wcdecl(cml_malloc)";
       "     movq    %rax, %rdi                      # result in ptr_reg";
       "     popq    %rax";
       "     ret";
       "     .p2align 4";
       "";
       "cake_install:";
       "     pushq   %rax                            # return address";
       "     pushq   %rax                            # keep %rsp 16-byte aligned";
       "     callq   wcdecl(cml_install)";
       "     movq    %rax, %rdi                      # destination back in ptr_reg";
       "     popq    %rax";
       "     ret";
       "     .p2align 4";
       "";
       "cake_exit:"] ++
       (if ret then
         ["     jmp     cml_return"]
       else
         ["     callq   cdecl(cml_exit)"]) ++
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

Definition windows_ffi_asm_def:
  (windows_ffi_asm [] = Nil) /\
  (windows_ffi_asm (ffi::ffis) =
      SmartAppend (List [
       «windows_ffi»; ffi; «:\n»;
       «     movq    %rcx, %r9\n»;
       «     movq    %rdx, %r8\n»;
       «     movq    %rsi, %rdx\n»;
       «     movq    %rdi, %rcx\n»;
       «     jmp     cdecl(ffi»; ffi; «)\n»;
       «\n»]) (windows_ffi_asm ffis))
End

val windows_ffi_code' =
  ``λret. SmartAppend
    (
     List [«\n/* Windows Compatibility for CakeML FFI interface */\n\n»]
    )
    (
    SmartAppend
     (windows_ffi_asm (REVERSE ffi_names))
     (List (MAP (\n. strlit(n ++ "\n"))
      (["windows_cml_free:";
        "     movq    %rdi, %rcx";
        "     jmp     cdecl(cml_free)";
        "";
        "windows_cml_malloc:";
        "     movq    %rdi, %rcx";
        "     jmp     cdecl(cml_malloc)";
        "";
        "windows_cml_install:";
        "     movq    %rcx, %r9";
        "     movq    %rdx, %r8";
        "     movq    %rsi, %rdx";
        "     movq    %rdi, %rcx";
        "     jmp     cdecl(cml_install)"] ++
       (if ret then (* don't need to treat cake_exit as a function *)
         []
       else
         ["windows_cml_exit:";
         "     movq    %rcx, %r9";
         "     movq    %rdx, %r8";
         "     movq    %rsi, %rdx";
         "     movq    %rdi, %rcx";
         "     callq   cdecl(cml_exit)"])))))``;

val (windows_ffi_code_true,windows_ffi_code_false) =
    (``^windows_ffi_code' T`` |> EVAL |> concl |> rand,
     ``^windows_ffi_code' F`` |> EVAL |> concl |> rand);

val windows_ffi_code =
  ``λret. if ret then ^windows_ffi_code_true else ^windows_ffi_code_false``;

val entry_point_code =
  ``(List (MAP (\n. strlit(n ++ "\n"))
    ["cml_enter:";
     "     sub     $0x30, %rsp";
     "     movq    %r12, -0x8(%rbp)";
     "     movq    %r13, -0x10(%rbp)";
     "     movq    %r14, -0x18(%rbp)";
     "     movq    %r15, -0x20(%rbp)";
     "     movq    %rbx, -0x28(%rbp)";
     "     jmp     cake_main";
     "";
     "windows_cake_enter:";
     "     movq    %rcx, %rdi";
     "     movq    %rdx, %rsi";
     "     movq    %r8, %rdx";
     "     movq    %r9, %rcx";
     "";
     "cake_enter:";
     "     pushq   %rbp";
     "     movq    %rsp, %rbp";
     "     sub     $0x30, %rsp";
     "     movq    %r12, -0x8(%rbp)";
     "     movq    %r13, -0x10(%rbp)";
     "     movq    %r14, -0x18(%rbp)";
     "     movq    %r15, -0x20(%rbp)";
     "     movq    %rbx, -0x28(%rbp)";
     "     movq    can_enter(%rip), %r11";
     "     cmp     $0, %r11";
     "     je      cake_err3";
     "     movq    $0, can_enter(%rip)";
     "     movq    ret_base(%rip), %r14";
     "     movq    ret_stack(%rip), %r12";
     "     movq    ret_stackend(%rip), %r13";
     "     lea     cake_return(%rip), %rax";
     "     jmp     *%r10";
     "     .p2align 4";
     "";
     "cml_return:";
     "     movq    %r14, ret_base(%rip)";
     "     movq    %r12, ret_stack(%rip)";
     "     movq    %r13, ret_stackend(%rip)";
     "";
     "cake_return:";
     "     movq    $1, can_enter(%rip)";
     "     mov     %edi, %eax";
     "     movq    -0x28(%rbp),%rbx";
     "     movq    -0x20(%rbp),%r15";
     "     movq    -0x18(%rbp),%r14";
     "     movq    -0x10(%rbp),%r13";
     "     movq    -0x8(%rbp),%r12";
     "     leave";
     "     ret";
     "     .p2align 4";
     "";
     "cake_err3:";
     "     pushq   %rax";
     "     movq    $3, %rdi";
     "     jmp     wcdecl(cml_err)";
     "     .p2align 4";
     "";
     "windows_cml_err:";
     "     movq    %rcx, %r9";
     "     movq    %rdx, %r8";
     "     movq    %rsi, %rdx";
     "     movq    %rdi, %rcx";
     "     jmp     cdecl(cml_err)";
     ""]))`` |> EVAL |> concl |> rand;

Definition export_func_def:
  export_func appl (name,label,start,len) =
    SmartAppend appl (List
    [«\n    .globl cdecl(»; name; «)\n»;
     «#if defined(__APPLE__)\n»;
     «\n»;
     «#elif defined(__WIN32)\n»;
     «     .func   cdecl(»; name; «)\n»;
     «#else\n»;
     «     .type   cdecl(»; name; «), function\n»;
     «#endif\n»;
     «cdecl(»; name; «):\n»;
     «     lea     »; name; «_jmp(%rip), %r10\n»;
     «     jmp     wcml(cake_enter)\n»;
            name; «_jmp:\n»;
     «     jmp     »; label; «\n»;
     «#if defined(__WIN32)\n»;
     «     .endfunc\n»;
     «#endif\n»;
    ])
End

Definition export_funcs_def:
  export_funcs lsyms exp =
    FOLDL export_func misc$Nil (FILTER ((flip MEM exp) o FST) lsyms)
End

Definition x64_export_def:
  x64_export ffi_names bytes (data:num list) syms exp ret pk =
    let lsyms = get_sym_labels syms in
    SmartAppend
      (SmartAppend
      (SmartAppend (List preamble)
      (SmartAppend (List (data_section ".quad" ret))
      (SmartAppend (split16 (words_line «\t.quad » word_to_string) data)
      (SmartAppend (List data_buffer)
      (SmartAppend (startup ret pk) (^ffi_code ret))))))
      (SmartAppend (split16 (words_line «\t.byte » byte_to_string) bytes)
      (SmartAppend (List code_buffer)
      (emit_symbols lsyms))))
      (SmartAppend (^windows_ffi_code ret)
      (if ret then
        (SmartAppend ^entry_point_code (export_funcs lsyms exp))
      else List []))
End

(*
  EVAL``append(split16 (words_line «\t.quad » word_to_string) [100n;393n;392n])``

  EVAL ``append (x64_export ["getArgs";"putChar";"getChar"] 400 300
    [3w;4w;5w;9w;11w;12w;13w;14w;79w;12w;91w;21w;34w;32w;53w;255w;128w;122w;127w]
    [0w;3w;2w;9w;3w;299w;3w;4w;100w;200w;10w;1w;3w;2w;4w;500w;1000w;12w;123w;93392039w;INT_MAXw])``
  |> concl |> rand |> listSyntax.dest_list |> fst |> map rand
  |> map stringSyntax.fromHOLstring |> concat |> print
*)
