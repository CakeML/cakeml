(*
  Functions for in-logic evaluation of the CakeML compiler.
  These use HOL's cv_compute facility.
*)
structure eval_cake_compileLib :> eval_cake_compileLib =
struct

open preamble cv_transLib;
open exportTheory;
open to_data_cvTheory reg_alloc_oracle_cvTheory;

type arch_thms =
  { default_config_def       : thm
  , to_livesets_def          : thm
  , compile_cake_def         : thm
  , compile_cake_imp         : thm
  , compile_cake_explore_def : thm
  , cv_export_def            : thm }

type comp_input =
  { prefix               : string
  , conf_def             : thm
  , prog_def             : thm
  , main_return          : bool
  , output_filename      : string
  , output_conf_filename : string option }

type explore_input =
  { conf_def        : thm
  , prog_def        : thm
  , langs           : string list
  , passes          : string list
  , funs            : string list
  , output_filename : string }

fun write_cv_char_list_to_file filename cv_char_list_tm = let
  val s = print ("Writing cv to file: " ^ filename ^"\n")
  val f = TextIO.openOut filename
  fun loop tm =
  if can (cvSyntax.dest_cv_pair) tm
  then
  let
    val (n,rest) = cvSyntax.dest_cv_pair tm
    val c = cvSyntax.dest_cv_num n |> numSyntax.int_of_term |> chr
    val _ = TextIO.output1(f,c)
    in
      loop rest
    end
  else
    ()
  val _ = loop cv_char_list_tm
  in TextIO.closeOut f end;

(* reads a cv encoding of a string, i.e. a list of character codes *)
fun cv_string_to_string tm = let
  fun loop tm acc =
    if can cvSyntax.dest_cv_pair tm then let
      val (n,rest) = cvSyntax.dest_cv_pair tm
      val c = cvSyntax.dest_cv_num n |> numSyntax.int_of_term |> chr
      in loop rest (c::acc) end
    else String.implode (rev acc)
  in loop tm [] end;

fun allowing_rebind f = HOLFlags.trace ("Theory.allow_rebinds", 1) f;

fun report s = print (String.concat ["eval_cake: ", s, " --- ",
                  Date.toString (Date.fromTimeLocal (Time.now())),"\n"])

fun delete_oracle_bindings prefix = let
  val _ = Theory.delete_binding (prefix ^ "temp_oracle_cv_def")
  val _ = Theory.delete_binding (prefix ^ "temp_oracle_def")
  in () end

(* Translates the program to cv and computes a register allocation oracle
   for it; c_tm is the (evaluated) compiler configuration. Returns the
   configuration with the oracle installed. *)
fun conf_with_oracle (arch : arch_thms) prefix c_tm prog_def = let
  val _ = (cv_memLib.verbosity_level := cv_memLib.Verbose)
  val _ = allowing_rebind (cv_trans_deep_embedding EVAL) prog_def
  val _ = report "cv_trans_deep_embedding prog_def finished"
  val input_tm = #to_livesets_def arch |> GEN_ALL
    |> SPEC (prog_def |> concl |> lhs)
    |> SPEC c_tm |> concl |> lhs |> mk_fst
  val oracles_cv = let
    val _ = report "about to run cv_eval on to_livesets_def"
    val graphs_raw = cv_eval_raw input_tm |> rconc
    val _ = report "cv_eval to_livesets finished"
    in reg_allocComputeLib.get_oracle_cv_raw reg_alloc.Irc graphs_raw end
  val _ = report "external register allocation finished"
  (* The oracle is defined as a cv constant, temp_oracle_cv, and the
     oracle itself, temp_oracle, is defined as to_list ... applied to it. *)
  val cv_name = prefix ^ "temp_oracle_cv"
  val x = mk_var ("x", cvSyntax.cv)
  val oracle_cv_def = allowing_rebind new_definition (cv_name ^ "_def",
    mk_eq (mk_comb (mk_var (cv_name, cvSyntax.cv --> cvSyntax.cv), x),
           oracles_cv))
  val _ = DefnBase.register_defn {tag = "user", thmname = cv_name ^ "_def"}
  val oracle_cv_tm = oracle_cv_def |> SPEC (cvSyntax.mk_cv_num numSyntax.zero_tm)
                                   |> concl |> lhs
  val to_tm = from_to_oracle |> concl |> rand |> lhs |> rand |> rator
  val oracle_def = allowing_rebind (mk_abbrev (prefix ^ "temp_oracle"))
                     (mk_comb (to_tm, oracle_cv_tm))
  (* Share the program and oracle before checking the oracle's encoding. *)
  val _ = PolyML.shareCommonData (PolyML.rootFunction, oracle_cv_def, c_tm, prog_def)
  (* Check, using cv_compute, that the cv term is a valid encoding, which
     gives the cv_rep theorem: from_list ... temp_oracle = temp_oracle_cv 0 *)
  val norm_tm = cv_oracle_norm_def |> SPEC_ALL |> concl |> lhs |> rator
  val check_tm = cvSyntax.mk_cv_eq (mk_comb (norm_tm, oracle_cv_tm), oracle_cv_tm)
  val check_th = cv_computeLib.cv_compute
                   [oracle_cv_def, cv_oracle_norm_def, cv_oracle_spt_norm_def]
                   check_tm
  val cv_rep_th = MATCH_MP from_to_oracle check_th
    |> CONV_RULE (LAND_CONV (RAND_CONV (REWR_CONV (SYM oracle_def))))
  val _ = allowing_rebind save_thm (cv_name ^ "_thm[cv_rep]", cv_rep_th)
  val _ = report "cv_rep theorem for temp_oracle proved"
  val oracle_tm = oracle_def |> concl |> lhs
  in backendTheory.set_oracle_def
       |> SPEC c_tm |> SPEC oracle_tm |> concl |> lhs end

fun eval_cake_compile_general (arch : arch_thms) (input : comp_input) = let
  val { prefix, conf_def, prog_def, main_return
      , output_filename , output_conf_filename } = input
  val { default_config_def, to_livesets_def, compile_cake_explore_def
      , compile_cake_def, compile_cake_imp, cv_export_def } = arch
  fun define_abbrev name tm =
    HOLFlags.trace ("Theory.allow_rebinds", 1)
      (mk_abbrev (prefix ^ name)) tm
  val c = conf_def |> CONV_RULE (RAND_CONV EVAL)
  val _ = report "config EVAL-ed"
  val c_oracle_tm = conf_with_oracle arch prefix (c |> concl |> rhs) prog_def
  val oracle_tm = c_oracle_tm |> rand
  val input_tm = compile_cake_def |> GEN_ALL
    |> SPEC (prog_def |> concl |> lhs)
    |> SPEC c_oracle_tm |> concl |> lhs
  (* to_sum t1 t2 (Pair (Num 1) y) = INR (t2 y) *)
  val to_sum_inr = cv_typeTheory.to_sum_def |> cj 2 |> SPEC_ALL
    |> INST [mk_var("x",cvSyntax.cv) |->
               cvSyntax.mk_cv_num (numSyntax.term_of_int 1)]
    |> SIMP_RULE (srw_ss()) [cvTheory.Num_11]
  val to_pair = cv_typeTheory.to_pair_def |> cj 1
  val _ = report "about to run cv_eval_raw on complie_cake_def"
  val th1 = cv_eval_raw input_tm
            |> CONV_RULE (PATH_CONV "lr" (REWRITE_CONV [GSYM c]))
  val _ = report "cv_eval_raw complie_cake_def finished"
  (* the result is INL msg when compilation failed *)
  val (tag,payload) = th1 |> concl |> rhs |> rand |> cvSyntax.dest_cv_pair
  val _ = if aconv tag (cvSyntax.mk_cv_num numSyntax.zero_tm) then let
            val msg = cv_string_to_string payload
            val _ = print ("\n### ERROR: compilation failed\n" ^ msg ^ "\n\n")
            in failwith ("compilation failed: " ^ msg) end
          else ()
  val th2 = th1 |> CONV_RULE (PATH_CONV "r" (REWR_CONV to_sum_inr))
  val c2n_Num = cvTheory.c2n_def |> cj 1
  val th3 = th2 |> CONV_RULE (PATH_CONV "rr" (REWR_CONV to_pair)
                        THENC PATH_CONV "rrr" (REWR_CONV to_pair)
                        THENC PATH_CONV "rrrr" (REWR_CONV to_pair)
                        THENC PATH_CONV "rrrrr" (REWR_CONV to_pair)
                        THENC PATH_CONV "rrrrrr" (REWR_CONV to_pair)
                        THENC PATH_CONV "rrrrrrr" (REWR_CONV to_pair)
                        THENC PATH_CONV "rrrrrrrr" (REWR_CONV to_pair)
                        THENC PATH_CONV "rrrlr" (REWR_CONV c2n_Num)
                        THENC PATH_CONV "rrrrrlr" (REWR_CONV c2n_Num)
                        THENC PATH_CONV "rrrrrrrlr" (REWR_CONV c2n_Num))
  val _ = report "to_pair evaluation finished"
  (* Share the verified compilation result before defining its components. *)
  val _ = PolyML.shareCommonData (PolyML.rootFunction, th3, c, oracle_tm)
  fun abbrev_inside name path th = let
    val tm = dest_path path (concl th)
    val def = define_abbrev name tm
    in (def, CONV_RULE (PATH_CONV path (REWR_CONV (SYM def))) th) end
  val (code_def,th) = abbrev_inside "code" "rrlr" th3
  val (data_def,th) = abbrev_inside "data" "rrrrlr" th
  val (ffis_def,th) = abbrev_inside "ffis" "rrrrrrlr" th
  val (syms_def,th) = abbrev_inside "syms" "rrrrrrrrlr" th
  val (conf_def,th) = abbrev_inside "conf" "rrrrrrrrr" th
  val _ = report "abbrevations for result defined"
  fun new_spec th =
    new_specification(prefix ^ "compiled",
                      [prefix ^ "oracle", prefix ^ "info"], th)
  val result_th = MATCH_MP compile_cake_imp th
    |> REWRITE_RULE [LENGTH_NIL]
    |> CONV_RULE (UNBETA_CONV oracle_tm)
    |> MATCH_MP backend_asmTheory.exists_oracle
    |> CONV_RULE (PATH_CONV "b" BETA_CONV)
    |> new_spec
  val _ = report "new_spec run on result"
  (* --- *)
  val e = cv_export_def |> concl |> strip_forall |> snd |> lhs
  val cv_ty = cvSyntax.cv
  fun get_one_subst name abbrev_def =
    mk_var(name,cvSyntax.cv) |-> (abbrev_def |> concl |> rhs |> rand)
  fun cv_explode e = SPEC e basis_cvTheory.cv_mlstring_explode_def |> concl |> lhs
  fun cv_concat e = SPEC e basis_cvTheory.cv_mlstring_concat_def |> concl |> lhs
  fun cv_append e = SPEC e basis_cvTheory.cv_misc_append_def |> concl |> lhs
  val export_tm = e |> cv_append |> cv_concat |> cv_explode |> subst
    [get_one_subst "cv_ffi_names" ffis_def,
     get_one_subst "cv_data" data_def,
     get_one_subst "cv_bytes" code_def,
     get_one_subst "cv_syms" syms_def,
     mk_var("cv_exp",cvSyntax.cv) |-> cvSyntax.mk_cv_num numSyntax.zero_tm,
     mk_var("cv_ret",cvSyntax.cv) |-> cvSyntax.mk_cv_num
       (if main_return then (numSyntax.mk_numeral (Arbnum.fromInt 1))
        else numSyntax.zero_tm),
     mk_var("cv_pk",cvSyntax.cv)  |-> cvSyntax.mk_cv_num numSyntax.zero_tm]
  val _ = null (free_vars export_tm) orelse failwith "failed to eval export"
  (*
    cv_repLib.cv_rep_for []
    “explode $ concat $ misc$append (x64_export x64_ffis x64_code x64_data x64_syms)”
  *)
  val _ = report "about to run cv_compute on export"
  (* Share large compiler results before evaluating the assembly export. *)
  val _ = PolyML.shareCommonData (PolyML.rootFunction, export_tm, conf_def, result_th)
  val l = cv_computeLib.cv_compute (cv_transLib.cv_eqs_for export_tm) export_tm
          |> concl |> rhs
  val _ = report "cv_compute on export finished"
  val _ = write_cv_char_list_to_file output_filename l
  val _ = case output_conf_filename of NONE => ()
          | SOME fname => write_cv_char_list_to_file fname
                            (conf_def |> concl |> rhs |> rand)
  (* --- *)
  val _ = delete_oracle_bindings prefix
  val _ = Theory.delete_binding (prefix ^ "syms_def")
  val _ = report "theory tidy up finished"
  in result_th end;

fun eval_cake_compile_with_conf arch prefix conf_def prog_def filename =
  eval_cake_compile_general arch
    { prefix               = prefix
    , conf_def             = conf_def
    , prog_def             = prog_def
    , main_return          = false
    , output_filename      = filename
    , output_conf_filename = NONE };

fun eval_cake_compile arch prefix =
  eval_cake_compile_with_conf arch prefix (#default_config_def arch);

(* Runs the compiler explorer: writes the intermediate forms of the program
   selected by langs, passes and funs to output_filename (see tap_config in
   presLang for the meaning of the filters; [] means no filtering). The
   program is compiled down to labLang, but no machine code is produced. *)
fun eval_cake_explore (arch : arch_thms) (input : explore_input) = let
  val { conf_def, prog_def, langs, passes, funs, output_filename } = input
  val prefix = "explore_"
  fun strs xs = listSyntax.mk_list (map mlstringSyntax.mk_mlstring xs,
                                    mlstringSyntax.mlstring_ty)
  val tap_tm = “<| explore_flag := T;
                   explore_langs := ^(strs langs);
                   explore_passes := ^(strs passes);
                   explore_funs := ^(strs funs) |>”
  val c_tm = “^(conf_def |> concl |> rhs) with tap_conf := ^tap_tm”
             |> EVAL |> rconc
  val _ = report "config EVAL-ed"
  val c_oracle_tm = conf_with_oracle arch prefix c_tm prog_def
  val input_tm = #compile_cake_explore_def arch |> GEN_ALL
    |> SPEC (prog_def |> concl |> lhs)
    |> SPEC c_oracle_tm |> concl |> lhs
  val _ = report "about to run cv_eval_raw on compile_cake_explore_def"
  val th = cv_eval_raw input_tm
  val _ = report "cv_eval_raw compile_cake_explore_def finished"
  val _ = write_cv_char_list_to_file output_filename
            (th |> concl |> rhs |> rand |> rand)
  val _ = delete_oracle_bindings prefix
  in () end;

val _ = HOLFlags.set_trace "TheoryPP.include_html_docs" 0;

(* --- for debugging ---
   val _ = (max_print_depth := 15);
   val arch = x64_arch_thms;
   val input =
       { prefix               = "x64_"
       , conf_def             = #default_config_def x64_arch_thms
       , prog_def             = Define `prog = [] : ast$dec list`
       , main_return          = false
       , output_filename      = "test.S"
       , output_conf_filename = SOME "test_conf.txt" } : comp_input;
*)

end
