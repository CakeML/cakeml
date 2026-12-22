signature ml_translatorLib =
sig

    include Abbrev

    (* main functionality *)

    (* cml_trans translates a definition, e.g. cml_trans listTheory.MAP, and
       returns the certificate theorem. It fails if the translation would get
       a precondition. *)
    val cml_trans            : thm -> thm

    (* cml_trans_pre translates a definition whose translation gets a
       precondition, and returns the definition of the precondition. It fails
       if the translation does not get a precondition. The string gives the
       names of the preconditions, one for each function of a mutually
       recursive definition, separated by spaces; the empty string gives the
       default names, f_pre for a function f. The precondition of a recursive
       function is defined inductively, and its certificate is proved by
       induction on the precondition, so no induction theorem is needed for
       the function. Once proved, a precondition is removed from the
       certificates with update_precondition. *)
    val cml_trans_pre        : string -> thm -> thm

    (* The auto variants also translate the definitions of the constants
       that have not been translated yet. These are found using
       !find_def_for_const, which by default looks up the user definition of
       the constant (see DefnBase.lookup_userdef). As in the cv translator,
       cml_auto_trans_pre allows these to get preconditions, which then show
       up in the precondition it defines; cml_auto_trans does not. *)
    val cml_auto_trans       : thm -> thm
    val cml_auto_trans_pre   : string -> thm -> thm

    (* for use in libraries: translates a definition whose translation may or
       may not get a precondition, and returns the certificate theorem and
       the definition of the precondition, or TRUTH if there is none *)
    val cml_trans_any        : thm -> thm * thm

    (* abstract translations, which are turned into declarations with
       concretise and concretise_all *)
    val cml_abs_trans          : thm -> thm
    val cml_abs_trans_pre      : string -> thm -> thm
    val cml_abs_auto_trans     : thm -> thm
    val cml_abs_auto_trans_pre : string -> thm -> thm

    (* how preconditions are handled: none allowed (as by cml_trans),
       required with the given names (as by cml_trans_pre), or allowed
       (used for the functions that come with registered types) *)
    datatype pre_mode = No_pre | With_pre of string | Any_pre
    val options_of_mode : pre_mode -> bool * bool * string list


    val translate_tm : term -> thm   (* e.g. try translate_tm ``\x.x`` *)
    val hol2deep     : Context.t -> term -> thm
    val hol2val      : term -> term  (* e.g. try hol2val ``5:num`` *)

    val starts_with_ptr_eq    : term -> bool
    val ptr_eq_guard          : Context.t -> term -> thm
    val discharge_ptr_eq_pre : thm -> thm

    val concretise : term list -> unit
    val concretise_all : unit -> unit

    val ml_prog_update : (ml_progLib.ml_prog_state ->
                          ml_progLib.ml_prog_state) -> unit

    val get_ml_prog_state : unit -> ml_progLib.ml_prog_state

    val declare_new_ref : string -> term -> thm

    (* interface for teaching the translator about new types *)

    val add_type_inv   : term -> hol_type -> unit
    val get_type_inv   : hol_type -> term

    val fetch_v_fun    : hol_type -> (term * thm list)

    val add_eval_thm   : thm -> thm
    val add_user_proved_v_thm : thm -> thm

    val store_eq_thm   : thm -> thm
    val register_type  : hol_type -> unit
    val abs_register_type : hol_type -> unit
    val ignore_type    : hol_type -> unit

    val register_exn_type   : hol_type -> unit
    val abs_register_exn_type : hol_type -> unit
    val full_name_of_type   : hol_type -> string
    val case_of             : hol_type -> thm
    val eq_lemmas           : unit -> thm list

    (* prove an EqualityType, assuming some for parameters types if needed *)
    val EqualityType_rule   : hol_type list -> hol_type -> thm

    (* CakeML signature generation and extraction *)
    (* Get the CakeML signature of a named CakeML function which was created by translation *)
    (* Returns ``:spec`` *)
    val sig_of_mlname : string -> term

    (* Get the CakeML signatures for a list of CakeML functions which were created by translation *)
    (* Returns ``:spec list`` *)
    val module_signatures : string list -> term

    (* loading / storing state of translator *)

    val translation_extends   : string -> unit

    (* Extends several translations at once. At most one of them can have a
       CakeML program that the others do not extend; the translations in the
       others must have been made using cml_abs_trans. *)
    val translation_extends_list : string list -> unit

    (* Strict abstract mode: like translation_extends_list, but the CakeML
       program cannot be changed in the current theory, i.e. only cml_abs_trans
       can be used and all types must have been registered in the extended
       theories. Theories that use this can be built in parallel and then be
       combined using translation_extends_list and concretise_all. *)
    val abs_translation_extends  : string list -> unit

    val reset_translation     : unit -> unit   (* bring back to initial state *)
    val finalise_translation  : unit -> unit   (* happens automatically at export *)

    (* simplification of preconditions *)

    val update_precondition  : thm -> thm

    (* configuration *)

    val pick_name            : (term -> string) ref
    val use_long_names       : bool ref
    val use_mem_intro        : bool ref
    val next_ml_names        : (string list) ref
    val print_asts           : bool ref
    val use_full_type_names  : bool ref
    val add_preferred_thy    : string -> unit
    val find_def_for_const   : (term -> thm) ref
    val clean_on_exit        : bool ref
    val generate_sigs        : bool ref

    (* internals, for the monadic translation *)

    val match_rec_pattern            : term -> term * string * term
    val install_rec_pattern          : term -> string -> string -> unit
    val uninstall_rec_patterns       : unit -> unit
    val preprocess_def               : Context.t -> thm -> bool * thm list * thm option
    val get_unique_name              : string -> string
    val get_next_ml_name             : string -> string
    val get_info                     : thm -> string * string * term * term * thm
    val get_nchotomy_of              : Context.t -> hol_type -> thm
    val sat_hyp_lemma                : thm
    val comma                        : string list -> string
    val rev_param_list               : term -> term list
    val print_fname                  : string -> thm -> unit
    val last_fail                    : term ref
    val check_inv                    : string -> term -> thm -> thm
    val remove_primes                : thm -> thm
    val clean_assumptions            : thm -> thm
    val SIMP_EqualityType_ASSUMS     : thm -> thm
    val FORCE_GEN                    : term -> thm -> thm
    val rename_bound_vars_rule       : string -> thm -> thm
    val clean_uppercase              : string -> string
    val prove_EvalPatRel             : Context.t -> term -> (term -> thm) -> thm
    val dest_pmatch_K_T              : term -> term * (term * term) list
    val dest_pmatch_row_K_T          : term -> term * term
    val is_pmatch                    : term -> bool
    val to_pattern                   : term -> term
    val pmatch_preprocess_conv       : Context.t -> term -> thm
    val register_term_types          : (hol_type -> unit) -> term -> unit
    val get_curr_v_defs              : unit -> thm list
    val get_pre_var                  : term -> string -> term
    val pre_name_of                  : string -> string
    val get_pre_names                : unit -> (string * string) list
    val set_pre_names                : (string * string) list -> unit
    val find_def_for_const_wrapper   : term -> thm
    val ex_rename_bound_vars_rule    : thm -> thm
    val force_thm_the                : thm option -> thm
    val clean_precondition           : thm -> thm
    val quietDefine                  : term quotation -> thm
    val derive_split                 : term -> thm
    exception UnableToTranslate of term
    exception PreconditionGenerated of string list

    val find_const_name : string -> string
    val add_v_thms : string * string * thm * thm -> unit
    val lookup_v_thm : term -> thm
    val remove_Eq_from_v_thm : thm -> thm
    val clean_v_thms : unit -> unit
    val filter_v_thms : ((string * string * term * thm * thm * string list) -> bool) -> int

    (* Internal - handling type constructor names *)
    val mk_cons_name : term -> string
    val enter_cons_name : term * term -> string
    val lookup_cons_name : string -> term * string list
    val instantiate_cons_name : thm -> thm
    val get_cons_names : unit -> (string * (term * string list)) list

    (* Internal - for preprocess_monadic_def *)
    val force_eqns                   : thm -> thm
    val is_rec_def                   : thm -> bool
    val mutual_to_single_line_def    : Context.t -> thm -> thm list * thm option
    val remove_pair_abs              : Context.t -> thm -> thm
    val get_preprocessor_rws         : unit -> thm list
    val AUTO_ETA_EXPAND_CONV         : (term * int) list -> conv
    val find_ind_thm                 : thm -> thm

    val auto_prove                   : Context.t -> string -> term * tactic -> thm

    (* for debugging *)
    val pmatch_hol2deep_fail : term ref
    val pmatch_hol2deep : Context.t -> term -> (term -> thm) -> thm

    val prove_EvalPatBind_fail : term ref
    val prove_EvalPatBind : Context.t -> term -> (term -> thm) -> thm

    val prove_EvalPatRel_fail : term ref
    val get_term :string -> term

    val trace_timing_to : string option ref

    (* returns the induction theorem for the latest rec translation *)
    val latest_ind : unit -> thm

    (* configure whether HOL_STRING_TYPE is to be used *)
    val use_string_type : bool -> unit

    (* configure whether sub_check is default for num subtraction *)
    val use_sub_check : bool -> unit

    (* whether num subtraction generates preconditions, i.e. is not checked *)
    val sub_generates_precondition : unit -> bool

end
