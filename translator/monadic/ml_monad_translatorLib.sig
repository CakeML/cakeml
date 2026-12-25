(*
  The signature of the monadic translator.
*)
signature ml_monad_translatorLib =
sig
    include ml_monadStoreLib

    (* Functions to initialize the translation *)
    val start_static_init_fixed_store_translation :
        (string * thm * thm * thm) list ->
        (string * thm * thm * thm * thm * thm * thm * thm) list ->
        (string * (int * thm) * thm * thm * thm * thm * thm) list ->
        string -> hol_type -> thm -> (thm * thm) list -> string list ->
        (thm * thm) option -> term option
      ->
        monadic_translation_parameters *
        store_translation_result * (thm * thm) list

    val start_dynamic_init_fixed_store_translation :
       (string * thm * thm) list ->
       (string * thm * thm * thm * thm * thm * thm) list ->
       (string * thm * thm * thm * thm * thm) list ->
        string -> hol_type -> thm -> (thm * thm) list -> string list ->
        thm option
      ->
        monadic_translation_parameters * (thm * thm) list

    (* Other functions to initialize the translation - the above ones should be preferred *)
    val init_translation :
        monadic_translation_parameters -> (thm * thm) list ->
        (thm * thm * thm * thm * thm * thm) list ->
        (thm * thm * thm * thm * thm) list ->
        (thm * thm) list ->
        thm option -> thm -> string list -> thm option
        -> unit

    val add_raise_handle_functions : (thm * thm) list -> thm -> (thm * thm) list

    val add_access_pattern : thm -> thm

    (* Translation functions, in the style of cml_trans etc. from
       ml_translatorLib: cml_m_trans fails if the translation would get a
       precondition, cml_m_trans_pre returns the definition of one, and fails
       for a non-recursive function that needs none, as cml_trans_pre does.
       The string gives the names of the preconditions, separated by spaces;
       the empty string gives the default names f_pre for a function f. The
       auto variants also translate the definitions of the constants that
       have not been translated yet: monadic ones with cml_m_auto_trans, the
       others with cml_auto_trans. *)
    val cml_m_trans : thm -> thm
    val cml_m_trans_pre : string -> thm -> thm
    val cml_m_auto_trans : thm -> thm
    val cml_m_auto_trans_pre : string -> thm -> thm

    (* Translation of a function that runs a monadic function on a state *)
    val cml_m_trans_run : thm -> thm
    val cml_m_trans_run_pre : string -> thm -> thm

    val m2deep : Context.t -> term -> thm

    (* Update precondition for dynamic specifications *)
    val update_local_precondition : thm -> thm

    (* Resume prior monadic translation.

       Loads the state specific to the monadic translation from the specified
       theory, followed by a call to translation_extends from the 'standard'
       translator (i.e. fetching the rest of the translator state). *)
    val m_translation_extends : string -> unit

end
