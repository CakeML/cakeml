signature ml_sptreeLib =
sig

  (* translates the named sptree functions, and the sptree functions that they
     use, e.g. translate_sptree_funs ["lookup","toAList"]; the translation being
     extended must contain std_prelude

     Warns when a previous translation of a function is shadowed. Functions that
     are used, but not named, are only translated if there is no translation, or
     if the previous translation is of the original, slower definition.

     The translations have no run-time checks for num subtraction, regardless
     of the setting of use_sub_check. *)
  val translate_sptree_funs : string list -> unit

  (* translates all of the supported sptree functions *)
  val translate_sptree : unit -> unit

end
