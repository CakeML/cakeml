(*
  The infer_t datatype and various to_string functions.
*)
Theory infer_t
Ancestors
  mlstring mlint ast semanticPrimitives typeSystem
Libs
  preamble

val _ = numLib.temp_prefer_num();

Datatype:
 infer_t =
    Infer_Tvar_db num
  | Infer_Tapp (infer_t list) type_ident
  | Infer_Tuvar num
End

Definition id_to_string_def:
  (id_to_string (Short s) = s) ∧
  (id_to_string (Long x id) =
    concat [x; implode "."; id_to_string id])
End

(* ts = MAP Tvar tvs *)
Definition is_tvars_def:
  is_tvars [] ts = NULL ts ∧
  is_tvars (tv::tvs) ts =
    case ts of
    | (Tvar v::ts) => v = tv ∧ is_tvars tvs ts
    | _ => F
End

Definition get_tyname_def:
  get_tyname n (Bind [] []) = NONE /\
  get_tyname n (Bind [] ((m,ys)::xs)) =
    (case get_tyname n ys of
     | NONE => get_tyname n (Bind [] xs)
     | SOME x => SOME (m ^ «.» ^ x)) /\
  get_tyname n (Bind ((tyname,tvs,t)::xs) m) =
    (* skips abbreviations for instances of a type, e.g. type u = int t *)
    if (case t of Tapp ts m => m = n ∧ is_tvars tvs ts | _ => F) then
      SOME tyname
    else get_tyname n (Bind xs m)
End

Definition type_ident_to_string_def:
  type_ident_to_string tys ti =
  if ti = Tarray_num then
    «Array.array»
  else if ti = Tbool_num then
    «bool»
  else if ti = Tchar_num then
    «char»
  else if ti = Texn_num then
    «exn»
  else if ti = Tint_num then
    «int»
  else if ti = Tlist_num then
    «list»
  else if ti = Tref_num then
    «ref»
  else if ti = Tstring_num then
    «string»
  else if ti = Tvector_num then
    «Vector.vector»
  else if ti = Tword64_num then
    «Word64.word»
  else if ti = Tword8_num then
    «Word8.word»
  else if ti = Tword8array_num then
    «byte_array»
  else if ti = Tdouble_num then
    «Double.double»
  else
    case get_tyname ti tys of
    | NONE => mlint$toString (&ti)
    | SOME s => s
End

Definition ty_var_name_def:
  ty_var_name n =
    if n < 26 then implode ("'" ++ [CHR (n + ORD #"a")]) else
                   concat [implode "'"; mlint$toString (&n)]
End

Definition commas_def:
  commas c [] = [] /\
  commas c [x] = [x] /\
  commas c (x::ys) = x :: c :: commas c ys
End

Definition add_parens_def:
  add_parens threshold (x,n) =
    if threshold < n:num then concat [«(»; x; «)»] else x
End

Definition inf_type_to_string_rec_def:
  (inf_type_to_string_rec tys (Infer_Tuvar n) =
    (concat [«_»; mlint$toString (&n)],0)) ∧
  (inf_type_to_string_rec tys (Infer_Tvar_db n) =
    (concat [ty_var_name n],0n)) ∧
  (inf_type_to_string_rec tys (Infer_Tapp ts ti) =
    if ti = Tfn_num then
     (case ts of
      | [t1; t2] =>
        (concat [add_parens 2 (inf_type_to_string_rec tys t1); « -> »;
                 add_parens 3 (inf_type_to_string_rec tys t2)],3)
      | _ => (implode "<bad function type>",0))
    else if ti = Ttup_num then
     (case ts of
      | [] => («unit»,0)
      | [t] => inf_type_to_string_rec tys t
      | _ => (concat (commas « * »
               (MAP (add_parens 1) (inf_type_to_string_rec_list tys ts))),2n))
    else
      case ts of
      | [] => (type_ident_to_string tys ti,0)
      | [t] =>
        (concat [add_parens 1 (inf_type_to_string_rec tys t); « »;
                 type_ident_to_string tys ti],1)
      | _ =>
        (concat ([«(»] ++
                 commas «, »
                   (MAP (add_parens 5) (inf_type_to_string_rec_list tys ts)) ++
                 [«) »; type_ident_to_string tys ti]),1)) ∧
  inf_type_to_string_rec_list tys [] = [] ∧
  inf_type_to_string_rec_list tys (t::ts) =
    inf_type_to_string_rec tys t ::
    inf_type_to_string_rec_list tys ts
Termination
  WF_REL_TAC ‘measure $ λx. case x of INL (_,t) => infer_t_size t
                                    | INR (_,ts) => list_size infer_t_size ts’
End

Definition inf_type_to_string_def:
  inf_type_to_string tys t = FST (inf_type_to_string_rec tys t)
End
