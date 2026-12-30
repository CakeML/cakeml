(*
  SML version of definitions from pegexecTheory, which is in HOL's
  examples/formal-languages/context-free.
*)
structure pegexecML =
struct

open hol_preludeML locationML grammarML pegML

datatype ('atok,'bnt,'cvalue,'err) kont =
    ksym of ('atok,'bnt,'cvalue,'err) pegsym *
            ('atok,'bnt,'cvalue,'err) kont *
            ('atok,'bnt,'cvalue,'err) kont
  | appf1 of ('cvalue -> 'cvalue) * ('atok,'bnt,'cvalue,'err) kont
  | appf2 of ('cvalue -> 'cvalue -> 'cvalue) * ('atok,'bnt,'cvalue,'err) kont
  | dropErr of ('atok,'bnt,'cvalue,'err) kont
  | addErr of locs * 'err * ('atok,'bnt,'cvalue,'err) kont
  | cmpErrs of ('atok,'bnt,'cvalue,'err) kont
  | cmpEO of (locs * 'err) option * ('atok,'bnt,'cvalue,'err) kont
  | returnTo of ('atok * locs) list * 'cvalue option list *
                ('atok,'bnt,'cvalue,'err) kont
  | restoreEO of (locs * 'err) option * ('atok,'bnt,'cvalue,'err) kont
  | poplist of ('cvalue list -> 'cvalue) * ('atok,'bnt,'cvalue,'err) kont
  | listsym of ('atok,'bnt,'cvalue,'err) pegsym *
               ('cvalue list -> 'cvalue) *
               ('atok,'bnt,'cvalue,'err) kont
  | done
  | failed

fun poplist_aux acc (SOME h::t) = poplist_aux (h::acc) t
  | poplist_aux acc (NONE::t) = (acc,t)
  | poplist_aux acc [] = (acc,[]) (* should never happen *)

fun poplistval f l =
  let val (values,rest) = poplist_aux [] l
  in SOME (f values) :: rest end

datatype ('atok,'bnt,'cvalue,'err) evalcase =
    EV of ('atok,'bnt,'cvalue,'err) pegsym *
          ('atok * locs) list *
          'cvalue option list *
          (locs * 'err) option *
          (locs * 'err) list *
          ('atok,'bnt,'cvalue,'err) kont *
          ('atok,'bnt,'cvalue,'err) kont
  | AP of ('atok,'bnt,'cvalue,'err) kont *
          ('atok * locs) list *
          'cvalue option list *
          (locs * 'err) option *
          (locs * 'err) list
  | Result of (('atok * locs) list, 'cvalue, 'err) pegresult
  | Looped

fun OME eo1 eo2 = optmax MAXerr eo1 eo2

fun FLOOKUP rules n =
  case List.find (fn (m,_) => m = n) rules of
    NONE => NONE
  | SOME (_,e) => SOME e

(* one step of the loop in the HOL version of coreloop *)
fun coreloop_step (G : (''atok,''bnt,'cvalue,'err) peg) s =
  case s of
    EV (empty v,i,r,eo,errs,k,fk) => AP (k,i,SOME v::r,eo,errs)
  | EV (any tf,i,r,eo,errs,k,fk) =>
      (case i of
         [] => let val err = (EOF, #anyEOF G)
               in AP (fk,i,r,OME eo (SOME err),err::errs) end
       | h::t => AP (k,t,SOME (tf h)::r,eo,errs))
  | EV (tok (P,tf2),i,r,eo,errs,k,fk) =>
      (case i of
         [] => let val err = (EOF, #tokEOF G)
               in AP (fk,i,r,OME eo (SOME err),err::errs) end
       | h::t => if P (#1 h) then
                   AP (k,t,SOME (tf2 h)::r,eo,errs)
                 else let val err = (sloc i, #tokFALSE G)
                      in AP (fk,i,r,OME eo (SOME err),err::errs) end)
  | EV (nt (n,tf3),i,r,eo,errs,k,fk) =>
      (case FLOOKUP (#rules G) n of
         SOME e => EV (e,i,r,eo,errs,appf1 (tf3,k),fk)
       | NONE => Looped)
  | EV (seq (e1,e2,f),i,r,eo,errs,k,fk) =>
      EV (e1,i,r,eo,errs,
          restoreEO (eo,
           ksym (e2,
            appf2 (f,k),
            cmpEO (eo, returnTo (i,r,fk)))),
          fk)
  | EV (choice (e1,e2,cf),i,r,eo,errs,k,fk) =>
      EV (e1,i,r,eo,errs,
          appf1 (cf o INL,k),
          returnTo (i,r,
           ksym (e2,
            dropErr (appf1 (cf o INR,k)),
            cmpErrs fk)))
  | EV (rpt (e,lf),i,r,eo,errs,k,fk) =>
      EV (e,i,NONE::r,eo,errs,
          restoreEO (eo, listsym (e,lf,k)),
          poplist (lf,k))
  | EV (not (e,v),i,r,eo,errs,k,fk) =>
      EV (e,i,r,eo,errs,
          restoreEO (eo,
            returnTo (i,r,addErr (sloc i,#notFAIL G,fk))),
          restoreEO (eo, returnTo (i,SOME v::r,dropErr k)))
  | EV (error err,i,r,eo,errs,k,fk) =>
      let val err = (sloc i,err)
      in AP (fk,i,r,OME eo (SOME err),err::errs) end
  | AP (done,i,[],_,_) => Looped
  | AP (done,i,NONE::t,_,_) => Looped
  | AP (done,i,SOME rv::_,eo,_) => Result (Success (i,rv,eo))
  | AP (failed,i,r,_,[]) => Looped
  | AP (failed,i,r,_,(l,e)::_) => Result (Failure (l,e))
  | AP (dropErr _,i,r,_,[]) => Looped
  | AP (dropErr k,i,r,eo,_::t) => AP (k,i,r,eo,t)
  | AP (addErr (l,e,k),i,r,eo,errs) =>
      AP (k,i,r,OME eo (SOME (l,e)),(l,e)::errs)
  | AP (cmpErrs k,i,r,_,[]) => Looped
  | AP (cmpErrs k,i,r,_,[_]) => Looped
  | AP (cmpErrs k,i,r,eo,(l2,er2)::(l1,er1)::rest) =>
      AP (k,i,r,eo,
          (if locsle l1 l2 then (l2,er2) else (l1,er1)) :: rest)
  | AP (cmpEO (eo1,k),i,r,eo2,[]) => Looped
  | AP (cmpEO (eo1,k),i,r,eo2,(l,err)::rest) =>
      AP (k,i,r,OME eo1 (SOME (l,err)),(l,err)::rest)
  | AP (ksym (e,k,fk),i,r,eo,errs) => EV (e,i,r,eo,errs,k,fk)
  | AP (appf1 (f1,k),i,SOME v::r,eo,errs) =>
      AP (k,i,SOME (f1 v)::r,eo,errs)
  | AP (appf1 _,_,_,_,_) => Looped
  | AP (appf2 (f2,k),i,SOME v1::SOME v2::r,eo,errs) =>
      AP (k,i,SOME (f2 v2 v1)::r,eo,errs)
  | AP (appf2 _,_,_,_,_) => Looped
  | AP (returnTo (i,r,k),i',r',eo,errs) => AP (k,i,r,eo,errs)
  | AP (restoreEO (eo,k),i,r,eo',errs) => AP (k,i,r,eo,errs)
  | AP (listsym (e,f,k),i,r,eo,errs) =>
      EV (e,i,r,eo,errs,restoreEO (eo, listsym (e,f,k)),poplist (f,k))
  | AP (poplist (f,k),i,r,eo,[]) => Looped
  | AP (poplist (f,k),i,r,eo,e::errs) =>
      AP (k,i,poplistval f r,eo,errs)
  | Result r => Result r
  | Looped => Looped

(* stops at Looped, which is where the HOL version loops forever *)
fun coreloop G s =
  case s of
    Result _ => s
  | Looped => s
  | _ => coreloop G (coreloop_step G s)

fun peg_exec G e i r eo errs k fk = coreloop G (EV (e,i,r,eo,errs,k,fk))

end
