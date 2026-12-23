(*
  The BVL intermediate language. This language is a simple first-order
  functional language without closures.

  BVL = bytecode-value language

   All operations that are uninteresting from a control-flow
   and binding perspective are lumped together in closLang$op.

   There are only a handful of "interesting" operations.

   BVL uses De Bruijn indices so there is no need for a variable name
   in the let-expression.

   The optional number in the call expression below is the label to
   which the call will target. If that component is NONE, then the
   target address is read from the end of the argument list, i.e. in
   case of NONE, the last exp in the argument list must evaluate
   to a CodePtr. This first number in the Call expression is how
   many additional ticks the Call should do.
*)
Theory bvl
Ancestors
  closLang (* for op *)
Libs
  preamble

Datatype:
  exp = Var num
      | If exp exp exp
      | Let (exp list) exp
      | Raise exp
      | Handle exp exp
      | Tick exp
      | Call num (num option) (exp list)
      | Force num (* loc to call for evaluation of unevaluated thunk *)
              num (* var holding thunk *)
      | Op closLang$op (exp list)
      | Join num exp exp (* number of arguments, join point, body *)
      | Exit num (exp list) (* index of the enclosing Join, arguments *)
End

Definition Bool_def:
  Bool b = Op (BlockOp (Cons (bool_to_tag b))) []
End

Definition mk_tick_def:
  mk_tick n e = FUNPOW Tick n e : bvl$exp
End

Overload mk_unit = “bvl$Op (BlockOp (Cons 0)) []”

Overload mk_elem_at = “λb i. bvl$Op (BlockOp (ElemAt i)) [b]”;
