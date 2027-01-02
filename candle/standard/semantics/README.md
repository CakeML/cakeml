Semantics, soundness, and consistency for the HOL inference system.

A context that extends `init_ctxt`, such as one decoded from a theorem that
Candle printed, has a consistent theory if one of the following applies.

- It asserts no axioms: `init_light_consistent`.
- `fhol_light_ctxt` holds of it, so its axioms are among HOL Light's eta and
  choice axioms, and the symbols they rely on have their standard definitions:
  `fhol_light_consistent`.
- `hol_light_ctxt` holds of it, which also allows the infinity axiom:
  `hol_light_consistent`. This one assumes that the set theory has an infinite
  set. If the infinity axiom is not asserted, then
  `hol_light_no_infinity_consistent` applies without that assumption.

Both predicates can be evaluated on a concrete context. They are defined in
[holLightConsistencyScript.sml](holLightConsistencyScript.sml).

[holAxiomsScript.sml](holAxiomsScript.sml):
Prove consistency of each of the axioms. (For the axiom of infinity, this
requires an additional assumption on the set theory.)

[holBoolScript.sml](holBoolScript.sml):
Define semantics for the Boolean operations and show the definitions are
correct.

[holConsistencyScript.sml](holConsistencyScript.sml):
Proves consistency of the inference system: starting from any context with a
model, any context reached by non-axiomatic extensions has both provable and
unprovable sequents. And the base case: the HOL contexts (initial context
with no axioms, with all but infinity axiom, with all three axioms) have
models (under suitable assumptions).

[holExtensionScript.sml](holExtensionScript.sml):
Proves soundness of the context extension rules: any model of a context can
be extended to a model of the context obtained by applying one of the
non-axiomatic context updates.

[holLightConsistencyScript.sml](holLightConsistencyScript.sml):
Consistency of the contexts that HOL Light sessions build.

[holReferenceModelScript.sml](holReferenceModelScript.sml):
Recognises contexts by the axioms they assert and the standard updates
those axioms rely on, in any legal order, and shows that a recognised
context has a model whenever one reference context does.

[holSemanticsExtraScript.sml](holSemanticsExtraScript.sml):
Some lemmas about the semantics.

[holSemanticsScript.sml](holSemanticsScript.sml):
Define semantics for HOL sequents, in particular the notion of entailment
i.e. valid sequents, which are those that satisfied by any model of the
theory context.

[holSoundnessScript.sml](holSoundnessScript.sml):
Proves soundness of the inference system: any provable sequent is valid.
