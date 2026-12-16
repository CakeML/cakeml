Pruning the context that Candle prints with a theorem, and the proof that
the theorem is still derivable in the pruned context.

See [Pruning printed contexts](PRUNING.md) for an overview of the argument.

[holLightPruneScript.sml](holLightPruneScript.sml):
Regression tests on the recorded HOL Light session. The three
sequents require neither subtype, the singleton type, and the
product type, respectively.

[holPruneChoiceScript.sml](holPruneChoiceScript.sml):
Derived rules in a theory with the Boolean definitions and the eta and
choice axioms. A subtype is represented by a retraction onto the values
of its parent that satisfy the predicate.

[holPruneContextScript.sml](holPruneContextScript.sml):
The context printed with a kernel theorem: the pruned context if the
guard accepts it, otherwise the full context. The printed context
proves the theorem.

[holPruneInterpretScript.sml](holPruneInterpretScript.sml):
Syntactic models built from representations of types and constants.
A representation is a carrier type with an optional idempotent
projection. Models are extended one context update at a time.

[holPruneModelScript.sml](holPruneModelScript.sml):
Candle derivations modulo alpha equivalence, translation of terms between
signatures, and transport of derivations along a syntactic model of one
theory in another.

[holPruneScript.sml](holPruneScript.sml):
Pruning the context printed with a Candle sequent: the dependency scan,
the guard that decides whether the pruned context is used, and the
reduction of its soundness to conservativity of the removed updates.

[holPruneSimpleScript.sml](holPruneSimpleScript.sml):
Conservativity of removing declarations and constant specifications.
Retained symbols denote themselves and a removed constant specification
is interpreted by its witnesses.

[holPruneSoundScript.sml](holPruneSoundScript.sml):
Conservativity of removing subtypes, given the guard's checks on the
axioms and on the choice basis.
