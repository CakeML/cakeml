# Pruning printed contexts

The printer calls `prune_context ctxt (Sequent h c)` on a sequent with
hypotheses `h` and conclusion `c`. Its result is used only for encoding
the event. The kernel continues to use the full context.

The main theorem is [`prune_context_sound`](../../prover/candle_kernel_funsScript.sml).

```
ctxt extends init_ctxt ∧ (thyof ctxt,h) |- c ⇒
prune_context ctxt (Sequent h c) extends init_ctxt ∧
(thyof (prune_context ctxt (Sequent h c)),h) |- c
```

This gives precisely the context witness required by
[`ok_event`](../../prover/candle_kernel_valsScript.sml).

## What survives

[`prune`](holPruneScript.sml) scans updates from newest to oldest. It
starts with the names in the whole sequent and the initial signature.
It keeps every axiom and every update introducing a required name, adding
the names used by each such update to the requirements. Freshness ensures
that these names are supplied further down the list. Constants and type
operators have separate namespaces. A subtype and its two conversions
stay together, as do the constants of a simultaneous specification.

`prune_minimal` shows that the result is a sublist of every
dependency-closed `slice` for the same requirements, and `slice_axioms`
that it keeps the list of axioms, including its order.

[`shrink_context`](holPruneContextScript.sml) returns the pruned context if
either of the following tests succeeds.

* All removed updates are declarations or constant specifications
  (`simple_drop`). This works with arbitrary axioms.
* `good_axioms` holds and the choice basis is retained (`may_drop`). This
  allows removal of subtype definitions too. The basis consists of the
  definitions of truth, conjunction, implication and universal
  quantification, the declaration of choice, and the universally closed
  eta and choice axioms used by HOL Light. It must precede the first
  subtype. Other axioms must be ground, and each constant specification
  must have the single defining equation form `ConstDef`.

If neither test succeeds, `shrink_context` returns `NONE` and
`prune_context` falls back to the original context.
[`holLightPrune`](holLightPruneScript.sml) checks the tests on the recorded
42-update HOL Light session. Printing truth keeps 17 updates. Using `one`
in a hypothesis adds the singleton type and its constant. Using the pair
constructor adds `mk_pair`, the product type and the constructor.

## Consistency of a printed context

In a legal context, pruning removes neither the axioms nor the updates that
they depend on. So a legal context recognised by `fhol_light_ctxt` or
`hol_light_ctxt` is still recognised after pruning, whether or not one of
the tests above succeeds (`prune_fhol_light_ctxt`, `prune_hol_light_ctxt`).
A reader can therefore decode the printed context, evaluate
`fhol_light_ctxt` or `hol_light_ctxt` on it, and apply the matching
consistency theorem from
[`holLightConsistency`](../semantics/holLightConsistencyScript.sml). The
[semantics README](../semantics/README.md) explains which one applies.

For example, no axiom depends on disjunction. The 17 updates printed with
truth omit it and are recognised, as are the 18 printed when a hypothesis
mentions it (`measured_recognition`).

## Why a proof can lose definitions

An intermediate proof step can mention a removed symbol. Also, a
`TypeDefn` records a predicate but omits the witness used to establish
inhabitation, so a retained type definition can depend on an invisible
witness. Hence [`conservative`](holPruneScript.sml) transfers both
derivable sequents and the existence of such witnesses.

1. [`holPruneModel`](holPruneModelScript.sml) represents derivability
   through the original inference relation using de Bruijn terms. This
   handles alpha conversion when translating types identifies formerly
   distinct variables. `proves_transport` transports derivations along a
   syntactic model by induction over the kernel rules.
2. [`holPruneInterpret`](holPruneInterpretScript.sml) builds such models
   from representations of types and constants, one update at a time. A
   representation is a carrier type with an optional idempotent
   projection, which `arrow` extends to functions by projecting their
   arguments and results.
3. When no subtype is removed, [`holPruneSimple`](holPruneSimpleScript.sml)
   interprets retained symbols literally, a removed constant specification
   by its witnesses, and removed declarations by placeholders
   (`simple_conservative`).
4. A removed subtype is represented by its parent type and a projection.
   In [`holPruneChoice`](holPruneChoiceScript.sml), choice selects a value
   satisfying the predicate and fixes any value already in the subtype
   (`sub_rep_ok`).
5. A retained polymorphic definition can still be instantiated at a
   removed type in a proof. [`holPruneSound`](holPruneSoundScript.sml)
   uses the literal symbol at plain arguments and interprets the
   definition at projected ones (`mixed_types`, `mixed_constants`). It
   then proves the translated eta and choice axioms. The ground
   restriction on the other axioms matters because a polymorphic axiom
   can acquire new instances at a subtype. `basis_conservative` assembles
   the interpretation by induction over retained and removed updates.
6. A retained update must be legal in the smaller context at the point
   where it is added, so conservativity is needed for every earlier
   context too (`safe_drops`). `good_axioms_safe` uses the first argument
   for contexts without subtypes, which includes those before the choice
   basis has been installed, and the second argument otherwise.
   `protected_prune` then shows that the pruned context is built legally.
