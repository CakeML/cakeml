CP semantics and encoders

[array](array):
CakeML frontend for the CP encoder.

[cpScript.sml](cpScript.sml):
Definition of CP problem syntax and semantics

[cp_encScript.sml](cp_encScript.sml):
The end-to-end encoder from CP to PB

[cp_parseScript.sml](cp_parseScript.sml):
A parser for CP problems based on sexpressions

[cp_to_ilpScript.sml](cp_to_ilpScript.sml):
Formalization of the CP to ILP phase (shared infrastructure)

[cp_to_ilp_allScript.sml](cp_to_ilp_allScript.sml):
Formalization of the CP to ILP phase (all together)

[cp_to_ilp_arrayScript.sml](cp_to_ilp_arrayScript.sml):
Formalization of the CP to ILP phase (array constraints)

[cp_to_ilp_channelingScript.sml](cp_to_ilp_channelingScript.sml):
Formalization of the CP to ILP phase (channeling constraints)

[cp_to_ilp_countingScript.sml](cp_to_ilp_countingScript.sml):
Formalization of the CP to ILP phase (counting constraints)

[cp_to_ilp_extensionalScript.sml](cp_to_ilp_extensionalScript.sml):
Formalization of the CP to ILP phase (extensional constraints)

[cp_to_ilp_graphScript.sml](cp_to_ilp_graphScript.sml):
Formalization of the CP to ILP phase (graph constraints)

[cp_to_ilp_lexicographicalScript.sml](cp_to_ilp_lexicographicalScript.sml):
Formalization of the CP to ILP phase (lexicographical constraints)

[cp_to_ilp_linearScript.sml](cp_to_ilp_linearScript.sml):
Formalization of the CP to ILP phase (linear constraints)

[cp_to_ilp_logicalScript.sml](cp_to_ilp_logicalScript.sml):
Formalization of the CP to ILP phase (logical constraints)

[cp_to_ilp_miscScript.sml](cp_to_ilp_miscScript.sml):
Formalization of the CP to ILP phase (misc constraints)

[cp_to_ilp_primScript.sml](cp_to_ilp_primScript.sml):
Formalization of the CP to ILP phase (prim constraints)

[cp_to_ilp_schedulingScript.sml](cp_to_ilp_schedulingScript.sml):
Formalization of the CP to ILP phase (scheduling constraints)

[cp_to_ilp_sortingScript.sml](cp_to_ilp_sortingScript.sml):
Formalization of the CP to ILP phase (sorting constraints)

[ilpScript.sml](ilpScript.sml):
An ILP-style language designed as an intermediate layer for CP encodings

[ilp_to_pbScript.sml](ilp_to_pbScript.sml):
Formalization of the ILP to PB phase

[int_bitwiseExtraScript.sml](int_bitwiseExtraScript.sml):
Reusable lemmas and definitions about representing natural numbers and
integers as (little-endian) bit lists: round-trip, zero-padding, two's
complement bit-width. Shared infrastructure for the CP encodings, and a
candidate for upstreaming into int_bitwiseTheory.
