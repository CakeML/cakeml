This directory builds the HOL heap that the translations of the compiler in
the parent directory use.

[bootstrap_heap.sml](bootstrap_heap.sml):
Loads the theories and libraries from outside this directory that the
translations in this directory use. The HOL heap of this directory,
bootstrap-heap, is built from it, so that the theories here do not each
have to load these when they start.
