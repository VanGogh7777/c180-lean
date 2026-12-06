# Reference count and injectivity from supplied projected Bloch data

This formalization proves a projected-data injectivity result related to Theorem 1 of Mark Gladden’s
*Finite reference designs for inverse Bloch spectroscopy*, C180 Pass B2.

For a finite set of nonzero lattice representatives with no opposite pair in
dimension at least three, Lean proves the existence of references, anchors and
a phase map for the following guarantee. The reference count is twice the
support size plus twice its maximum multiplicity on one unoriented line. Each
target has two distinct anchors, and the observed spans are proper. For the
same reference bank, anchors, phase map and real metric array, equal supplied
Haar line powers and equal centered third jets on the row planes and lines
force equality of the complex payloads and strictly positive reference gains.

The manuscript specifies additional line incidence and phase assignments,
including isolation of the three lines in each row plane, distinct reference
lines disjoint from target lines, and fixed phases at an anchor and its
translate. These properties and the explicit gain and payload readout
formulas are outside the compared statement. Theorem 2 treats raw spectral
acquisition, and Theorem 3 treats edited-prefix stability.

The source and included manuscript use Apache-2.0. Mark Gladden designed
and directed the research. AI systems wrote and checked the Lean proof.
