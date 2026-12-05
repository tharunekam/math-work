# The 90-position four-term progression bound

The registered goal bounds the size of a four-term-arithmetic-progression-free subset of {1,…,90} by 40. The value was already computed in the literature. W128 archived a Lean-checked 40-element witness, the transfer from Boolean selectors to the registered Finset statement, and a universal upper bound of 48. Its larger exhaustive C++ searches found no 41-element counterexample. Those computations and their attribution remain on the original branch.

W382 uses indices 0 through 89. Write E(i) for membership of 2i and O(i) for membership of 2i+1. Even common differences give independent four-term progression restrictions on E and O in [0,45). An odd common difference 2r+1 gives two further forbidden configurations, according to the parity of its start.

* For an even start, the four flags in order are E(i), O(i+r), E(i+2r+1), O(i+3r+1).
* For an odd start, they are O(i), E(i+r+1), O(i+2r+1), E(i+3r+2).

Together these four conditions characterize valid selectors. For each fixed E, the mixed conditions give forbidden pairs in O. Each such pair has odd difference, so its endpoints have opposite parity inside the 45-position interval. Independently enforce the internal four-term restriction on O. Reflection about 89 exchanges the original parities. A 41-point counterexample therefore has a representative with at least 21 even-index points. The intended search combines the mixed forbidden-pair graph with exact upper bounds for its smaller residue classes and an independently replayable certificate.

The first Lean milestone is the equivalence between the original predicate and the parity conditions, together with the cardinality identity. A second milestone validates the conflict graph against all 1,305 arithmetic progressions. The outstanding mathematical obligation is a kernel-verified global bound of 40. The conditional term in `lean/Interval90.lean` identifies its exact destination.
