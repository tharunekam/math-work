# Exact degree in full product-ring matching lifts

For every finite field F of order n, the largest attainable minimum class degree in a quadrilateral-free full multiplication-table lift over the coordinatewise ring F₂ × F is n+1. The upper bound allows any class labelling and any class relation. The witness uses all 2n labels once and is a loopless symmetric, (n+1)-regular graph on 4n² vertices. Its class graph is formed from two disjoint n-cliques with two perfect matchings between them.

FieldProductMaximum.regular gives an actual bijection between Fin (n+1) and each vertex neighborhood. FieldProductMaximum.maximum identifies the exact maximal minimum class degree, including the fields of order two and three. PrimeProductMaximum.infinitely_many proves attainment in actual nonfield rings at unbounded orders 2p for prime p. PrimeProductMaximum.order_four and .order_six give the two smallest orders.

The proofs use a finite numbering of the field, coordinatewise product operations, the nonzero-unit axiom defining a field, and only Lean core. The conclusions concern this named family of matching lifts. They do not determine the global regular degree over all C₄-free graphs.

Running python reproduce.py with Lean 4.33.1 rebuilds the 21 SHA-locked Lean modules in an empty directory. The fresh import verified all 59 declarations with only propext, Classical.choice, and Quot.sound in their axiom closures. The complete compiler output and per-object hashes are in clean-receipt.json.
