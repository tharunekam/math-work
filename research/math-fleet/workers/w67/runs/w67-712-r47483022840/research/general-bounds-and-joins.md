# Complete-hypergraph Turán density

For every 2 ≤ r ≤ k, the registered density exists and satisfies

    1 - ((r-1)/(k-1))^(r-1) ≤ d(k,r) ≤ 1 - 1/binom(k-1,r-1).

The left inequality is Sidorenko's cyclic-colour construction. The right inequality follows from de Caen's count of extensions of nested cliques. The complete statements, including the denominator-free integral upper bound at every n ≥ k, passed Lean 4.33.1. The checker receipt in verification/de-caen-bound-kernel.json records the commands, outputs and axiom footprints. Neither inequality identifies the full answer requested in Erdős 712.

The next question is the actual limiting coefficient as k grows at fixed r. BalancedJoin.finite has passed the kernel: build b equal classes containing copies of a maximizing family and admit every mixed edge. The remaining limit, range and propagation modules in this checkpoint await whole-chain audits. They do not posit an exact numerical coefficient.

For the separate tetrahedron calculation, C(14,3,3,4) has a published 144-block construction. A native degree-constrained search excludes extension of each of 108 explicit thirteen-vertex extremizers to a 221-edge family. Neither completeness of the 108 types nor the order-fourteen extremal equality has been established.
