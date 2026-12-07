# A seven-vertex box in the published tetrahedron certificate

Let p be the tetrahedron Turán density. The published stationary flag-algebra certificate gives a distribution on induced seven-vertex classes for which p is at most the mean certified column value. Each column is at most U/D, where U = 179920412317534044 and D = 322560000000000000.

Let t(a,b,c) be the probability that independent uniform vertices sampled with replacement in three parts of the indicated sizes span every transversal triple. Set the adjacency indicator to zero on triples with repeated entries. Conditional on all vertices outside one part, let q be the conditional single-vertex completion probability. Then t(a,b,c) = E[q^a] ≥ (E[q])^a = t(1,b,c)^a. Apply the same argument in each part to obtain t(3,2,2) ≥ t(1,1,1)^12. The collision probability for seven independently sampled vertices is at most 21/n. Along a convergent sequence with limiting density p the probability of the marked, injective box is therefore at least p^12. This applies to the realizable stationary maximizer of the published argument.

For a fixed partition A,B,C of sizes 3,2,2 the twelve transversal triples are present. For any pair in one part, its neighbours in the other two parts cannot meet both. Two such neighbours would make a tetrahedron. The triple A is the remaining binary choice. The 83,006 candidates yield 67,724 valid completions and 2,746 orbits under the 48 permutations preserving the partition. A second search branches on the 23 free triples and tests tetrahedra directly. The replay compares the complete sets of labelled masks.

For an unlabelled class H let b(H) be the number of its 105 choices of partition that support a box. The equal-sized parts are interchangeable. The normalized probability for a fixed partition is b(H)/105. The only positive multiplicities are 1, 2, 3, 4, and 10. Evaluating the released Gram factors on each marked representative gives the minimum of 105 (U − columnNumerator(H)) / (D b(H)) as exactly 3018212961/2560000000000000. The minimum occurs at marked masks 7465237912 and 16055156120. Classes with b(H)=0 satisfy the released column bound. Taking the weighted mean proves

    p + (3018212961/2560000000000000) p^12 ≤ 14993367693127837/26880000000000000.

The left side is strictly increasing on [0,1]. Exact integer evaluation at consecutive rationals with denominator 10^32 gives

    p < 0.55778897560944118695226448578037.

The difference from the published rational exceeds 1.0694 × 10^−9. The conjectured value is 5/9. The proof uses the published stationary certificate and the accompanying exhaustive integer calculation. A kernel-only port of its external dependencies to the upstream toolchain remains pending.

## Replay

With the published release checked out, run `node verify.cjs /path/to/certificate/K4_turan_order7_certificate.json`. The verifier checks the SHA256 first, tests every original and five-root component against six published examples, prices all 2,746 representatives and their relabellings, compares every saved numerator, recomputes the optimized rational coefficient, and isolates the algebraic root. Triple bits follow lexicographic order on 0,...,6. All Gram products and column sums use BigInt.

Published preprint: https://arxiv.org/abs/2609.27495

Exact release: https://github.com/taeyool/tetrahedron-turan/tree/28b83b6f215cb886d2abdc89b33fdae3f17a7e3f
