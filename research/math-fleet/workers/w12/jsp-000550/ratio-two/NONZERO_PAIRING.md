# A nonzero Cassels–Tate pairing on the coefficient-two twist-seven curve

Let N have matching component 13860996 and projected-unit component 512171. Let B and C denote matching masks 8404992 and 10649644. Their sum B+C has mask 2277420. Three exact computations give

    CT(B+C,N) = CT(C,N) = 1/2 in Q/Z.

The earlier first-pairing packet proves CT(B,N)=0. All these statements hold without assuming GRH or finiteness of the Tate–Shafarevich group.

| First covering | Its matching mask | Known global class added to its named original | Good finite product | Finite product at S | Real product | Total |
|---|---:|---:|---:|---:|---:|---:|
| Original B+C | 2277420 | 0 | −1 | −1 | −1 | −1 |
| Translated B+C | 11248096 | 9003468 | +1 | −1 | +1 | −1 |
| Translated C | 12894384 | 6701212 | +1 | +1 | −1 | −1 |

The global controls come from true-local/controls.txt and the matching cosets in matching-pairing/cosets.json. The two translated curves come from matching-points/alternate-covers/models.json. For each, the exact field element stored in the route file proves that its linear cubic invariant equals the stated matching representative times a square in the degree-45 marked cubic algebra. Their matching masks differ from their respective original masks by the stated global controls. Such translates have the same Cassels–Tate pairing.

Each route uses three binary quartics in Fisher's Theorem 3.1. The first is the named original or translated curve. The second is N from the earlier FIRST_COVERS packet. The third is the sum of the first two. For the sum the input supplies a nonzero point on its original descent ternary and a matching-field square divisor. The verifier reconstructs the covering, checks its polynomial elliptic-map identity and computes the exact marked square multiplier. The three sum-ternary points were discovered by different diagonalizations and independently checked on the original forms. The norms of the radicand and target in the two alternative quadratic norm calculations were 486 and −71046, and 18 and 9, respectively. A further diagonalization with radicand norm −54 gave the direct route. The original-conic identities suffice for verification.

For the translated routes the supplied GL₂ matrices give good first-quartic models outside S. Every matrix entry uses a positive denominator and 15 numerator coordinates in the pair field's integral basis. The cubic multiplier of each translated first model uses the same encoding in the 45-dimensional marked-field integral basis before the specified absolute-to-relative embedding. The relative powers and the originally verified torsion root are fixed by matching-pairing/verified/setup.gp. The verifier checks the precise covariant change, the common invariants, the exact product square of the three linear cubic invariants and the coefficient defining Fisher's quadratic γ.

The good-prime calculation uses the proof in the adjacent first-pairing packet. In every route the prime-to-S ideal supported away from disc(γ) has square Smith invariants. The rank-one part has a 1,363-digit cyclic quotient. Its residue and the full complementary Smith invariants are included separately for each route. The change in its sign between the direct and translated presentations is compensated by the finite-S and real products.

Every route includes explicit projective first-quartic parameters at all 22 finite primes above 2,3,5,7,509. Each finite row specifies the rational prime, its one-based index in idealprimedec(pairnf,p), and the two parameter coordinates in the pair field's PARI integral basis. The replay proves each first-quartic value is a nonzero local square and γ is nonzero. At the dyadic places it also proves that the second leading coefficient is a square, and at the odd places it checks the Hilbert sign against its valuation and residue formula. The signed sums use explicit rational parameters at all three real places. Every route's finite witness flag is one for every prime.

On the known eight-dimensional Selmer subspace the pairing has rank exactly two. Its radical is the span of the five known rational controls together with B. Indeed all five controls pair trivially, the seven-dimensional matching summand is isotropic, B pairs trivially with N, and C pairs nontrivially with N. The rank of the full elliptic curve satisfies 5 ≤ rank ≤ 6+c if the full Selmer dimension is 8+c as in the separate class-group computation. When c=0 the only possible sixth direction modulo the control span is B. The separate analytic certificate proves c=0 under its stated quadratic Hecke GRH. The pairing and the failure of C, B+C and N to be global elliptic classes are unconditional. The disjoint interval question remains open.

Use PARI/GP 2.17.2 and run replay.py with --gp /path/to/gp and --mask equal to 2277420, 11248096 or 12894384. Compare each output with the correspondingly named result JSON.
