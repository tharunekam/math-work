# Mixed-direction odd quartets in the five-path cap

The four-bridge physical graph needs four more forward than reverse crossings, where forward means from an offset of parity C to the other parity. This search permits any collection of neutral odd-midpoint four-arc rows with either or both directions. The previous model admitted one forward quartet. The even-midpoint families, frozen fixed-chain contraction and final physical/48-base checker are preserved.

## Local and global flux

At odd doubled midpoint S, all signed spans d=b−a=S−2a are odd. Modulo four, d⁻¹=d. If F equals the number of forward arcs less the number of reverse arcs, summing the zero reciprocal charges yields (S−2C)F≡0 modulo four. The prefactor is odd, so four divides F. Modulo two, every term is one, hence a neutral row of any odd cardinality is impossible. A four-arc row has flux −4, zero or +4. Distinct absolute spans exclude opposite orientations of the same arc pair, which would be a two-cycle. A cyclic selection of longer chains is excluded separately.

Summing fluxes over all residual selected arcs gives exactly the number of outgoing free slots of parity C minus the number of incoming free slots of that parity. The fixed four-bridge frontier gives 4 for every admitted fixed problem. The exporter checks this equality directly. Therefore endpoint exact cover forces total flux 4 with no additional row-count constraint. For row counts n₊,n₀,n₋ the identity is n₊−n₋=1. A balanced quartet can be added to a forward quartet to give eight crossings. A reverse quartet requires at least two forward quartets and gives at least twelve crossings.

The minimum possible maximum unsigned span of a flux-zero quartet is 35. Its unique signed identity up to reversal at this height is 1/7−1/15−1/21−1/35=0. Exactly two signed spans are 1 modulo four and two are 3 modulo four. Four is also its minimum possible number of terms, since neutral odd-length rows are impossible and a two-term identity would use a forbidden opposite pair.

Here is a short proof of the height minimum. Let eⱼ∈{−1,0,1} describe signed odd spans of size at most 35. Multiplying by the common odd denominator and reducing at maximal prime powers removes 27, 25, and all primes at least 13 except possible multiples. Each prime at least 13 is itself the only odd multiple in range, so all such terms vanish. The two possible 11-multiples, 11 and 33, give 3e₁₁+e₃₃≡0 modulo 11 and both vanish. After 27 is removed, 9 is the only multiple of 9, so it too vanishes. The remaining possibilities are 1,3,5,7,15,21,35. The sum of all six reciprocals below one is less than one, so e₁=0. Modulo seven the cleared equation gives 3e₇+e₂₁+2e₃₅=0 as an integer, since its magnitude is at most 6. Thus e₂₁=e₃₅=−e₇. The remaining equation is 5e₃+3e₅+e₁₅+e₇=0. With e₇=0, all coefficients vanish. With e₇≠0, the terms 7,21,35 are all occupied. A fourth and final term must be 15 with e₁₅=−e₇, proving uniqueness. The same equations also yield the six-term flux-zero identity with spans (3,−5,−7,−15,21,35), which is not included in the quartet library. It contains neither orientation of the unique quartet and hence is indecomposable.

## Enumeration and exact cover

The new generator starts with the full directed residual graph, including forward and reverse arcs. It applies the existing per-pole modular-support propagation to that graph, retaining both alternatives for each undirected span. Each actual neutral quartet supplies its own zero-residue witness at every modulus, so its arcs cannot be removed by those tests. For each odd S the first enumerator matches a pair of integerized signed reciprocals with its negative pair. Ordered indices i<j<k<l yield each four-edge set once. Candidates with repeated absolute spans or closed/branching fixed-chain components are discarded, and every accepted sum is checked with exact rational arithmetic.

A second enumerator works from raw, unpropagated physical slots. It chooses the three smallest absolute odd denominators, tries normalized signed orientations, and recovers the required fourth reciprocal exactly. For each admissible identity and its reversal it tries every shifted midpoint, then traverses the contracted graph directly to exclude cycles. Its accepted sets agree exactly with the serialized solver packets.

| Original core with s=0,z=10 | Flux −4 | Flux 0 | Flux +4 | All odd quartets | All rows | Endpoint columns |
|---:|---:|---:|---:|---:|---:|---:|
| C=90 | 43 | 120 | 67 | 230 | 3454 | 144 |
| C=110 | 124 | 264 | 157 | 545 | 7987 | 184 |

All previous row IDs remain an initial segment, including the forward quartets. Their native serialization changes because the dedicated quartet column has been removed. Every row now covers exactly its outgoing and incoming endpoint columns. The rollback disjoint-set rejects a new arc when it closes a cycle, including one completed within the new row itself. Consequently a complete selected forest covers the five terminal paths at any compatible physical routing. A positive result independently checks every row midpoint, reciprocal sum, shore degree, and the selected total flux before calling the established physical-cap and eligible 48-base replay.

Tiny known-positive native controls exercise eight crossings (one forward and one balanced quartet) and twelve (two forward and one reverse quartet). These controls demonstrate the new crossing counts in synthetic directed five-path graphs. The C90 and C110 physical instances were built and decoded without a cap search.

Run `python cap-search/row-dlx/check_mixed_odd.py` for the two packet cross-checks and both synthetic native controls. Use `python cap-search/row-dlx/mixed_odd.py C s z --build-only --out PREFIX` to construct a packet. A search can omit the build-only flag. All restrictions on even tiles and odd arity remain in force; any reported exhaustion applies only to this recorded finite catalogue.
