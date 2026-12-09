# Erasure-signature separation and remaining matching obstruction

Keep the assumptions of REFLECTION-MATCHING.md except allow any target point in the fixed type to have its complementary split factor present at any of the target-only primes T (the selected factor is still always present). The pin has nonzero norm modulo every p in T. Set L=product(T). For each target quarter-turn orbit define its signature E subset T to be those primes at which both Gaussian factors divide it.

**Actual separation.** The pinned palettes of different erasure signatures are disjoint, not merely different upper envelopes. At a prime p in the symmetric difference, a fully erased target b has |a-J^i b|² congruent N(a) mod p for all i, while the single-oriented target c gives a nonzero subtraction from N(a) for every i. Thus no equality is possible. Consequently the total pinned palette size for this target type is the sum of its signature-wise palette sizes.

**Matching away from the fully erased signature.** For each E strictly contained in T, there is a nonempty strict-prime set T minus E, so the reflection-matching theorem applies. Every orbit has four distinct labels; every multi-overlap pair shares exactly two; each orbit has at most one such partner in its own signature. Therefore for t_E orbits and K_E distinct attained pinned labels in this signature,

    K_E (K_E-1) >= 12 t_E - 2 floor(t_E/2) >= 11 t_E.

Indeed each four-element palette contributes six unordered pairs, each matching edge identifies exactly one such pair, and no unordered pair belongs to three palettes. Summing the square-root bounds over signatures is legitimate by actual separation. This is a restricted lower bound, not the balanced root.

**Radius capacity with both erasures and shared factors.** At each strict prime the reflection side fixes a unique target residue, and at each erased prime that residue is zero. CRT thus fixes a single vector residue mod the FULL product L per side and signature, even if only one prime is strict. Intersect with the shared ideal g Z[i] of norm S coprime to L and use the disk argument in REFLECTION-MATCHING.md. The eligible incident orbits in each proper signature are at most (1+2R/(L sqrt(S)))². The all-erased signature consists of points in L g Z[i]; its number of orbits is at most one quarter of the same disk bound, because the disk contains all four rotations and the origin is excluded. No matching conclusion is claimed for this last signature.

Therefore target-side partial erasure does not remove the matching obstruction within a type. To obtain an orbit with several multi-overlap neighbors within that type, it is necessary for the target to be fully erased at ALL pin-exclusive-to-target primes in T, or to leave the common selected-orientation model. Widespread partial erasures also split actual label palettes across signatures, an additional obstacle. The result does not control overlaps between different target types or single-label multiplicities within one signature.

## Exact arithmetic review
A separate replay of the generation 95 balanced masks uses expanded dot products, signature separation, exact quotient residue coordinates in the shared Gaussian ideal, and the integer upper bound (1+floor(2 ceil(sqrt(ceil(R²/S)))/L))² for each side-orbit capacity. It checks the full-erased bound separately. This is same-worker independent arithmetic replay, not external review or Lean verification. The replay counts include repeated controls and repeated caps.
