# The full 43/17 signed rank comparison at arbitrary principal levels

Let n≥2. Let D be the set consisting of 1 and the 41 nontrivial cofactor divisors listed in zero-mask-interpolation-results.json. Define

    L(n) = max{lcm(d,e): d|n, e|n, d∈D, e∈D}.

Whenever n>6471L(n), let X be any zero-entry subset in one actual signed word sphere of G=SL₂(ℤ/n), with its registered four generators. Then its physical bilateral closed neighborhood satisfies

    17 |N(X)| ≥ 43 |X|.

For even n the same conclusion holds for every zero-entry subset contained in one word-parity class, permitting many different word lengths in X. Uniform sufficient numerical cutoffs are n>6,813,963 for **all odd n**, and n>67,091,328 for **all n**. The odd cutoff uses max lcm 1,053 among odd admissible discrepancy orders; the unrestricted maximum is 10,368. At an individual smooth modulus the n-dependent criterion is often much smaller.

At every such level, writing z_j for the number of zero-entry matrices in the actual signed j-sphere gives

    17(g_(j−1)+g_j+g_(j+1)) ≥ 43 z_j.

At the actual diameter D_G, the original terminal step descends whenever z_(D_G)≥34g_(D_G)/43. If the whole terminal sphere has a zero entry, the stronger conclusion is 26g_(D_G)≤17g_(D_G−1). This theorem improves the 21/10 estimate on the same arbitrary-modulus mechanism and the 43/17 estimate for rough-part families. It remains a statement about the zero-entry portion of the actual rank and supplies no estimate for the number of remaining terminal matrices.

## Common rational reduction

Use the primitive frame cofactor lemma and the neighborhood/discrepancy classification in zero-mask-general.md. All near-rational sources have an integral primitive label M from P and discrepancy d∈D dividing n. When n>6471L(n), competing target labels would agree modulo n/lcm(d,e)>6471. The rational three-incidence argument therefore gives the same target over ℚ. A marked action preserves both the signed determinant h of M and the exact order d. Ordinary sources have at most two U incidences and are described by their six-direction type. Their unscaled table weights supply 43 and use capacity at most 17. The rank geometric and modular arguments below always reserve the ordinary arrivals before allocating the remaining capacity to near-rational sources.

For every rational target, maximize its ordinary exterior arrival over each potential actual one- or two-pair subpattern of its rational T incidence pattern, subject to an incoming near-rational zero slot. If the actual target retains more than two incidences, it receives no ordinary arrivals. With this conservative reservation, 163 of 197 absolute primitive determinant strata admit the full rational flow with demand 43 and capacity 17. These flow assignments lift as in zero-mask-general.md independently of the actual discrepancy. The 34 other magnitudes, including 1 and 2, are listed exactly in the recorded rational output.

## Odd principal levels

For d=1, the exact rational signed-rank allocations of zero-mask-actual-ranks.md work on each separate physical scalar sheet. They include the four negative-unit depth cases, the positive integral signed ranks and the mixed scalar centers. On the exact sheet all ordinary reservations specialize identically, even at a smooth level, as established in zero-mask-general.md.

For odd d>1, use the full projective tangent state of C modulo d in the expression g=λM+(n/d)C. Computing the exact retained T incidence pattern determines each ordinary exterior reservation. The 12 possible nontrivial odd orders are 3,5,7,9,11,13,15,21,27,33,39,81. The verifier tests 816 networks (12 orders, 34 magnitudes and two determinant signs). In 814 of these, the unrestricted flow already sends the full amount to every possible corrected source and individually satisfies every target constraint. Those 814 networks fund 9,738,716 source instances and 18,006,885,884 tokens in the common 1849/731 scaling. Their assignments apply to arbitrary subsets of the corresponding states.

The two insufficient unrestricted networks both have d=3 and h=±1. Their 206 normalized correction states each leave 1,892 tokens unfunded. Retain the actual local information in these two cases. Write n=3^a m with gcd(m,3)=1. At every other prime-power component the rational label is coherent, since its discrepancy divides 3. The different coherent scalar sheets remain disjoint under all the marked steps.

If a=1, the remaining coordinate is an actual matrix A∈SL₂(𝔽₃) that is not scalar-proportional to M. The actual target T pairs are exactly the rational ones satisfying the corresponding incidence modulo 3 at A. Only sources having the same zero coordinate in A and M can contribute. For h=1 the direct flow succeeds. For h=−1 use mandatory left/right geodesic predecessors and the actual inversion and D-conjugation symmetry; the 15-node test checks all cases.

If a≥2, coherence modulo 3^(a−1) excludes h=−1. For h=1 the scalar root has a unique signed lift μ²=1 at 3^a. Write A=μ(M+3^(a−1)C) modulo 3^a. Retain the **actual** nonzero matrix C over F₃, with tr(adj(M)C)=0, so states are no longer identified under independent scalar rescaling. A nonzero scalar multiple of M itself cannot be such a correction because 2det(M) is nonzero modulo 3. Ordinary incidence at the target is now determined by its rational T pairs satisfying the homogeneous test with C. Inversion carries the correction to adj(C), and conjugation by diag(1,−1) acts on both M and C, preserving the same signed sheet. A rational unipotent can represent a physical translation only if the local correction also has lower-left entry zero and equal diagonal entries. Consequently the actual signed-rank star proof from zero-mask-crt.md applies with these exact ordinary reservations. Its 15-node search succeeds for all 412 eligible corrected sources. Together the three actual-state checks resolve both insufficient unrestricted cases.

## Even principal levels

The map reducing a signed matrix to SL₂(𝔽₂) and taking the sign of its permutation of the three projective directions gives its word parity. Each registered generator acts there by a transposition. The two signs of a matrix have the same parity, and all six nonidentity projective marked operations reverse it. Thus, for a parity-homogeneous X, an identity arrival at a given physical target can never compete with a nonidentity arrival.

The ordinary source weights can therefore be adjusted. Work at denominator 17·16. Give every ordinary source identity weight 17·16. Redistribute its other six weights proportionally to their original entries so their total is 26·16, using largest-remainder rounding with a fixed operation-index tie rule. The verifier checks each new nonidentity weight is at most 16 times its original entry, and their total is exact. A same-parity ordinary target can receive only its own identity weight; an opposite-parity target can receive only nonidentity weights, whose load remains at most 17·16. This gives full supply 43·16 from each ordinary member.

For the 163 unrestricted rational strata, scale their old patch weights by 16. Increasing an ordinary identity weight cannot cause an overload at a target receiving an exceptional arrival: a same-parity exceptional arrival would have to be the identity and hence already comes from the exceptional target itself; an opposite-parity target cannot receive an ordinary identity from X. All nonidentity weights have only decreased. Thus the original conservative rational budgets suffice there.

For each of the remaining 34 magnitudes, keep the genuine A∈SL₂(𝔽₂) alongside the rational label, regardless of the size of the discrepancy. Require a zero position shared by M and A and the chosen parity. At a target retain only rational T pairs allowed by A and maximize the exterior load over the globally possible one- and two-pair subpatterns. An inverse slot can contribute only if its source has the specified parity. At a target receiving any exceptional flow this gives a valid conservative ordinary reservation. Scalar signs used when normalizing the rational matrix are immaterial in the mod-2 component. The actual marked moves act on both coordinates at once.

All 136 resulting networks (34 magnitudes, both determinant signs and both word parities) admit a direct full flow: 54,026 source instances, 37,169,888 integer tokens, no unresolved case. No geodesic star restriction is needed in this even argument. Each physical target has at most one inverse source per chosen marked move; the unique rational label and invariant discrepancy keep the different allocations disjoint. This proves the stronger parity-class assertion.

## Verification

Run the prerequisite rational-incidence and frame checks described in zero-mask-general.md and then `node verify-zero-mask-full-rate.mjs all`. The independent phases `rational`, `even` and `odd` can be replayed separately. An individual unrestricted discrepancy network can be tested with `node verify-zero-mask-full-rate.mjs case 3 -1`; its recorded deficit is intentional and is resolved by the corresponding actual signed-mode check in the odd phase. The executable verifier and complete raw arithmetic results are retained in this directory. The entire arbitrary-modulus theorem is not a registered Lean solution of MO-515077.
