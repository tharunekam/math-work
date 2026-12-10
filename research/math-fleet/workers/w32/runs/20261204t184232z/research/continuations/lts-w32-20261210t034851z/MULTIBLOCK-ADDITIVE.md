# Multiblock additive masks with diverging weighted prime mass

Research only. Exact root Erdos661.erdos_661 remains open. No publication candidate.

## The actual infinite construction (ordinary mathematics)

For every integer b>=2 choose b disjoint widely separated finite blocks P_j of split primes p=1 mod 4, each of size k_j>=2 and with sum_{p in P_j} log(p)/p >=1. They can be chosen above any prescribed starting thresholds, and each next block can start at more than 100 times the preceding maximum. Indeed the sum of reciprocals of primes 1 mod 4 diverges: for real s>1 multiply the Euler products of zeta(s) and L(s,chi_4). The factors for p=1 mod 4 are (1-p^-s)^(-2), those for p=3 mod 4 are (1-p^-2s)^(-1), and the factor for 2 is (1-2^-s)^(-1). The latter two groups stay bounded as s decreases to 1; L(s,chi_4) tends to pi/4 by the alternating series test while zeta(s) diverges. If the split-prime reciprocal sum were finite the first group would be bounded (log(1-t)^(-1) <= 2t for t<=1/2), a contradiction. Weighted mass therefore diverges too. This argument requires no quantitative prime distribution estimate.

Write q=product of all p, choose one Gaussian prime g_p of norm p for each p, and let G=product g_p. Choose a unit u_p so h_p=u_p G/g_p has strictly positive real part. Let H=8b and choose all prime blocks above thresholds T_j >= (2^(j+3)*H*b)^2, with j=1,...,b. For each p choose an integer coefficient c_p in [1,H]. In the first block fix one coefficient to 2 and all others to 1; in every other block choose coefficients independently uniformly in [1,H]. All p>2H. For each type t=(p_1,...,p_b) form

    a_t = sum_j c_{p_j} h_{p_j};    A={a_t}, B=-A.

Each point is divisible by g_p exactly when p is not in its type; this follows by reduction in Z[i]/(g_p), since only its own h_p survives and c_p is nonzero. Thus A has exactly n=product k_j distinct points, B has n, and strict positivity of real part makes the colors disjoint.

The actual maximum squared radius X obeys

    sqrt(X/q) <= H sum_j 1/sqrt(T_j) <= 1/(8b),
    4X/q <= 1/(16b^2).

In particular the physical radius is o(q), far below the full rational CRT period q. The weighted mass is >=b. The prime lists are selected anew for each b, not claimed to be nested. All mixed edges are considered. For a pair of types define its profile as the unordered pair of slots in every block (one slot if repeated). The vector a_t+a_u depends only on this profile. Conversely reduction modulo each g_p detects exactly the union of the two omission types: a repeated slot has residue 2c_p h_p, nonzero since p>2H. Hence distinct profiles give distinct vectors. The complete attained vector count is exactly

    V = product_j binom(k_j+1,2).

No distance count has been inferred merely from a congruence envelope.

For a profile call its actual squared norm L clean if the rational primes p not dividing L are exactly the omitted union. For any p in this union, g_p already does not divide the vector; dirty means its conjugate divides the vector. Fix all random coefficients except one used by the profile in the second block (there is such a coefficient even if the endpoints repeat). Its multiplier modulo the conjugate of g_p is nonzero: every h_s is a unit times a product of the chosen Gaussian primes, none of which is the conjugate of g_p. Its multiplicity is 1 or 2, nonzero in this odd field. Exactly one residue at most solves the resulting affine equation. The H possible coefficients are distinct modulo p. Thus the probability this p is dirty is <=1/H, even when p itself is in the fixed first block. A profile omits at most 2b primes. Union bound gives probability of cleanliness >=1-2b/H=3/4. Linearity of expectation selects a simultaneous coefficient choice with at least 3V/4 clean profiles. Exhaustive enumeration of the finite coefficient box is one deterministic selection rule.

The nondividing-prime fingerprint of a clean label recovers its complete unordered slot profile, so two different clean profiles cannot have the same squared norm. Taking square roots preserves cardinality. Therefore for the chosen actual point sets, with K the COMPLETE cross-distance palette,

    (3/4) V <= K <= V,
    K/n >= (3/4)(3/2)^b,
    K/n^2 <= (3/4)^b.

This is a genuine asymptotic balanced coordinate construction with unbounded weighted mass, exact pair-dependent divisor coverage and subperiod radius; its palette is subquadratic but superlinear. It is not a positive answer to the conjecture and is much worse than the unrestricted grid. The clean-rich choice is deliberately a diagnostic control, not a candidate for the root. For ANY coefficients in the allowed range, the exact vector formula and clean-profile injection still hold. Hence root-scale compression within this full additive family would require a clean-profile fraction o((2/3)^b / sqrt(log n)), i.e. almost every vector profile dirty, and an unbounded norm-collision factor V/K. Neither is established by the experiments.

### Primitive normalization without destroying prime types

The fixed first-block coefficients give both parities of x+y among points (compare types differing only at the 1 and 2 slots). Let d be a Gaussian gcd of all a_t, and divide both colors by d. Its norm is odd since one point has odd norm; no chosen g_p divides d, since some type omits p. Therefore all chosen Gaussian omission conditions remain exact, radii can only decrease, vector and distance cardinalities are unchanged, and clean profiles remain clean. The quotient spectrum is primitive: if an odd rational prime ell divides every N(a+b), diagonal pairs force N(a)=0 mod ell and off-diagonal pairs force a dot b=0. If all points vanish mod ell, ell divides their Gaussian gcd. Otherwise a nonzero isotropic vector spans its own orthogonal line in F_ell^2. Every point lies on that line, which is possible only when ell is split, and then the corresponding Gaussian prime divides their gcd. Both contradict Gaussian gcd 1. The parity mixture survives division by odd norm and rules out ell=2. Thus the gcd of the complete squared spectrum is 1. This is an ordinary proof; no formal Gaussian gcd theorem is claimed.

## More general exact vector formula with nonuniform local quotas

In each block assign a nonempty finite coefficient set C_p contained in {1,...,floor((p-1)/2)} to each slot; take all Cartesian choices of a slot and a coefficient. In any sum, coefficient totals for a slot are integers from 0 to p-1, so equality of residues at g_p is equivalent to equality of totals. Different arrays cannot give equal vectors. Every combination of local pair profiles occurs, independently by block. Consequently the exact attained vector count is

    product_j [ sum_{p in P_j} |C_p+C_p| + sum_{p<s in P_j}|C_p||C_s| ].

With M_j=sum |C_p| and all k_j slots occupied, |C_p+C_p|>=2|C_p|-1 (order both summands), hence the bracket is >= ((k_j+1)/2) M_j, by sum_i r_i sum_{j!=i} r_j >= (k_j-1) M_j. This shows what additional norm collision burden growing, unequal quotas must overcome; it is not a norm-palette lower bound. If C_p={1,2} in the first block only, its factor is 3k+4 binom(k,2); all other factors remain binom(k+1,2).

## Exact experiments and review

multiblock-additive.js/json: 12 configurations of 3--7 separated blocks of 2 or 3 primes, quotas 1 or 2. Complete ordered mixed palettes (A,-A) and common frozen radius witness, not merely common caps. The first implementation found K=V in every constructed configuration (no norm-only collisions). Several spectra were nonprimitive, particularly quota one with all components of odd norm. Do not use them as primitive controls.

replay-multiblock.js/json: separate modular-root arithmetic implementation (same worker, not external review), checks all original and repaired configurations. It changes one late component by 1+i for quota one, and adjusts one nonwitness control point as needed. Both repaired colors and all controls have gcd-one spectra. 796972 ordered mixed pairs, 61864 point-prime checks, 10870048 edge-prime checks, 228249 actual label fiber checks, 133 prime certifications (repeated primes across scopes), 27567 constructed attained vector labels. All 12 repaired constructions have K=V, and improve their respective same-actual-radius controls. At 128 points, 7 binary blocks: 2187 vs 8256; at 243, 5 ternary blocks: 7776 vs 29646; at 256, 7 binary blocks with quota two: 7290 vs 24768. The first eight repaired configurations meet 4X<q; the four quota-two ones have X/q=0.266866--0.316105 and fail that stronger cutoff (still R<<q). Do not conflate the two radius regimes. The finite prime lists have increasing but bounded mass (geometrically separated fixed-size blocks); the divergence construction above uses growing block sizes and is separate, with proof rather than an executed huge configuration.

All computations used exact BigInt labels and no floating norm comparisons; approximate mass and displayed radius ratio are descriptive only. The replay checks actual label fibers against the rational nondivision-slot capacities, not the reverse implication. The repair and baseline generation are deterministic choices made by the worker. The mathematical argument was reviewed separately from the experimental program by the same worker: the affine test must be modulo the conjugate prime, not the original chosen prime; a second-block random coefficient is needed because first-block parity coefficients are fixed; cleanliness is a property of profiles rather than sampled edges; the primitive normalization divides an actual Gaussian gcd, not the rational gcd of labels. These distinctions are necessary.

Next: target actual norm-only collisions in non-clean-rich masks; increasing the block count alone is insufficient. The fixed-proportion epsilon/H criterion for the root remains unchanged. No independent external reviewer or official root checker receipt.
