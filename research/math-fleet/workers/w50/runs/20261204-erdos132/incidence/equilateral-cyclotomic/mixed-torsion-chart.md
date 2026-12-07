# Mixed configurations in the torsion-direction diameter lens

Work under the precise embedding, integrality and direction hypotheses in all-order-torsion-lens.md, and with a diameter matching. A small circle point here is a point of the diameter circle with phase a∈μ₁₂₀. The center is allowed. Other disjoint diameter edges can also be present. The two endpoints of the chosen diameter are always retained.

## The finite input in Q(ζ₁₂₀)

For each nonreal small circle point z=(1+a)/2, every genuine real site x other than the endpoints and center is either Re z or is supplied by roots λ,τ∈μ₆₀ with τ=a²/λ and all |1−στ|<|1−σλ|. There are exactly 36 ordered pairs of nonidentity τ and λ of order 3,4,5 satisfying that inequality. Angular residues give this integer test directly. For each pair, the two possibilities for a are its two square roots in μ₁₂₀; solve 2x−1=(a−λ/a)/(1−λ). Together with all 118 nonreal small circle points, the six explicit off-circle exceptional sites, the center and two endpoints, this initial pool has 197 distinct sites.

When there is no nonreal circle point, a noncollinear set instead contains at least one of the six exceptional sites z, of real part 1/2. Each real x gives a root λ=(x−z)/(x−conj(z)), with x=(z−λ conj(z))/(1−λ). For a sixth-root-type observer its conjugate imaginary height has constant magnitude 1/(2sqrt 3), so |1−σλ|>1 and ord λ≤5. For a tenth-root-type observer its least conjugate height is tan(π/10)/2, hence ord λ<10. If 5 does not divide its order, embeddings on Q(λ) and Q(ζ₅) can be specified independently since these conductors are coprime. Send λ to its first primitive step at a conjugate height cot(π/5)/2. This forces 2sin(π/ord λ)>2sin(3π/10), giving ord λ≤3. Otherwise ord λ=5. Thus the additional real candidates use orders 2,3,4,5 only, all present in Q(ζ₁₂₀). The expanded 209-site pool contains both cases.

The code reduces rational polynomials in an abstract primitive 120th root to the integral power basis, with denominator and signed coefficients divided by their positive common gcd. Hence pairwise equality and algebraic integrality are exact. For any pair compute the difference v and retain it only if:

1. Every conjugate of |v|² is ≤1. For pairs joining a compulsory diameter endpoint to another site require strict <1, because the diameter graph is a matching. For all remaining pairs allow equality, including any extra disjoint diameter.
2. v/conj(v) is one of the 120th roots. These are exactly the roots of unity of Q(ζ₁₂₀). All cyclic powers are tested by exact coefficient-vector equality.
3. The reduced common denominator of 1/v is one. The inverse is computed from the product of the 31 other conjugates divided by the full norm.

For the first test the zero power-basis vector gives exact equality. Otherwise the real archimedean signs are obtained with the rigorously rounded cosine intervals from the previous equilateral proof: after multiplying by 10⁹, the error is at most twice the sum of the absolute integer coefficients of the test element. A nonzero element with an unresolved sign would make the replayer stop without a certificate. This never occurred. The supplementary rows from the no-circle subcase do not enlarge any compatible mixed configurations beyond the original 197-site pool.

## Counts and sharp tests

185 of the 209 sites survive the anchor restrictions. The retained pair graph has 17,020 tested pairs. There are 7,456 accepted, 7,876 rejected for direction, 1,294 for reciprocal integrality, and 394 for a conjugate diameter violation, with these rejection counts taken after the preceding tests in the replayer. Compulsory-vertex selection partitions all candidate subsets uniquely. In the mixed circle case choose the least nonreal circle point and the least genuine noncentral off-circle point in the recorded enumeration, retaining both pins. In the no-circle case choose the least nonreal exception and prohibit all nonreal circle points. All further vertices must join a clique. Compute rare labels from exact equalities of squared distance in the same integral basis, with the current clique cardinality as the unordered edge-count threshold.

| Cardinality | Mixed cliques | Least rare count | No-circle cliques with a nonreal exceptional site | Least rare count |
|---:|---:|---:|---:|---:|
| 3 | 0 | — | 6 | 2 |
| 4 | 180 | 4 | 47 | 1 |
| 5 | 490 | 5 | 137 | 4 |
| 6 | 552 | 5 | 191 | 5 |
| 7 | 334 | 5 | 153 | 7 |
| 8 | 93 | 5 | 85 | 10 |
| 9 | 1 | 7 | 35 | 14 |
| 10 | 0 | — | 9 | 17 |
| 11 | 0 | — | 1 | 21 |

The only four-point clique of either type with one rare length is the rhombus with anchors 0,1,1/2±i/(2sqrt 3). The mixed circle case has at most nine sites. The case with no nonreal circle point and with a nonreal exception has at most eleven sites. In both cases all outcomes at sizes at least five have two or more rare lengths. The replayer and receipt are mixed-chart.mjs and mixed-chart.json in this directory.

## Excluding higher-order circle phases in the presence of an exceptional site

Here is one proof independent of the primary worker's elementary four-term Fourier argument. Let z=1/(1+b) be one of the six exceptional sites. Rotate the center-normalized chart by −i so that r=(2z−1)/i=−i(1−b)/(1+b) is real, nonzero and |r|≠1. Write α=a/i for a diameter-circle point with original phase a. The doubled direction to the fixed observer shows λ=(α−r)/(α⁻¹−r) is a root of unity. Thus
\[
 (\alpha^2-\lambda)(1+b)+i(1-b)\alpha(1-\lambda)=0.
\]
This sum contains eight signed roots, with b of order 6 or 10. Partition the eight terms into irreducible rational vanishing subsums. Mann's theorem shows the ratio of any two roots in the same irreducible subsum has order dividing the product of primes ≤8, namely 210. Each term of the displayed expression involves one of four monomials α², λ, α, αλ, times a root in μ₆₀. Connect monomial groups linked by an irreducible subsum. Throughout each connected component the monomial ratios therefore belong to μ₄₂₀. If connected, comparing α² with α, then αλ with α, puts α and λ in μ₄₂₀.

A disconnected partition must have exactly two pairs, because each monomial group has a nonzero total coefficient and each component sums to zero. The pairing {α²,λ}, {α,αλ} forces λ=1, α²=1. Each other pairing forces r²=1 by comparing opposite coefficients in α²−λ−rα+rαλ=0. This proves the same bound in every case. Mann's original source is H. B. Mann, “On linear relations between roots of unity”, Mathematika 12 (1965), 107–117, doi:10.1112/S0025579300005210.

At the 420-grid bound, mann-420.mjs uses the primitive root 50 modulo the prime 3361 to reject nonzero polynomials quickly and tests all modular survivors again by exact coefficient reduction modulo Φ₄₂₀. Across six fixed observers, 356 modular candidates leave exactly 36 true pairs. Each observer admits six circle sites when endpoints are included, and the only original circle-phase orders are 1,2,3,4,5,6,10. They all belong to μ₁₂₀. A second finite-residue checker uses the prime 2,001,721 and the root 274,432. Reducing the identity F=λG shows F^420=G^420. That necessary test alone singles out the same 36 (b,α) pairs. It is the arithmetic supplied in TorsionLensArithmetic.lean.

## Higher-order circle points and genuine real sites

If some circle phase lies outside μ₁₂₀, the preceding argument excludes all six exceptions. With a noncentral real site x, every such high-order circle point must have abscissa x by the strict chord comparison. There are at most two such circle sites. There cannot also be a nonreal small circle point, since it would force x∈Q(ζ₁₂₀). For a high phase a with x=Re((1+a)/2), this would put a+a⁻¹=4x−2 in that field. Every conjugate over Q(ζ₁₂₀) would then be a or a⁻¹. An increased odd prime exponent at 3 or 5 yields a full grid of size ≥3; a new odd prime ≥7 yields at least six images. An extra 2-layer gives −a as an image, hence a⁻¹=−a, contrary to its order being outside μ₁₂₀. Thus there are at most six sites (two ends, center, one x and up to two high sites). The numbers 1, x and 1−x give three distinct positive distances. With at most five sites, these force two rare labels. With six sites the center is present, giving a fourth distinct length 1/2, while at most two labels can be frequent among 15 pairs. Configurations on the circle with its optional center, and collinear configurations, have their own direct two-rare results.

The comparison, finite cyclotomic graph, and exact arithmetic replays here are conventional and computational proof components. Current stock Lean source separately audits the finite angle arithmetic and all clique rows of the serialized distance matrices. It does not yet formalize the entire cyclotomic-to-Euclidean reduction. The evidence branch records the native verdict separately once available.
