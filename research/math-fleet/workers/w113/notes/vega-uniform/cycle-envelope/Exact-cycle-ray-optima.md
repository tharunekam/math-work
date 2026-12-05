# Exact sparse halves on all 66 balanced induced five-cycle rays

Let G be the registered 13-vertex Vega graph. For an induced five-cycle C let c_C put 1/5 on its five vertices and zero elsewhere, let u put 1/13 everywhere, and define w(t)=(1−t)c_C+tu. For every real t in [0,1], let M_C(t) be the minimum unordered edge energy of a vector with total mass 1/2 and coordinate bounds 0≤s_i≤w_i(t).

Exactly three functions occur among the 66 possible C. The numerators below give 16900 M_C(t), with endpoints included in both neighboring pieces.

| Induced supports | Formula | Least energy and parameter |
| ---: | --- | --- |
| 52 | 338−416t+328t² for t≤13/18, then 260t+40t² | 1/82 at 26/41 |
| 4 | 338−286t+248t² for all t | 15/992 at 143/248 |
| 10 | 338−676t+588t² for t≤13/28, then 390t−140t² up to 13/18, then 260t+40t² | 1/112 at 13/28 |

The four single-polynomial supports have masks 118, 790, 1264, 1936. The ten three-piece supports have masks 31, 55, 94, 279, 542, 3248, 3728, 5328, 5520, 7312. Bit i selects flat vertex i, starting at zero. The other 52 supports have the two-piece formula. All three functions have value 1/50 at t=0 and 3/169 at t=1. On the two-piece and three-piece laws the value at 13/18 is 1/81. Each value for t>0 is strictly less than 1/50. The witness schedule in all-cycles.json gives a full-set mask and pivot throughout each ray. A single polynomial can have two or more attaining policies along its interval.

## Why endpoint checks establish the minimum

Consider any two coordinates strictly between their bounds. Move mass from one to the other, preserving the total. The energy along this line is affine if they are nonadjacent and otherwise concave because the mutual edge contributes a negative quadratic term. Move to either endpoint that attains the smaller energy. At least one of these coordinates reaches zero or its capacity. Finitely many repetitions yield an equally good or better feasible vector with at most one fractional coordinate. Choose a pivot and the full set F not containing the pivot. Its pivot receives the remaining half mass. When every coordinate is integral in this sense, any pivot gives a representation after removing it from F if necessary. Thus every minimum is attained among 13·2¹² endpoint policies, including at the boundary with vanishing capacities.

In units of 1/130, the five cycle capacities equal 26−16t and the other eight equal 10t, and the required mass is 65. Each endpoint policy has an affine pivot load, a closed feasible interval given by two affine inequalities, and an unordered quadratic energy numerator. The verifier evaluates that numerator at 0, 1/2, and 1, allowing polynomial evaluations outside a policy's feasible domain for interpolation only. If the three recorded integers are A, V=4E(1/2), W=E(1), then the coefficients are (A,V−W−3A,2W−V+2A).

After finding candidate pieces, the verifier compares every distinct interval/polynomial class against the proposed law over its entire clipped interval, including all singleton intervals. For a quadratic this requires checking its two endpoints and its stationary point when the leading coefficient is positive and that point is interior. Every returned segment also has an actual endpoint policy attaining its entire polynomial. All neighboring pieces coincide at their shared endpoint. The enumeration needed no extra subdivision between the rational feasibility boundaries. It performed 3,514,368 candidate examinations across the 66 distinct supports, found 1,614,228 nonempty feasible intervals and 100,662 distinct domain/polynomial classes summed over the supports, and certified 169,408 final closed interval comparisons. These totals count supports separately even when a graph automorphism identifies them.

The adjacency rows are the original 13 registered bit masks. The program checks all 8,192 vertex masks and retains the 66 five-subsets inducing degree two at each selected vertex. A finite simple 2-regular graph on five vertices is a five-cycle. Full edge sums are assembled from these rows by deleting one vertex at a time. The integer arithmetic of the energy coefficients stays within exact JavaScript integer range. Rational evaluation and signed polynomial evaluations at endpoints use BigInt. The program also handles algebraic crossings, though every final breakpoint in this census is rational.

Run `node orbit_envelopes.mjs > all-cycles.json` for the full audit, or pass one or more decimal cycle masks. This result currently has an exhaustive exact arithmetic proof and explicit witnesses. The previously accepted Lean object for mask 481 checks all 7,782 numerical Bernstein control values in its 2,594-row table. The 66-ray computation is separate from the pending native verification of the entire C00 cell.
