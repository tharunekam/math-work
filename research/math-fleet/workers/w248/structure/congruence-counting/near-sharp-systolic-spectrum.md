# Complete additive spectrum near the sharp modular systole and the first changed signed sphere

Let s(n) be the shortest marked length of a nonidentity integral element reducing to the identity in the projective principal quotient at level n. The signed integral principal kernel has the same shortest length for n>2: a shortest projective relation containing a rotation lifts with either central sign at the same length, and a pure translation reducing projectively to the identity must reduce to +I. Write

    λ=(3+√13)/2,   α=λ^(1/4),   J(n)=2 arcosh(n/2)/log α.

For n≥32 we proved s(n)≥J(n). The following classifies a whole additive interval above the sharp real lower bound and determines the **exact first changed signed sphere** for each modulus in it.

For all sufficiently large n, the inequality s(n)−J(n)≤0.359 is equivalent to n being the trace of one of the positive integral matrices X in the following table. Put B=C₃, A=C₂ with C_k=[[k,1],[1,0]]. Exponents are nonnegative and h≥1. In each row s(n)=2L. Both original integral balls inject through L−1, and g_n(L)=g_∞(L) minus the listed deficit.

| X | First changed radius L | Exact signed deficit |
|---|---:|---:|
| B^h | 4h | 8 |
| A B^m | 3+4m | 2L |
| A B^u A B^v, 0≤u<v | 6+4(u+v) | 2L |
| A B^u A B^u | 6+8u | L |

Every nonsingleton at the first collision is a pair, and the projective deficit is half the signed deficit. The first row includes the determinant-negative half-periods h odd, e.g. n=36,393,4287, in addition to the exact-equality family at even h. Unequal and equal gaps in the last two rows already give different exact losses at nearby n=677 and 678 (44 and 22 at the same radius 22). A finite replay checks those and additional full signed rank sequences; the proof is uniform.

The number of levels up to X in this interval is

    (log X)²/(4(log λ)²)+O(log X).

Their additive systolic defects have a countable explicitly determined accumulation set, with a single nonisolated value d*=0.3500556315… . At this precise threshold the counting coefficient halves, to 1/(8(log λ)²). Every fixed threshold strictly below d* contributes only O(log X) levels. Every fixed threshold between d* and 0.359 contributes the full quadratic coefficient. These are statements about the exact registered word geometry, including the signed first ranks, not a deduction of the all-rank unimodality conjecture.

## Reduction to integer square roots with at most two exceptional digits

Let ℓ=s(n)≤J(n)+0.359. The parabolic alternative costs ≥n and is eventually excluded. For a shortest cyclic word W, its spectral radius satisfies ρ(W)≥α^J(n). Hence its normalized spectral radius ρ(W)/α^ℓ is greater than 0.8982 (the certified cutoff is α^(−0.359)>0.8982). Also |tr W|≤α^ℓ+α^(−ℓ)<2n²−2 at large n. The principal trace identity thus forces |tr W|∈{n²−2,n²+2}.

Use the cyclic run estimate f(k)=exp(asinh(k/2))/α^(k+1). Every shortest spelling is cyclically reduced, since a shorter cyclic conjugate would remain in the kernel. The product of f(k) must exceed 0.8982. The checker proves that f(1), f(5), f(2)^8, f(4)^3 and f(2)^2 f(4)^2 are each smaller, with f decreasing for k≥3. The only possible run lengths are 2,3,4. A same-sign join of any two of them costs a factor smaller than 0.8982 by the exact Frobenius estimate in one-long-run-first-spheres.md. The signs therefore alternate cyclically, giving an even number of runs and a positive determinant-one shear word after choosing a boundary and its orientation.

For the positive matrix W, trace n²−2 forces W≡−I, yielding the positive integral square root (W+I)/n of determinant +1; trace n²+2 forces W≡I, giving (W−I)/n of determinant −1. Both roots have trace n. As proved in one-long-run-first-spheres.md using the free positive shear monoid, the cyclic shear word repeats after half its translation letters, allowing the interchange of the two shears in the negative-determinant case. Its run sequence repeats after half the runs. Thus ℓ=2L and the digit square root X is a half run product, possibly of determinant −1. Its positive trace is n: from tr(W)=(tr X)²−2 det X, any different candidate would require the squares n² and (tr X)² to differ by four, impossible at large n.

The full-word restrictions above now leave these possibilities in a half: zero, one, two or three digits 2 with all other digits 3, or a single digit 4 with all other digits 3. All possible 2/4 mixtures in the half are excluded by the squared two-factor bound.

A single 4 in the half has n=tr(C₄B^k). Its ratio n/α^L tends to bᵀC₄b/α⁵=0.947523909… for the unit Perron vector b of B. This is below α^(−0.359/2)>0.94779. Three 2s in a half of gap sum k have trace no larger than tr(A³B^k)=tr(C₄B^(k+1)), with the very same cost. To verify the maximum, use the three-factor expansion from one-long-run-first-spheres.md. It holds also for odd k. In a nonclustered arrangement, its two symmetric sums satisfy Σt^u≤1.2 and Σt^(u+v)≥−0.3 with t=−λ⁻². For a clustered arrangement they are 2+t^k≥1.999 and 1+2t^k≤1.002 for k≥3. With the diagonal coefficients x>2, −1<y<0 the gain is positive. As n grows k→∞. Since e^(J(n)log α/2)<n, both the triple and single-four cases are excluded. This proves the forward enumeration.

## All the surviving traces and all their first fibers

For a positive matrix X of determinant ε∈{−1,+1} in the table, Cayley–Hamilton gives X²≡−εI mod n at n=tr X. The doubled digit pattern has an even number of runs and supplies a genuine marked projective relation of length 2L and a signed one at the same cost. We check that its defect is within 0.359, which in particular implies J(n)>2L−1.

In the B eigenbasis let x=bᵀAb=λ−λ²/(1+λ²), y=2−x and z its off-diagonal entry, with z²=1/13. Set t=−λ⁻². Pure and one-short roots have n/α^L tending respectively to 1 and x/α³=0.97419908… . For m=u+v the two-short formula is exact:

    n/α^L = [x²+z²(t^u+t^v)+y² t^m]/α⁶.

As m grows this ratio is uniformly above 0.94783: if one gap is one, the other tends to infinity, if either is zero its term is positive, and if both exceed one their combined negative part is at most 2|t|². The accompanying integer computation uses the bound t^u+t^v≥−|t|−0.001 for m≥5 and |y²t^m|≤0.00001. Since (n+√(n²−4))/2≥n−2/n and α^(−0.359/2)<0.94781, the asserted defect bound holds for all sufficiently large n. The integral lower bound then forces s(n)=2L.

At a fixed level the first radius L distinguishes the pure, single and double-short types by its residue mod four. In the last case it fixes m. The unordered pair of gaps is unique: for u≤v the magnitude |t^u+t^v| belongs to [(1−|t|)|t|^u,2|t|^u], intervals disjoint as u varies since |t|<0.1. Thus every shortest spelling has one and the same unsigned cycle of digits up to cyclic shift or reversal; reversal is already a cyclic shift for each of the three listed types.

Let P be the least letter period of the **unsigned** half-spelling (rotations are retained and translation signs forgotten). Its values are 4, L, L, L/2 respectively in the four rows. There are exactly 2P possible signed-translation but projectively marked linear halves: each of P unsigned cuts allows two choices of first translation sign. All occur by cyclic shifting and by the marked translation reflection. They give distinct integral projective matrices by the shear decoding in one-long-run-first-spheres.md: moving all rotations to the right gives an injectively coded positive shear word, possibly followed by s, with the two sign types distinguished by the entry signs. The parity of the rotation count in a half is fixed. Every first collision concatenates the half for x with the inverse half for another y; in the even-rotation case y=x⁻¹, and in the odd-rotation case y=σ(x)⁻¹ for the translation reflection σ. Conversely each pair actually collides and has distinct endpoints by hyperbolicity of the full difference. Hence P projective deficits and 2P signed deficits, since every half contains rotations and both central signs are available. No smaller ball has identified endpoints.

## Spectrum and count

Write a=log α. Along the pure traces the defect tends to zero, and along the one-short traces it tends to d₁=−2 log(x/α³)/a=0.1750278158… . For fixed smaller gap u and v→∞ the two-short limits are

    d(u)=−2 log((x²+z²t^u)/α⁶)/a,       u=0,1,2,…

If both gaps tend to infinity the unique remaining limit is d*=−2 log(x²/α⁶)/a=2d₁. These exhaust the accumulation points: after passage to a subsequence the smaller gap is either fixed or tends to infinity. Each family is infinite. Values include d(0)=0.2602435229…, d(1)=0.3583495841…, d(2)=0.3492958131… . Thus the local spectrum already has infinitely many different accumulation points approaching d* from both sides.

Each pure or single family contributes O(log X) levels below X. For the double family log n=m log λ+O(1) uniformly. For each m there are ⌊m/2⌋+1 distinct levels; different m give different first radii. Summing proves the claimed leading quadratic coefficient with O(log X) error. At the boundary d*, the sign of the deviation of e^(J(n)a/2)/α^L from x²/α⁶ is the sign of t^u for all large m, uniformly for u≤v. Indeed t^u+t^v has that sign and magnitude ≥(1−|t|)|t|^u, whereas both the y² term and the correction from n to (n+√(n²−4))/2 have size O(|t|^m). Relative to |t|^u this vanishes since v≥m/2. Exactly the even u lie on the side with defect at most d*, apart from bounded initial m, yielding half the quadratic coefficient. At a fixed threshold below or above d*, only bounded smaller gaps can depart from the limiting classification, contributing O(log X).
