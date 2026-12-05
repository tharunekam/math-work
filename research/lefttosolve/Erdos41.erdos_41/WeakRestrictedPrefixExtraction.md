# A simultaneous prefix extraction for six-distinct weak B₃ sets

Let A be any finite or infinite set of nonnegative integers, with no two triples on six distinct vertices having the same sum. There is a subset C which is Sidon (including repeated pair summands), whose sums of three distinct elements are unique as three-element subsets, and such that
\[
             |C\cap[0,X]|\ge (3/134)|A\cap[0,X]|
\]
for every X simultaneously. No condition on the restricted support size, energy, or frequency of a fixed rich direction is needed. Unrestricted triple sums with repetitions can still collide on C.

## Removing rich arms and then pair relations

Use the global matching of [WeakFourierEnergyRoot.md](WeakFourierEnergyRoot.md). Its arms are every pair in a class of at least sixteen equal unsigned positive differences or of at least five distinct pairs with the same sum. Distinct arms in the union are disjoint. For an infinite set the assertion follows from the finite one: both the conflicting edges and the witnesses that their classes are rich would occur in one finite prefix. Delete the larger member of each arm. In each prefix every deleted member has a different smaller partner still present, so the remaining R contains at least half that prefix. Every positive gap in R occurs at most fifteen times and every sum has at most four representations by a two-element subset. This holds even for a class that was much larger in A, since no whole original rich arm survives.

Call four distinct vertices a rectangle if they admit an equal partition into two pair sums. There is just one such partition on a given four-element integer set. Two rectangles in R cannot meet at exactly one vertex x: cancel x between the two equations, with x on opposite sides, to produce an equality between six distinct elements of R. Two fixed vertices x and y lie in at most eighteen rectangles. On the same side, their sum has at most three other representations. On opposite sides the remaining two vertices are an oriented edge of difference y−x; there are at most fifteen. A vertex x in one rectangle F lies in at most 1+3(18−1)=52 rectangles altogether: every other one through x contains another vertex of F.

Read R in increasing order, retaining a new vertex if the resulting set is still Sidon. If a new vertex completes a rectangle, assign one third unit of its rejection to each of the three earlier retained vertices. Distinct rejections use different rectangles. Any retained vertex receives at most 52/3 units this way. Otherwise a rejection completes a three-term arithmetic progression. Its midpoint was retained earlier, since the newly encountered vertex is the largest. Charge its midpoint one unit. There are at most four progressions with a given midpoint since their endpoint pairs have one fixed sum. Thus a prefix of R with m retained vertices has size at most (1+52/3+4)m=(67/3)m. With the matching step this gives the claimed simultaneous fraction. The construction works on arbitrary finite starting rows without taking limits.

On C two distinct triples with the same sum cannot share exactly one vertex: cancellation and Sidon would make them the same triple. Sharing two vertices already gives identity. Disjoint three-element triples violate the original weak hypothesis. This proves uniqueness for the restricted triple sums.

## Fixed signed discrepancies

This part applies to any finite Sidon C of size n with distinct sums of its three-element subsets. For an integer k, let m(k) be the number of completions (b,{c,e}) with all three entries distinct in C and b−c−e=k; the negative pair is unordered. Then
\[
   m(k)\le3,\qquad
   R_0:=\sum_k (m(k)-1)_+\le\sum_k\binom{m(k)}2
                  \le(7/2)n(n-1).
\]
For fixed k two different completions have different b, by the Sidon property. Their negative pairs are disjoint: a common vertex would leave b_i+v_j=b_j+v_i, and pair uniqueness forces either the same b or the forbidden overlap b_i=v_i. If neither distinguished b lies in the other's pair, the identity
\[
 b_i+c_j+e_j=b_j+c_i+e_i
\]
compares two three-element sets. Equality of those sets would require b_i=b_j or b_i in its own pair. Hence one of the cross-incidences must hold. There are at most m(k) cross-incidences because the negative pairs are disjoint and the distinguished vertices are distinct. They cover all unordered pairs of completions. This gives m(k)≤3.

To sum the excesses, orient a cross-incidence so the second pair is {b_i,z}. The equation is then 2b_i+z=b_j+c_i+e_i. If its right side has three distinct entries, the ordered pair (b_i,z), b_i≠z, determines the right set by restricted triple uniqueness. There are at most three ways to nominate b_j, after which both completions and k are fixed. In the remaining case the cross-incidence goes both ways: the first pair is {b_j,w} and 2(b_i−b_j)=w−z. The unordered pair of distinct b's, put in increasing order, now determines the signed difference w−z and thus (w,z) by Sidon. Both completions are again determined. This gives 3n(n−1)+n(n−1)/2 as stated.

## Arbitrary weighted pair averages

Let λ≥0 be vertex charges and let v be any symmetric pair weight, zero on diagonal pairs, satisfying 2v(a,b)²≤λ(a)+λ(b). Write L=Σλ. Consider ordered quadruples of four distinct elements with discrepancy d=a+b−c−e, and denote the sum of v(a,b)v(c,e) on these rows by B(d). Let K be a nonnegative kernel on the integers with ΣK≤1 and sup K≤1/H. Then
\[
                    \sum_d K(d)B(d)\le2L(1+R_0/H).
\]
Fix the positive coordinate a. Its multiplicity at d is at most 2m(d−a) because there are two orders of the negative pair. Summing the baseline bound two against K costs at most 2L. For each fixed a the additional multiplicity costs at most 2λ(a)R₀/H. The other positive coordinate has the same estimate, and the negative coordinates use the reflected discrepancies. On each row 4v(a,b)v(c,e)≤λ(a)+λ(b)+λ(c)+λ(e), proving the displayed inequality by summing four coordinate estimates. Allowing a shared vertex on opposite sides adds at most 4n³ max λ/H by the four choices of the two equal positions and the pair cap. Thus at H comparable to n³ and bounded charges with L comparable to n, the unrestricted true-B₃ primitive coefficient 2L persists up to relative error tending to zero. The estimate concerns averaged discrepancies; a fixed signed discrepancy can have three distinct unordered completions.

For conventional Fourier weights w on C, put M=Σ|w|² and T=Σ|w|⁴. The proper-triple part of the cube of F(θ)=Σw(a)e(aθ) has squared L² norm 6(M³−3MT+2Σ|w|⁶) by restricted triple uniqueness. The L² norm of the remaining part is at most 3√(2MT). To see this, take absolute coefficient values and dominate each repeated-triple Fourier coefficient by three times the coefficient of (Σ|w(a)|²e(2aθ))(Σ|w(b)|e(bθ)). The product bound follows from Hölder and the Sidon fourth-moment bound √[4]{2} times the corresponding coefficient ℓ² norm for each factor. In particular, diffuse weights with T=o(M²) have asymptotically the true-B₃ sixth moment 6M³. 

These assertions isolate the remaining obstruction to extracting an ordinary B₃ set of positive lower cubic growth from an arbitrary six-distinct weak candidate. Proper triples on the extracted set are unique and the signed exceptional mass is quadratic. Repeated-summand triple identities can still involve many vertices, and no bounded-loss deletion of all of them is proved here.
