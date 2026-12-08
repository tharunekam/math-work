# All but one diameter endpoint in the plane

For every n ≥ 12, an n-site planar set with precisely one site outside its set of diameter endpoints has at least two distances occurring between 1 and n unordered pairs. No field assumptions are needed. The even-n proof is one-interior-even.md. This file treats odd n=2t+1 ≥13. The finite catalogue already handles 5 through 10 by kernel receipts. The eleven-point classification is separate from the all-size argument.

## Degree deficits

Let V consist of the 2t diameter endpoints, and let y be the remaining point. Suppose that the diameter D is the only rare distance. Write H for the number of non-diameter colours. The degree bound from the open semicircle shows that a vertex of V has at most two neighbours in V of each non-diameter colour. The diameter graph has between t and 2t edges. The lower bound follows since it covers V, and the upper bound is Hopf–Pannwitz. If H≥t there are already at least t(2t+2)+t unordered pairs, exceeding t(2t+1). If H≤t−2 every vertex of V has at least three diameter neighbours, contradicting the upper bound. Thus H=t−1.

Let the number of diameter edges be t+e. From the same pair budget e≤2. For each non-diameter colour a put f_a=2t−m_V(a), where m_V counts pairs within V. The degree cap gives f_a≥0. Summing over the t−1 colours gives Σf_a=e. Let B be the vertices of diameter degree one and E the remaining vertices; write b=|E|, N=|B|. The sum of the diameter degrees in excess of one is 2e, hence b≤2e≤4. Each vertex in B has exactly two neighbours of each non-diameter colour. A vertex in E of diameter degree 1+s instead has s missing non-diameter incidences relative to this histogram.

Let o be the centroid of V. The equal squared-distance sums for B place B on one circle about o, of positive radius R because N≥8. Replacing a missing colour a by D increases the squared-distance sum strictly by D²−a². Thus every point of E lies at radius strictly larger than R about o. If b=4, e=2 and every such point has exactly one missing incidence. Its radius then depends only on the missing colour. Only two colours can have a positive deficit since Σf_a≤2. Therefore E has at most two different radii when b=4.

## Recovering exterior shell moments

Identify o with zero in the complex plane. Write q for the number of different radii on E. For each positive integer L define the real trigonometric polynomial
```
P_L(θ) = Σ_{z∈V} |R exp(iθ)−z|^(2L).
```
It takes a constant value at the N distinct angles of B, since their full distance histograms within V agree. Its degree is at most L. Whenever N>2L it is constant identically, by multiplying the Laurent polynomial by the L-th power of its variable and applying the degree bound for polynomial roots.

For integers j≥1 and m≥0 write S(j,m)=Σ z^j |z|^(2m). The coefficient at frequency −j of P_L is
```
(−1)^j Σ_{h=0}^{L−j} binom(L,h+j) binom(L,h) R^(2L−j−2h) S(j,h).
```
Its last coefficient is (−1)^j binom(L,j) R^j ≠ 0. Induction in L, starting at L=j, gives S(j,m)=0 whenever N>2(j+m). The q+1 distinct squared radii of V (including R²) form an invertible Vandermonde matrix. In particular, if N>2(j+q), each individual shell has vanishing j-th power sum.

First take j=1. If b≤2, q≤2 and N≥10. If b=3, q≤3 and N≥9. If b=4, the deficit argument gives q≤2 and N≥8. These strict inequalities recover the first moment of every shell. A singleton shell is impossible. Hence with any exterior sites either there is one exterior shell of size 2, 3 or 4, or there are two exterior shells of size 2 each.

On a circle centered at zero, two nonzero points with zero first moment are antipodal. Four points of the same positive modulus with zero first moment contain an antipodal pair as well. Indeed their first elementary symmetric function vanishes, and their third equals the product of the points times the sum of the reciprocals. This sum is the conjugate of the first power sum divided by the squared radius, hence vanishes too. Their monic root polynomial is even. If the single exterior shell has three points, then N≥9 and q=1. Apply the shell argument for j=1,2,3, using N>2(3+1). Newton's identities force the product of the three nonzero points to vanish, a contradiction.

In every remaining nonempty case the outermost shell contains an antipodal pair. Its diameter is twice the largest radius of V, and is the diameter of V. Points on the strictly smaller circle B have distance strictly less than this from every site of V by the triangle inequality. As y is not a diameter endpoint, no point of B can have a diameter mate in A. This contradicts the definition of B. Consequently E is empty.

## Finish on the circle

All 2t endpoints now lie on the circle and have identical distance histograms. If y≠o, each distance from y occurs at most twice on V. The H=t−1 available non-diameter colours cover at most 2t−2 of the 2t sites. If y=o, all its spokes have the same length. At least one other non-diameter colour exists, and has just 2t unordered pairs, so it is rare. Both cases contradict unique rarity.

## Status and provenance

This is a conventional mathematical proof. The equal-angular-moment argument extending the degree deficit method was developed by the F25 collaborator, initially for n≥17. Counting the number of deficient colours, separating shell first moments, and using antipodality reduces the threshold to all odd n≥13. Source and arithmetic sublemmas are tracked independently from a complete Lean receipt.
