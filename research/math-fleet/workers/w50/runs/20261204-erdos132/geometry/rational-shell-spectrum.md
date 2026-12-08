# Shared chords on concentric circles with commensurable squared radii

Let A be a finite set of planar points. Suppose all noncentral sites have directions from o whose pairwise ratios are roots of unity, and the squared distances of all noncentral sites from o have rational pairwise ratios. Choose any occupied circle of radius R>0. Its intrinsic chord lengths, except for at most eight explicitly listed squared values times R², occur **only** between two sites on that same circle. Each such length is rare in the whole configuration. In particular, **13 sites on one occupied circle force two rare distances, with any number of sites on any number of other occupied circles**.

Normalize R=1, retain the usual Euclidean metric and write T(z)=z+z⁻¹. The four integral exceptional squared chord values are 1, 2, 3 and 4. The four remaining values are (3±√5)/2 and 2±√3. Equivalently the allowed orders of an exceptional chord rotation are 2,3,4,6,10,12. A positive chord coinciding with a pair that includes o automatically has rational squared length, giving one of the four integral values by integrality of the trace.

## Seven-term cyclotomic relation

For a pair of noncentral sites let k,l>0 be their rational squared radii relative to R². Exclude k=l=1, which is an intrinsic chord. Put a=k+l−2, h=kl. If the relative direction is u and the unit chord is produced by rotation v, the cosine rule gives

    T(v)+a = √h T(u).

Put w=u². Squaring yields (T(v)+a)²=h(2+T(w)). Thus the following rational linear combination of at most seven roots of unity vanishes:

    v² + v⁻² + 2a v + 2a v⁻¹ − h w − h w⁻¹ + (2+a²−2h) = 0.

Mann's theorem says that all pairwise quotients in an irreducible rational relation of length t have order dividing the product of primes at most t. We use the terms with their indices, drop terms with zero coefficient and partition into minimal nonempty vanishing subsets. No singleton vanishes. If a seven-term relation is irreducible and a≠0, the ratio of the terms' roots v² and v is v, hence ord(v) divides 210. In all other cases with a≠0 the blocks have size at most six and their root quotients lie in μ30. Each coset of μ30 appearing in the relation therefore has at least two terms. If v²,v⁻²,v,v⁻¹ and 1 were in five distinct cosets, each of the first four cosets would need one more term and the only available terms are w and w⁻¹. This remains impossible when the coefficient of 1 vanishes. Thus v^j∈μ30 for some 1≤j≤4, and v lies in μ120 or μ90.

When a=0, k+l=2, and h<1 by (k−l)²>0. The constant 2−2h is nonzero. There are at most five terms. If either v² or v⁻² is in μ30, then v∈μ60. Otherwise 1 must share its coset with w or w⁻¹, whence both belong to μ30. The remaining v² and v⁻² must then be in the same coset, giving v∈μ120. This proves the all-orders bound v∈μ90 ∪ μ120 ∪ μ210. [Mann's original theorem](https://doi.org/10.1112/S0025579300005210) · [Evertse's statement](https://www.math.leidenuniv.nl/~evertsejh/98-roots.pdf).

## Exact resolution of the remaining rational parameters

If T(v) is rational, its integrality and the unit-circle bound put it in {−2,−1,0,1,2}. The positive chord excludes 2. For every other admitted order n of v, fix v=exp(2πi/n) by extending a cyclotomic embedding; since we use the squared equation, no choice of sign of √h is lost. If q=ord(w), L=lcm(n,q), then T(w) lies in Q(v) and w is a root of X²−T(w)X+1. Therefore φ(L)≤2φ(n), and L≤2(2φ(n))² by the prime-power formula for φ. This reduces the calculation to 1,531 unsigned directions across 23 possible nonrational chord orders.

Use X=T(v), Y=2+T(w) as exact power-basis vectors modulo Φ_L. If 1,X,X² are independent, solve Y=A+B X+C X². A solution requires C>0 and B²=4AC, giving a=B/(2C), h=1/C. Otherwise X is quadratic and X²=d₀+d₁X. Write Y=A+BX. The two coefficient equations are d₀+a²=hA and d₁+2a=hB. If Y=0 no solution exists for a nonrational X. For every candidate a,h, recover k,l as roots of t²−(a+2)t+h. Retain precisely the positive rational roots, discarding k=l=1. All polynomial coefficients and all square tests are exact integers or fractions. A signed u realizing each squared solution is available because the two square roots of w have opposite traces.

| ord(v) | w with v canonical | unordered pair {k,l} |
|---|---|---|
| 10 | 1 | {1/4,5/4} |
| 12 | 1 | {1/2,3/2} |
| 12 | exp(2πi/12) up to inverse | {1,2} |
| 12 | exp(2πi/12) up to inverse | {2,3} |

Every possible shared *nonrational* squared chord comes from the primitive order 10 or 12 rows. The conjugates give exactly the two positive lengths squared at each order. The ordinary mathematical reduction and an executable exhaustive check are separate from an end-to-end Lean receipt. [Checker](https://github.com/tharunekam/math-work/commit/9b58a0f1a226a0e607c2a4d87854c92d1e814f43) · [Exact output](https://github.com/tharunekam/math-work/commit/4825ba7acc0a023420d05ef64e25f10a24b90cf5).

## Thirteen sites and the shape of possible exceptions

Fix one chord value outside the list. It occurs solely on the chosen ring; on that ring its graph has maximum degree two. Its unordered multiplicity is at most the number of ring sites and hence at most |A|. Any such values arising from different rings are distinct, since equal values would give an external witness on one ring.

Let B be the directions of the chosen ring, b=|B|. The exceptional ratios together with the identity form S=μ12 ∪ {primitive tenth roots}, of cardinality 16. If B gave at most one extra chord length, its quotient set U=B/B would lie in S plus at most two inverse elements, so |U|≤18. If b≥13 then 2|U|<3b. For completeness, for every u=a/b'∈U, the intersection of B/a and B/b' inside U has size at least 2b−|U|. It follows that more than b/2 elements z∈B satisfy uz∈B. For any u,v∈U this row and the corresponding row for v⁻¹ intersect, so uv=(uz)/(v⁻¹z)∈U. Hence U is a subgroup, necessarily μ_H with b≤H=|U|≤18. For H=13,14,15,16,17,18 the respective values of |μ_H ∖ S| are 12,12,12,12,16,12. Each exceeds two, contradiction. Thus two intrinsic chord values are rare globally.

Moreover, a ring with at least three sites and *no* nonexceptional chord must be contained in a rotated regular 12-gon: if the ratio u of two sites were primitive of order ten, a third would need to belong after normalization to S∩uS. For u running over primitive tenth roots each such intersection is {1,u}, directly in μ60. Therefore a configuration with at most one rare length has at most one ring whose directions are not of this exceptional form (for size two one may also have a primitive-tenth ratio), and every ring contains at most twelve sites. In this last conclusion the two hypotheses at the start of this note are essential.
