# One site outside the planar diameter graph, odd cardinality at least seventeen

Let S be a set of n=2t+1≥17 distinct Euclidean points. Suppose exactly one site X is not an endpoint of a diameter edge. Then at least two positive distances each occur on at least one and at most n unordered pairs. This proof uses no arithmetic hypothesis on the coordinates.

Let D be the diameter, V=S∖{X}, and M=|V|=2t. For each 0<r<D its distance graph on V has maximum degree two, by the semicircle argument in incidence/real-metric-orders/twenty-five-norm-phase/MATCHED-ENDPOINT-DEGREES.md. The diameter graph on V has at most M edges by the planar diameter-edge theorem of Hopf and Pannwitz, so D is rare in S as well.

Suppose all H non-diameter lengths are abundant. Put e_D for the number of diameter edges. Since every point in V has a diameter neighbor, e_D≥t. Counting pairs in S therefore gives H≤floor((binom(n,2)−t)/(n+1))=t−1. If H≤t−2, every point in V would have at most 2t−4 non-diameter neighbors in V and hence at least three diameter neighbors there, contradicting e_D≤M. Thus H=t−1. Since H(n+1)=2t²−2 and binom(n,2)=2t²+t, one also has e_D≤t+2.

The sum of the diameter degrees in excess of one is 2(e_D−t)≤4. At most four points of V have diameter degree greater than one. Call the others regular. At each regular point every one of the H non-diameter lengths occurs exactly twice in V, since 2H=M−2 and the remaining nonself neighbor is its unique diameter mate. In particular the regular points have the identical multiset of squared distances to V.

## Radial moments

Put the centroid O of V at the complex origin. The sum of squared distances to V equals M|z|²+Σ_(w∈V)|w|². Thus all regular points have the same radius ρ>0. There are at least M−4≥12 such points. For each integer k=1,...,5 the function

F_k(θ)=Σ_(w∈V) |ρ exp(iθ)−w|^(2k)

takes one constant value on all their angles. It is a trigonometric polynomial of degree at most k. After subtracting that constant and multiplying by exp(ikθ), it is an ordinary polynomial in exp(iθ) of degree at most 2k≤10. Its more than ten distinct roots show that F_k is constant everywhere.

For j≥1 and m≥0 with j+m≤5, it follows that

Σ_(w∈V) conjugate(w)^j |w|^(2m)=0.

Here are the triangular coefficient details. Expand (ρ²+|w|²−ρ exp(iθ) conjugate(w)−ρ exp(−iθ) w)^(j+m). In the coefficient of exp(ijθ), select j+p positive exponential factors and p negative ones, where 0≤2p≤m. After factoring out conjugate(w)^j and the nonzero scalar (−1)^j ρ^j, the p=0 term contributes a positive binomial coefficient times (ρ²+|w|²)^m. For p≥1 the dependence on u=|w|² is a scalar times u^p(ρ²+u)^(m−2p), of degree m−p<m. Consequently the entire coefficient is a sum of conjugate(w)^j times a degree-m polynomial in |w|² whose leading coefficient is nonzero. Its vanishing gives the desired moment successively for m=0,1,... at each fixed j.

## The four possible exceptional points

Suppose a positive radius R≠ρ occurs, with k points of V on that circle. Those k≤4 points are all exceptional. Besides this radius there are at most 5−k other positive radii, counting the main radius and at most 4−k further exceptional points. For j=1,...,k, multiply conjugate(w)^j by the polynomial in |w|² that equals one at R² and zero at the squares of all those other positive radii (Lagrange interpolation). Its degree is at most 5−k, so all of the resulting moments vanish by j+(5−k)≤5. A possible point at the origin contributes zero. This proves that the first k complex power sums of the k nonzero numbers conjugate(w) on the radius-R circle vanish. Newton's identities in characteristic zero imply that their kth elementary symmetric function vanishes, contradicting their nonzero product.

Hence all nonzero points of V lie on the main circle. The origin cannot itself be a diameter endpoint: if it were, D=ρ because every other endpoint is on the radius-ρ circle. For any such endpoint z, however, Σ_(w∈V)|z−w|²=Mρ²+Σ_(w∈V)|w|²>Mρ², while each of these M terms is at most D²=ρ². This contradiction proves that every point of V lies on the circle.

## Counting incidences at the exceptional site X

If X is not the center, any positive-radius circle centered at X meets the circle of V in at most two points. Thus each non-diameter hue has at most M witnesses in V and at most two edges from X. Its abundance requires M+2 witnesses, so exactly two edges from X have each hue. Every edge from X is non-diametral because X has no diameter mate. This accounts for only 2H=M−2 of its M edges, a contradiction.

If X is the center, all edges from it have one length. At least one other non-diameter length exists since H=t−1≥7, and that length occurs only within V, hence at most M times. This again contradicts abundance.

This is an ordinary proof independent of a residue place. The complete moment argument has not been checked in Lean.
