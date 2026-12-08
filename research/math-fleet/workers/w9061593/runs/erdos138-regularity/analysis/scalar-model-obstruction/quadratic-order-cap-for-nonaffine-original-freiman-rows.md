# A nonaffine order-h Freiman row has density at most about 2/[h(h+1)]

Let p be prime, h≥2 an integer, and f:R→F_p a genuine Freiman homomorphism of order h on R⊂F_p. If no single scalar-affine field formula agrees with f on all of R, then
  binom(h+1,2)|R| ≤ p+h²−1.
Equivalently, exceeding this explicit density cap forces exact global scalar affinity of the entire original row. For h=6 this is 21|R|≤p+35 on every bad row; at h=12 it is 78|R|≤p+143. This is quadratic in the order, improving the previous linear-in-order cardinality consequence of iterating the difference map. The order dependence is optimal up to an absolute constant, already for true digit rows. These are unconditional original-field statements, with no density-uniformity assumption.

## Compress the actual marked graph without introducing a field wrap

Put Γ={(x,f(x)):x∈R}⊂F_p². The projection onto the first component is injective on hΓ: equal first components are exactly two equal original h-sums (including repeated marks), and the genuine Freiman law supplies equal output components. Hence |hΓ|≤p. Nonaffinity implies the graph is not collinear; a vertical line cannot contain two graph points. Translate and apply an invertible affine linear transformation to send a noncollinear triple to (0,0),(1,0),(0,1). This preserves all sumset cardinalities. The original 1D projection need not be used again.

For a set B⊂F_p² vertically compress each fiber above x into the initial ordinary interval [0,m_x) of residues, where m_x is its true cardinality. At a fixed first coordinate of hB, for every occupied h-tuple of x coordinates the Cauchy–Davenport bound gives at least min(p,Σ_i m_(x_i)−h+1) second coordinates. The corresponding compressed summand intervals have as their sum exactly an initial interval of that many residues, or the whole field. All such intervals are nested, so their union has size their maximum and never exceeds that of the genuine h-sum fiber. Thus vertical compression does not increase |hB|. The identical argument works for horizontal compression. Apply first the vertical and then the horizontal compression. Vertical nesting of row sizes ensures that the final set A is an ordinary two-coordinate downset in {0,…,p−1}². The three basis-triangle points survived: the original zero column had at least two sites, and there were at least two occupied columns; after vertical compression rows 0 and 1 have respectively at least two and at least one occupied site. Horizontal compression consequently retains all three points. In particular A is still noncollinear and |A|=|Γ|.

Crucially, hA has NO coordinate wrap when lifted to ordinary integer pairs. If h max{x:(x,y)∈A}≥p, then the whole cyclic horizontal axis lies in hA: the row down to the origin contains every (t,0) from 0 through its maximum. The point (0,1), padded with h−1 origins, supplies a further element. This contradicts |hA|≤|hΓ|≤p. The same holds in the vertical coordinate. Thus the lifted ordinary hA has exactly the field cardinality, with both coordinate maxima below p. This argument is the transfer from the genuine prime field; applying a Euclidean estimate to a modular graph without this step would not give the claim.

## An elementary planar lower estimate

Let N=|A| and use a straight-line triangulation of its convex hull with ALL N points as vertices, subdividing collinear edges at any listed points. Such a triangulation follows by successively inserting points into their containing faces or edges. If B is the number of boundary vertices including collinear ones, Euler's relation and triangle-edge incidence give E=3N−B−3 edges and T=2N−B−2 triangles.

In the h-dilated triangulation count points of the ordinary h-fold sumset. Each vertex contributes h copies of itself. Each open edge gives h−1 points by using positive endpoint multiplicities totaling h. Each open triangle gives binom(h−1,2) points from three positive multiplicities totaling h (zero if h=2). Positive barycentric coordinates distinguish the points on each face; the different relative interiors are disjoint. Consequently
  |hA| ≥ N+(h−1)(3N−B−3)+binom(h−1,2)(2N−B−2)
       = h²N−binom(h,2)B−h²+1
       ≥ binom(h+1,2)N−h²+1.
Together with the actual compressed upper bound p this proves the statement. The Euclidean bound is the planar specialization of the Matolcsi–Ruzsa multiple-sumset theorem; the displayed triangulation proof suffices here.

## Sharp order and actual physical model consequences

For arbitrary h≥2 and large N let M=hN, take a prime 2h²N²<p<4h²N² and use R={a+Mb:0≤a,b<N}. Its physical density exceeds 1/(4h²). Every h-sum has low part at most h(N−1)<M, and its entire unreduced integer sum is below p. Thus the high digit f(a+Mb)=b respects every genuine additive h-relation. If it were affine its values at 0 and 1 would force it to be identically zero, contradicting f(M)=1. Hence an O(h⁻²) density cap is the correct general order.

The same cap holds for vector output into any F_p-vector space. If a vector map is not affine, choose two distinct original inputs and their unique vector-affine interpolant. At a third genuine point the error is a nonzero vector. A linear functional nonzero on that error gives a scalar nonaffine order-h map on the SAME original row. There is no output-dimension loss.

For the dense-mark alternatives, let c_h=(p+h²−1)/(binom(h+1,2)p). For each original axis the ambient mass of marks lying on any bad h-Freiman row is at most c_h. Thus, if S⊂F_p^n has density d, the ambient mass of sites with at most b bad directions is at least d−n c_h/(b+1). Every one of these sites falls within the corresponding bounded-bad-direction physical modeling argument. In particular, with h=6 the single-row affinity threshold drops to (p+35)/21 genuine sites, while separate multi-axis synchronization still has its independently sharp exact all-mark conditions.
