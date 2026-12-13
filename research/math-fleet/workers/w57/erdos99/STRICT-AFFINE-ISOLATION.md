# Strict affine isolation of every large original optimizer

2026-12-13, w57 support continuation, generation 5 observed. Written mathematics; no new Lean acceptance. This strengthens AFFINE-DIRECTIONS.md from a non-strict convex-hull intersection to a strict interior condition, by using the original two-direction obstruction. No claim to prove the unrestricted root.

## 1. Inputs and exact conclusion

Let A be an original globally diameter-minimizing n-point planar set of attained minimum separation one, D its diameter, n >= 1242. For each nonzero pair vector z, in complex coordinates let M(z)=z^2/|z|^2 in the unit circle. Let U and T be the finite sets of M(z) for unit pairs and diameter pairs respectively. Write P=conv U, Q=conv T.

Then 0 belongs to the ordinary two-dimensional interior of Q-P, the Minkowski difference. Equivalently, for every nonzero real linear functional l on the moment plane,
    max_T l > min_U l.
In particular, every nonsimilarity affine image of A with positive minimum separation, normalized to attain minimum separation one, has strictly larger diameter. This concerns ALL original optimizers, not just a contact-minimal or connected representative.

The only inherited nontrivial geometric input is the verified original chord-count theorem W57.ChordCount.exists_connected_core_with_many_diameters (source 4d4d51c452be24b16d749b9b1dd01d0c961268aa, receipt 31b57d561b04977bab5917ad9398cedf8ad277a4), plus the packing/determinant consequence recorded in DIAMETER-COUNT.md and AFFINE-DIRECTIONS.md. Here is a recap of the two-direction consequence. A separated set with only two unoriented unit directions is automatically triangle-free. If it is optimal, it has a unit-connected diameter-D subset with k >= D distinct unordered internal diameters. If the two contact directions of this subset are in a projective arc of width at most pi/3, orient all edges into that arc: indegree/outdegree each at most one by separation and triangle-freeness, and positive projection forbids cycles. The subset is a path, with strictly positive pairwise step inner products, so only its end pair is a diameter, contradicting D>1. Otherwise the two unoriented directions have smaller projective angle > pi/3 and <= pi/2. Their unit generators span a lattice of covolume >= sqrt(3)/2. All displacements of the connected subset lie in that lattice. The 2k oriented diameter vectors are distinct (two copies of the same vector force a cross pair longer than D). Three consecutive vectors have positive determinant at most pi^3 D^2/k^3 <= pi^3/D by angular-gap averaging. Every such nonzero lattice determinant has magnitude >= sqrt(3)/2, so D <= k <= 2 pi^3/sqrt(3) < 36, and integer k <=35. The inherited truncated Voronoi packing bound n <= pi/(2 sqrt(3)) (D+2)^2 <1242 now contradicts n>=1242. One direction is included in the path case. Thus NO original optimizer of this cardinality can have at most two unoriented unit directions.

## 2. Weak separation produces a forbidden exact optimizer

Suppose 0 is not in int(Q-P). By supporting/separating hyperplane for compact convex sets there exists a nonzero functional l on the real moment plane with max_T l <= min_U l. (The old affine test already gives 0 in Q-P; here weak separation, including equality, is essential.) Let a=min_U l and b=max_T l.

There exists a real symmetric traceless 2 by 2 matrix H with z^T H z/|z|^2 = l(M(z)): if l(x+iy)=h x+j y take H=[[h,j],[j,-h]]. For t>0 sufficiently small, G=I+tH is positive definite and 1+ta>0. Let L be the positive square root of G. Its directional squared ratio is 1+t l(M(z)). The normalized map F=L/sqrt(1+ta) has squared ratio (1+t l(M(z)))/(1+ta).

All old unit pairs have new squared length >=1, with equality exactly at l(M(z))=a. All old diameter pairs have new squared length <= D^2, with maximum D^2(1+tb)/(1+ta). All strictly inactive inequalities remain strict for sufficiently small positive t by finiteness and continuity (apply independently to every pair whose original length is >1 or <D). Thus F(A) has n points and minimum exactly one, and diameter <=D. If b<a it has smaller diameter, impossible. If b=a it is an EXACT global optimizer of the same diameter. Its unit pairs are precisely the old unit pairs on the level line l=a. A line meets a circle in at most two points, so these pairs had at most two unoriented directions, and an invertible linear map preserves that upper bound. This contradicts Section 1. Therefore weak separation is impossible, proving the stated interior condition.

Notice why this is stronger than the old affine test: equality of support values is excluded by a new-minimizer argument, not by pretending that a new triangle implies an original triangle. Here the new optimizer is forced to be triangle-free and to have at most two contact directions, an already excluded class. No transfer of a triangle back to A is needed.

## 3. Exact global distortion inequality

Define the strict directional margin eta(A)=min_{|e|=1} (max_{v in T} e dot v - min_{u in U} e dot u). This is positive by continuity on the compact unit circle and Section 2. Equivalently the closed disk of radius eta(A) centered at zero is contained in Q-P.

For any real linear map L with positive minimum separation on A, let lambda_plus >= lambda_minus >= 0 be the eigenvalues of L^T L. Its directional squared ratio is an affine function of M(z), constant part (lambda_plus+lambda_minus)/2, nonconstant part of norm B=(lambda_plus-lambda_minus)/2. For B>0 write this nonconstant part as B e dot M(z) with |e|=1. Set m=min_{p != q in A}|L(p-q)|^2, M=max_{p != q in A}|L(p-q)|^2. Then
    m <= min_U ratio <= lambda_plus,
    M >= D^2 max_T ratio >= D^2 (min_U ratio + B eta(A)) >= D^2 (m+B eta(A)).
Consequently
    diam(L(A)/sqrt(m))^2 >= D^2 [1 + eta(A)/2 * (1-lambda_minus/lambda_plus)].
The same inequality is trivial for B=0. Translation does not affect it. The estimate holds globally, not only for small shears, and even for a rank-one map whenever its restriction to A is injective. If two optimal configurations of the same cardinality >=1242 are affinely equivalent, they are similar (and their attained unit separation fixes the scale).

A usable exact lower certificate for eta is a proper crossing between a U-chord and a T-chord. Suppose they intersect at x, their unit directions in the moment plane are e,f, and their distances from x to their nearer endpoints are a,b>0. Then Q-P contains {s e + t f: |s|<=a, |t|<=b}. For every unit h, |det(e,f)| <= |h dot e|+|h dot f| by resolving e,f in the orthonormal basis h,h_perp. Hence eta(A) >= min(a,b)|det(e,f)|. Alternatively any common full-dimensional interior moment gives a positive disk certificate.

## 4. Limits and next direction

For a triangle-free optimizer the inherited chord count gives at least D diameter directions, hence Q has interior for D>2; Section 1 gives P interior. The strict support condition then implies int(P) intersects int(Q). This is a new necessary condition on original exact contacts, independent of the near-edge denominator matching. It eliminates all weakly separated moment patterns, including tangencies and affine flat directions, without a uniform gap assumption. It does not bound eta uniformly across n or across optimizer families. It does not exclude arbitrary triangle-free optimizers with overlapping moment interiors.

Possible next application: combine a local/patch affine flat direction with the original terminal constraints, rather than relying only on increasing density. The proof above uses a common global map; a patch map must explicitly check all crossing contacts and all original diameter pairs, so no local-to-global implication is claimed. The unrestricted root remains open.
