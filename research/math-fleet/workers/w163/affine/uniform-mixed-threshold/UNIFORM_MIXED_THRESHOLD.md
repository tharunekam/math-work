# Uniform first-moment threshold for all balanced mixed witnesses

W163 research only. Let V=F_2^m. The old template assigns independent fair bits to each binary direction plane, and an independently sampled fair graph on V supplies the mixed plane bits in the one-dimensional lift. A compatible set means that the sum of its four triangle labels on every tetrahedron vanishes. A balanced witness consists of r distinct vertices in each half, with completely arbitrary lower and upper sets A,B (not necessarily equal or periodic).

**Theorem.** For every fixed epsilon>0, as r tends to infinity, if
    m <= (1-epsilon) 2r^2/(3 log_2 r),
then with probability 1-o(1) there is no balanced compatible mixed witness of size 2r. The failure probability is exp(-Omega_epsilon(r^2)). For dyadic r=2^d this matches the earlier sharp diagonal affine-flat existence threshold from independent-lift-threshold, namely m~2r^2/[3(d+1)]. Thus optimizing arbitrary balanced additive shapes cannot lower its leading threshold. No conclusion for all unbalanced witnesses or adversarial template distributions is claimed.

For graph-only *possible patterns* (some old template chosen to fit the graph), all diagonal shapes, even with arbitrary relative translation and growing quotient dimension, have no compatible witness below m <= (1-epsilon)r^2/(2 log_2 r), with the same exponential error. This too is sharp along dyadic r by the earlier affine graph-only theorem. The all-balanced graph-only bounded-cross-doubling intermediate regime is not settled here.

## Conditional graph rank and image degree

Translate the two sets separately so that 0 is in each; write S=A+B, N=|S|, K=N/r, L=log_2 r, s=dim span(A union B). Relative translation still has to be counted. Let E be the number of edges of the image graph on S, with edges (a+b,a'+b) and (a+b,a+b') whenever endpoints differ. It is connected, as an image of the connected Cartesian product of two complete graphs.

For any fixed old labels, subtract two compatible mixed assignments. Their triangle difference is zero on old triples and has zero tetrahedron sums, hence is the triangle coboundary of a symmetric edge primitive by anchoring at a vertex. Switch the primitive separately on the two halves to make all intra-half edges zero (zero triangle sums there imply a cut). Write its cross-half value p(a,b). Each image edge difference is the sum of the two corresponding p values. If a+b=a'+b', the opposite corner sums also coincide in characteristic two. All four product-grid edges of that rectangle have the same image edge, so p(a,b)=p(a',b') and p(a,b')=p(a',b). Thus p descends to a vertex potential on S. The difference graph is a cut; conversely any cut gives a homogeneous solution. There are at most 2^(N-1) compatible assignments for fixed old bits, giving conditional rank E-N+1 (or zero solutions). This argument does not assume sum-map injectivity.

For each z=a+b in S, let r_z count its decompositions. Its image degree is at least |(A+b) union (a+B)|-1=2r-r_z-1; intersection points are in bijection with decompositions of z. Sum over z, using sum r_z=r^2:
    2E >= N(2r-1)-r^2.
Consequently the joint compatible-event negative log probability R obeys
    R >= (K-1/2)r^2-(3/2)Kr+1.       (1)

## A new elementary span bound for arbitrary cross sumsets

Choose an independent basis of the joint span from A union B and assign each basis vector to a set containing it. Let I,J be the basis directions assigned to A,B respectively. View the joint span as a binary cube in this basis. Since 0 is in both sets, S contains A,B. For every direction in J all edges (a,a+e) with a in A lie in S. At most one edge is double-counted for each internal edge of A in that direction. The analogous statement holds for B and directions I, and these two direction collections are disjoint. Therefore
    e_cube(S) >= r s - e_cube(A) - e_cube(B).
The elementary cube edge-isoperimetric bound e_cube(X)<=|X| log_2 |X|/2 now yields
    s <= L + (K/2) log_2(Kr).          (2)
For completeness, split a cube set on one coordinate into sizes u<=v. At most u cross edges occur, and induction gives the bound by binary entropy H_2(u/(u+v))>=2u/(u+v), from concavity between 0 and 1/2. This establishes (2) without assuming either set has low internal doubling.

For bounded K a stronger span bound follows from Green–Tao, Freiman's theorem in finite fields via extremal set theory, Combin. Probab. Comput. 18 (2009), doi:10.1017/S0963548309009821, https://arxiv.org/abs/math/0703668 (span size <= 2^(2K'+O(sqrt(K') log K')) |Q| for doubling K'). Indeed |A+A|,|B+B|<=K^2 r: fix one representation x=a_x+a'_x of each x in A+A; the map (x,b)->(a_x+b,a'_x+b) into S squared is injective. Apply symmetrically. For Q=A union B, |Q+Q|<= (2K^2+K)r and |Q|>=r. Hence bounded K gives s=L+O_K(1).

If K>=3/2, (1) and these two span estimates imply uniformly
    R >= (1-o(1)) r^2 (s+1)/L.       (3)
To see uniformity, for any sequence of shapes extract a subsequence with K bounded, or K->infinity. For bounded K, s=L+O(1) and K-1/2>=1. For divergent K, K<=r and (2) implies (s+1)/L<=1+K+1/L, so the ratio in (3) has lower limit at least one by (1). This is the missing large-span control; the quadratic-in-K Ruzsa triangle bound alone would leave a broad intermediate regime.

## Small cross doubling forces a common subgroup

Suppose K<3/2. For d=a+a' in A+A, the subsets B+a,B+a' of S each have size r, hence |B intersect (B+d)|>=2r-N>r/2. In particular A+A subset B+B, and symmetrically equality. Write H for this common difference set. For d,e in H, the two subsets A intersect (A+d), A intersect (A+e) of A each have size >r/2; their intersection witnesses d+e in H. Thus H is a subgroup. Summing |A intersect (A+d)| over d in H gives r^2, so |H|<2r. The normalized sets are in H and each has more than half its size; A+B=H. In particular N=|H|<3r/2 and s=log_2 N=L+O(1). Both sets have density >2/3.

The image graph is complete: for z in H and nonzero d in H, |A intersect (A+d)|>=2r-N, and the set z+B has size r. Their sizes sum to >N, so choose a in the intersection, then z=a+b and z+d=(a+d)+b. Thus E=N(N-1)/2.

Every direction plane of H is represented by a triple of A. More quantitatively, partition H into cosets of a given 2-plane. At least (r-N/2)/2>r/8 cosets contain at least three points of A, since other cosets contribute at most two and every coset at most four. Select one pair from a triple in each such coset, obtaining >r/8 disjoint pairs for that plane. A random anchor subset T of A with independent inclusion probability u=sqrt(32 ln(r)/r) (for large r) misses all these pairs with probability <=exp(-r u^2/8)=r^-4. There are fewer than r^2 planes. Markov's inequality also gives |T|<=2ur with probability at least 1/2. Some T thus contains two vertices of a representing triple for every plane.

Let c_A be the dimension of compatible old direction labels on A. The anchored symmetric edge primitive g of any such label vector determines it by triangle sums. Knowing all g edges incident to T determines every direction label using the chosen triples, so
    c_A <= r |T| <= 2 sqrt(32) r^(3/2) sqrt(ln r) = o(r^2).
This is uniform in dense A and does not presume a direction-edge coboundary representation, which fails for general sets. Since all P_H=(N-1)(N-2)/6 old planes are represented and independently sampled, old compatibility costs P_H-c_A bits. Combine with the conditional graph rank to get
    R >= P_H-c_A + N(N-1)/2 - N + 1
      = (2/3)N^2 - o(r^2)
      >= (2/3-o(1)) r^2(s+1)/L.    (4)

## Count all normalized shapes, not only fixed ones

A basis in V has at most 2^(ms) ordered embeddings. The two normalized r-sets inside that span have at most 2^(2rs) choices; the relative shift of the upper half contributes 2^m choices. Common translation of both halves leaves all direction labels and image edge locations unchanged. Thus the number of distinct events at span dimension s is <=2^[m(s+1)+2rs]. We have ceil(L)<=s<=2r-2. Equations (3),(4) give R>=(2/3-o(1))r^2(s+1)/L uniformly. In the stated dimension range the entropy 2rs is o(r^2(s+1)/L), so each s contributes at most 2^[-c_epsilon r^2(s+1)/L]. Summing O(r) values proves the asserted exponential bound. This argument covers any A,B of equal cardinality, including all relative translations, dependent quotient shapes, and no common stabilizer. Along dyadic r the independent-lift-threshold theorem supplies the upper-side existence. At nondyadic r we claim only the exclusion bound.

## Graph-only diagonal shapes: exact rank and uniform bound

For arbitrary A of size r let t=|A+A|-1, p=#represented direction planes, c=compatible-label dimension. The diagonal lift A x F2 represents t+4p planes (one old copy and three nonzero height lifts of each old plane, plus t rank-one planes containing the vertical direction). Its compatible dimension is c+t: choose arbitrary compatible old z and rank-one labels ell(d); a tetrahedron with a vertical duplicate forces the mixed label for singleton upper vertex x and lower y,z to be old(x,y,z)+ell(x+y)+ell(x+z). Conversely if g is any symmetric pair primitive of the old labels, the primitive h((x,i),(y,j))=g(x,y)+(i+j)ell(x+y), extended by zero on vertical edges, realizes these formulas. They depend only on the lifted plane. Projection to mixed labels is injective because any old triple extends with an upper vertex to a tetrahedron. Thus joint rank 4p-c and graph-only possible-pattern rank G=3p-c.

For each of the t directions choose a realizing pair; the r-2 other vertices yield planes containing that direction, each plane accounting for at most two vertices. Summing over directions counts each plane three times, proving 6p>=t(r-2). Always c<=p. If K=|A+A|/r>=3/2, then G>=2p>=(Kr-1)(r-2)/3. Green–Tao gives s<=L+C K for an absolute C (the displayed error is O(K) for K>=1), so uniformly G>= (1/2-o(1)) r^2(s+1)/L, since K/(L+CK+1) is increasing for K>=3/2. If K<3/2, the subgroup/dense-anchor argument above gives p=(N-1)(N-2)/6 and c=o(r^2), again G>=(1/2-o(1))r^2(s+1)/L. The same counting proof gives the graph-only exclusion threshold for all diagonal shapes.

The next open regimes are unbalanced split sizes, graph-only patterns for arbitrary balanced pairs with bounded cross doubling >=3/2, and genuinely adversarial high-dimensional old templates. These exclusion results characterize a random-model boundary; they do not raise the deterministic Ramsey exponent or decide Erdos161(i). The full analytic proof is not a kernel-verified Lean theorem; the accompanying pinned helper workflow checks only small identities and a finite obstruction. Prior methods: cube edge isoperimetry, Green–Tao's finite-field Freiman theorem, and the earlier collision-grid and independent-lift results. No external novelty or prize claim.
