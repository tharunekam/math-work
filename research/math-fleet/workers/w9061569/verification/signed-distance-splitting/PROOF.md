# W9061569 independent signed-distance splitting investigation

Scope: independent research branch, based at 4369f8bee8967cd2015600508940c1a0bcbde548. Registry revision 6547 shows the live G24 owner and an updated lease. The main branch has concurrent leaf-star second-step work; this note takes a disjoint regular / signed-distance spectral obligation and does not change the owner checkpoint. Erdős 552(ii) remains open.

## 1. Trace splitting for the signed-distance matrix

Let G be a simple C4-free d-regular graph, on N vertices. A is its adjacency matrix, L the graph of distinct pairs with no common neighbor, J the all-ones matrix, and F=L-A. Thus
$
 A^2=(d-1)I+J-L,\qquad A^2+A=(d-1)I+J-F.
$
F is an integral symmetric matrix with entries 0,+1,-1. Its negative entries are exactly the edges belonging to a triangle; its positive entries are nonedges of G with no common neighbor. For triangle-free G, F is exactly the graph of pairs at distance at least three (including infinity). Its row sum is h=N-1-d^2. Write R=max_v sum_u |F_{vu}|; if q_v counts triangle edges through v, R=h+2 max_v q_v. The completion of the square is
$
 B=2A+I,\quad B^2=(4d-3)I+4J-4F.
$
Both F and B preserve the rational subspace W=1^perp and commute there. On W, tr B=N-2d-1.

Let f run through the distinct monic rational irreducible factors of the characteristic polynomial of F|W. Put K=Q[X]/(f), lambda=X mod f, W_f=ker f(F|W), m_f=dim_K W_f. This is a K-vector space since F is symmetric (semisimple). B is K-linear on it and B^2=(4d-3-4lambda)I. Call f *split* if 4d-3-4lambda is a square in K (zero allowed). Otherwise K[T]/(T^2-(4d-3-4lambda)) is a field acting on W_f. In a basis over this quadratic extension, each two-dimensional K-block of B has trace zero; the rational trace is also zero and m_f is even. This proves a trace restriction, not just an even-multiplicity restriction.

Set S=sum_split deg(f)*m_f. All eigenvalues of F lie in [-R,R] by the symmetric row-sum bound. Each eigenvalue of B|W therefore has absolute value at most sqrt(4d-3+4R). All rational trace comes from the split sectors. Consequently
$
 N-2d-1 \le S\sqrt{4d-3+4R}.
$
This is valid without assuming triangle-freeness. The condition is effectively exact: for monic f of degree k, the monic polynomial g(T)=(-4)^k f((4d-3-T^2)/4) is irreducible precisely when f is nonsplit (degree 2k). In the split nonzero case it has two distinct degree-k factors. A weaker fast test is that the field norm of 4d-3-4lambda must be a square integer if f splits. A square norm is not sufficient: d=6, f=X^2-26 gives irreducible T^4-42T^2+25 (synthetic factor test, not an asserted graph).

At fixed-offset Ramsey orders N=(d+j)^2+floor((d+j)/2)+eta, h=(2j+1/2)d+O_j(1). Since R<=h+2d, the split dimension for arbitrary regular graphs is at least (1/(2 sqrt(2j+7/2))-o(1))d^(3/2). For triangle-free regular graphs R=h, giving (1/(2 sqrt(2j+3/2))-o(1))d^(3/2). The signed matrix is not the ordinary leave; this is independent of W103 rounded-cut tests and the earlier unshifted eigenspace parity. Spectral polynomial methods for ordinary excess graphs are established in the degree/girth literature; see Delorme and Pineda-Villavicencio, *On Graphs with Cyclic Defect or Excess* (2010), https://doi.org/10.37236/415. The quantitative split-mass, signed/irregular extension and Ramsey-band statements here have not been exhaustively checked for prior publication.

## 2. Irregular version

Let d>=1 be the minimum degree, D the maximum, g_v the degrees, ell_max the maximum leave degree. The exact identity is A^2=diag(g-1)+J-L. With F=L-A, define C=F-diag(g-d)-J. Then C=(d-1)I-A^2-A commutes with B=2A+I and B^2=(4d-3)I-4C. Use all of Q^N rather than 1^perp; tr B=N. The same field argument shows only split factors of C contribute trace.

For x perpendicular to 1, x^T A^2 x <= (D-1+ell_max)||x||^2. Indeed the J term vanishes and the symmetric L has operator norm at most ell_max. By the min-max principle on A^2, all but one adjacency eigenvalue (choose a Perron eigenvalue) have modulus at most sqrt(D-1+ell_max). The possible exceptional B eigenvalue is at most 2D+1; each other eigenvalue is at most 2sqrt(D-1+ell_max)+1 in absolute value. Thus if S is the full split dimension of C,
$
 N\le 2D+1+ S(2\sqrt{D-1+ell_{max}}+1).
$
The bound permits the exceptional sector to be counted twice and so requires no assumption that its irreducible factor is split. At the fixed-offset orders, D<= (N-1)/(d-1)=d+O_j(1) for d>=2 from the disjoint two-walk count at a maximum-degree vertex, and ell_max<=N-1-d(d-1). Hence the split dimension is again of order at least d^(3/2), with coefficient 1/(2 sqrt(2j+5/2)). This is a necessary condition on the corrected signed-distance matrix, which depends on the original adjacency and degree surpluses; it is not an obstruction depending solely on an arbitrary prescribed L.

## 3. Exact clique-distance classification at both Ramsey bands

In the nearest-square band, the triangle-free case does not require an extra regularity hypothesis. If a C3,C4-free graph has minimum degree d and a vertex of degree D, the radius-two tree at that vertex gives N>=1+dD. At N=d^2+floor(d/2)+eta with eta in {0,1}, this excludes D>=d+1 for d>=2. Thus the following classification at j=0 also covers arbitrary minimum-degree triangle-free witnesses.

Suppose now that G is regular and triangle-free and F is a union of cliques of size s>=2. Its common row sum h=s-1, so N=d^2+s. Write r=N/s. Within each F clique, there is no original edge and no original common neighbor. Between two such cliques, every vertex has at most one neighbor in the other. As A commutes with F, the space of vectors constant on each clique is invariant (it is the h-eigenspace of F). Thus the quotient Q of A on clique constants is a symmetric 0/1 loopless matrix with row sum d: between any two cliques either no edge or a perfect matching. In particular r-1>=d and d^2=s(r-1), so s<=d.

The complementary contrast space has dimension M=r(s-1)>0. Since both A and its quotient Q have trace zero, the restriction of A to this contrast space has trace zero. There F acts as -I, giving A^2+A=dI. If 4d+1 is nonsquare, the two roots of X^2+X-d have equal rational multiplicities and their total trace is -M/2, a contradiction. Hence 4d+1=(2t+1)^2, d=t(t+1) is even. The trace equation t a-(t+1)(M-a)=0 forces (2t+1)|M (explicitly M=(2t+1)(2a-M)).

At N=(d+j)^2+floor((d+j)/2)+eta and d>=4, all j>=1 have s=N-d^2>d and are excluded. For j=0, d even and eta=0, s=d/2, r=2d+1. The exact identity 16M+9=(4d+1)(4d-7) implies (2t+1)|9, so t=4, d=20, N=410. For eta=1, s=d/2+1, and s|d^2=4(s-1)^2 implies s|4. With d>=4 this forces s=4,d=6,N=40. Thus the only necessary profiles at both bands for d>=4 are (d,N,s,r)=(20,410,10,41) and (6,40,4,10). The first is unresolved, the second is genuinely attained: deleting an induced Petersen graph from the Hoffman-Singleton graph gives the 6-regular 40-vertex cage, and its distance>=3 graph consists of ten K4s (verified by exact adjacency calculations). The six-cycle is a smaller genuine positive control. The 6-cage construction is known (see the cage tables at https://jaanos.github.io/tables/graphs/cages/cages.html); no novelty claim for that graph.

## 4. Robust extension to nearly clique distance components

Still take G regular and triangle-free. Let d=t^2, t>=1. Call a component of F good when its order s_i satisfies e_i=s_i-1-h>=0, e_i<t, and its complement within the component has integral adjacency spectrum. This includes cliques, cocktail-party components, and many other bounded-degree integral complements, with the allowed complement degree growing as sqrt(d). The complement is e_i-regular. On its internal contrast space, each F eigenvalue is an integer l between -e_i-1 and e_i-1. The number 4t^2-3-4l is strictly between (2t-1)^2 and (2t+1)^2 and differs from (2t)^2 modulo four, so is nonsquare. The whole contrast space lies in nonsplit sectors of F|W (even if its eigenvalues occur also in other components).

If g is the number of vertices in good components and c their number, their contrast dimension g-c is at most N-1-S. The previous bound gives
$
 N-g\ge 1+rac{N-2d-1}{sqrt{4d-3+4h}}-c,
 qquad cle N/(h+1).
$
For each fixed j and eta, along d=t^2 tending to infinity at the Ramsey orders this proves that at least (1/(2sqrt(2j+3/2))-o(1))d^(3/2) vertices must lie outside these components. It excludes all but O(d) vertices in bounded-excess integral-complement components, not just exact clique partitions. It does not exclude unrestricted connected F or other general witnesses.

## 5. Infinite separating family for the shifted equation

For each d=36k+14, k>=0, prescribe F to be r=2d+1 cliques of size s=d/2, so N=d^2+d/2. Define H=(4d-3)I+4J-4F. Its three eigenvalues are (2d+1)^2 (multiplicity 1), q0=2d+1 (multiplicity 2d), and q1=4d+1 (multiplicity r(s-1)). All are positive. The latter multiplicities are even since d=2 mod 4. Moreover q0=2 mod 3 and q1=3 mod 9, so neither is a square. H has square integer determinant and even nonsquare eigenvalue multiplicities. It admits a rational root with the correct row and column sums: take principal root 2d+1 and pair rational basis vectors in each remaining eigenspace into companion blocks [[0,q],[1,0]]. The rational basis spaces are orthogonal to 1, so the row and column conditions both hold. But every rational square root commutes with H and has zero trace on its two nonsquare sectors, hence total trace +/- (2d+1), not N. This excludes even nonsymmetric rational roots with the trace required of 2A+I.

For d=14, N=203, the independent audit verifies a full rational basis of rank 203 modulo 101 and the exact square identity on every basis column. This is a prescribed signed-distance matrix, not a prescribed ordinary leave or actual graph. No claim that it satisfies W103 cuts or the earlier ordinary Gram-factor tests.

## 6. Verification and limits

The 8 arithmetic/matrix-ring auxiliary declarations in regular/SignedDistanceSplitting.lean were accepted on the first strict pinned run 49003005988, job 150723964097. Source sha256 691702561dae642deaf0dc3072a7a3bb1326fe013b8fc5c626261631b5fa7b5f. This formalizes completion of the square, trace-mass arithmetic, integral square-gap, contrast divisibility and both nearest-band arithmetic classifications; full field/graph extraction and limits remain mathematical.

The independent exact Python audit tested 138 actual graph controls, including 108 irregular graphs, 7 signed regular graphs, a signed nearest-band control and the 6-cage. There were 27 nonsplit and 414 split factor ledgers, 583220 square-gap checks, 139958 clique-band profiles, and 101 separating progression checks. Two executions were byte-identical. Source SHA256 251b70b13016a2db549806be5d3cb8e378030ac8bb1a87362af03637777c79d6 and result SHA256 bf25ec2562a22f57e6775a47f754a5dd45261a0cbe6907e229be1a428899db9d. No large actual near-band witness, no universal forbidden orders, no proof-only prize submission. Novelty beyond the inspected checkpoints is not certified.
