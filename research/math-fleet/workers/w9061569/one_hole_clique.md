# One-hole saturated leave-clique packing: forced square degree and unique reversal edge

Continuation of G23 near_clique_packing.md, but a new independent graph/trace obstruction, not a replay of the residue bound. W103 rounded cuts and W18 centered estimate retain their attribution. No use of the adjacent BipartiteLeaveDefect result or the disjoint G43 additive repair support.

## Theorem
Suppose G is a simple C4-free graph of minimum degree d >= 4 on N=d^2+1 vertices, and its leave (pairs with no common original neighbor) contains d pairwise disjoint size-d cliques T_i. Write z for the sole uncovered vertex. Then G is regular, N_G(z)=N_L(z), and
    d = s^2+1, with s an odd positive integer (necessarily s>=3).
In particular d is even and d=2 mod 8. The canonical cross-leave matching of these cliques contains exactly one original edge. These are necessary conditions, not a construction for passing d and not a universal Ramsey forbidden-order theorem.

## Actual graph packing and regularity
For v in T_i, ell_v >= d-1 and ell_v = N-1-sum_{w~v}(deg(w)-1) <= d^2-(d-1)deg(v). Thus deg(v)=d, since deg(v)>=d+1 would give ell_v<=1<d-1. Each vertex has at most one original neighbor in each T_i, so deg(z)<=d and hence equals d. The graph is regular and L is d-regular.

Write A for the original adjacency, L for the leave adjacency, J for the all-ones matrix, and H_i for the complement of the disjoint union of original neighborhoods of vertices in T_i. H_i is a singleton since d*d=N-1. A1_{T_i}=1-1_{H_i}. Each x in X=N_G(z) is in exactly one T_i, and has d-1 neighbors among the d cells; all other vertices have d such neighbors. The d holes are therefore distinct and partition X. Since A^2=(d-1)I+J-L, for every i,
    L1_{T_i}=(d-1)1_{T_i}+A1_{H_i}.
In particular z has exactly one leave neighbor y_i in T_i. For i!=j, the number of common-neighbor middle vertices meeting both cells is N-2=d^2-1, each yielding a distinct endpoint pair by C4-freeness. Thus there is exactly one cross-leave edge between T_i and T_j. Since each vertex of T_i has exactly one external leave neighbor, the leave is canonical: y_i is the spoke joined to z, and each other vertex in T_i is labelled (i,j), j!=i, with external leave partner (j,i). All intra-cell leave edges occur. Put Y={y_i}=N_L(z).

## Commutation rigidity
Since L1_Y=d e_z+1_{V minus (Y union {z})}, we have
    [L^2+L-(d-1)I] e_z=1.
A commutes with L (regularity and the adjacency square identity), so applying A gives
    [L^2+L-(d-1)I] 1_X=d 1.
The set X has one vertex x_i per T_i and is independent in L, because every pair shares z in G. Let b=|X intersect Y|, and let c_i count the vertices of T_i externally matched to a member of X by a cross-leave edge. Then sum_i c_i=d-b; no such endpoint is in X or Y. For any v in T_i not in X, (L1_X)_v is 1 plus the indicator of such an external match. Thus the contribution to (L^2 1_X)_{x_i} from T_i is d-1+c_i; its external partner contributes b if x_i=y_i and 2 otherwise. The preceding polynomial equation, at x_i, requires (L^2 1_X)_{x_i}=2d-1. Hence c_i=d-b for b cells, and c_i=d-2 for d-b cells. Summing,
    d-b=b(d-b)+(d-b)(d-2),
or (d-b)(d+b-3)=0. Since d>=4, b=d and X=Y. This calculation handles possible triangles at z before excluding them. In particular z lies in no original triangle.

## Exact spectral blocks of the canonical leave
The rational space splits into the following orthogonal L-invariant pieces. The trivial space W=span(1,e_z,1_Y) has dimension 3, and L has characteristic polynomial
    (lambda-d)(lambda^2+lambda+1-d).
For the standard label space (sum-zero x in Q^d), the functions f(i,j)=alpha*x_i+beta*x_j, f(y_i)=gamma*x_i, f(z)=0 give 3(d-1) dimensions, with the same 3-by-3 block on each label coordinate:
    [[d-2,0,1],[1,-1,0],[d-1,-1,0]].
Its characteristic polynomial is (lambda+1)^3-d*(lambda+1)^2+1.
The remaining pieces are symmetric and antisymmetric arrays f(i,j) with zero row sums and vanishing spoke and z coordinates. They have dimensions d(d-3)/2 and (d-1)(d-2)/2, and L acts as 0 and -2, respectively. Indeed zero row sums make L act as transpose minus identity. For the symmetric row-sum map rank is d, since a linear dependence would require c_i+c_j=0 for every i!=j; for the antisymmetric map the rank is d-1 by the differences of coordinate vectors. These dimensions sum to N, and the standard vectors are independent because d>=3.

For d>=4, the four pieces are spectrally disjoint: the standard polynomial at 0,-2,d gives 2-d,-d,(d+1)^2+1 respectively, all nonzero. Modulo lambda^2+lambda+1-d its remainder is d(2-d) (use lambda(lambda+1)=d-1). The quadratic at 0,-2 is 1-d,3-d. Thus each piece is also A-invariant by commutation; all are rational subspaces.

Since Ae_z=Le_z and A commutes with L, A agrees with L on W (the cyclic span of e_z is W). Consequently trace(A|W)=d-1.
On the standard space, A^2=(d-1)I-L, so A is annihilated by
    P(x^2)=x^2(d-x^2)^2-1=(x^3-dx-1)(x^3-dx+1).
Both monic cubics are irreducible over Q for d>=4 by the rational-root test (only +/-1 possible). Every rational characteristic factor has zero trace coefficient, so trace(A|standard)=0.
On the symmetric and antisymmetric tails, A^2 is (d-1)I and (d+1)I. When the scalar is nonsquare the quadratic x^2-c is rationally irreducible and the trace is zero. When c=s^2, the trace is ms with m integral, of the same parity as the tail dimension.

Because A is hollow its total trace is zero, so at least one of d-1,d+1 must be square. They cannot both be squares (positive squares cannot differ by 2). If d+1=s^2 then s>=3 and d-1 is not divisible by s (it equals s^2-2). This contradicts the trace equation. Hence d-1=s^2, and the signed multiplicity difference on the symmetric tail must equal -s. If s is even, d=4r^2+1 and d(d-3)/2 is odd, contradicting that the multiplicity difference -s is even. Thus s is odd, d>=10 and d=2 mod 8.

## One reversal edge
For the surviving even degree, each T_i has an even size, so the original matching inside T_i cannot miss just one vertex. Because each H_i is a singleton, the group-missing map is a fixed-point-free involution sigma: the deficit of the bipartite matching between T_i and T_j is symmetric. Thus H_i={y_{sigma(i)}}. Write C_j={(i,j):i!=j} for the nonspoke column. Applying A again to A1_{T_i}=1-e_{y_sigma(i)} yields Ae_{y_sigma(i)}=e_z+1_{C_i}. Applying A to that equality and using A^2 gives
    A1_{C_i}=1-e_z-1_Y-1_{T_sigma(i)}+d e_{y_sigma(i)}.
For sum-zero label x, put r_x=sum_i x_i 1_{T_i}, c_x=sum_i x_i 1_{C_i}, s_x=sum_i x_i e_{y_i}. Then Ar_x=-s_{sigma x}, As_x=c_{sigma x}, Ac_x=-r_{sigma x}+d s_{sigma x}. Let R be the reversal permutation of pair labels, fixing all spokes and z. It acts by Rr_x=c_x+s_x, Rc_x=r_x-s_x, Rs_x=s_x. Hence trace(AR|standard)=-2 trace(sigma|sum-zero labels)=2 because sigma has no fixed points and its principal eigenvalue is 1. On W, R acts as identity; on the symmetric tail as +1, on the antisymmetric tail as -1. The latter A-trace is zero as d+1 is nonsquare; the former is -(d-1). Therefore trace(AR)=2. In the original vertex basis every nonfixed reversal edge contributes twice and every fixed vertex contributes zero (A is hollow). Exactly one cross-leave matching edge is also an original edge.

## Scope and exact controls
No proof of existence for degrees 10,26,50,... is claimed. The minimum degree and packing hypotheses are essential. This excludes all d>=4 except d=1+odd-square at orders d^2+1, not arbitrary leaves or all offsets. The actual 5-cycle and the existing cubic sharp residue example at N=10 both attain the packing and X=Y. The d=3 exception is genuine: the trivial and antisymmetric spectral pieces can collide there. The exact Python audit ran twice, byte-identically: 10 symbolic integer characteristic polynomials (d=3..12), 30955 independent transversals (d=2..6), 9 polynomial-compatible transversals (5 with full overlap), 6 genuine graph packings, 9 polynomial factor/remainder checks and 9997 exact trace/parity degree checks through d=10000. The canonical leave profiles are prescribed matrices, NOT large actual C4-free graphs. The audit does not test realization for the passing degrees. Source SHA256 bd050bab01c4ca4f5955410950fd5fd0b667e8fdebc9468e681b169c67e672e1; result SHA256 98bc43187d59a69d94dfb004ea3fc5e2ed588e03c5e9850a6ad596d9f14f2ada. Local audit source/results Git blobs d21b6b189f911fb2f5c43422aad2e3a4f192a369 and dde9ea93d368b90fdc0a1c5ec11643edc9c5684a. The full graph/spectral proof is mathematical; six arithmetic auxiliaries submitted to pinned CI, acceptance must be read from the actual receipt.
