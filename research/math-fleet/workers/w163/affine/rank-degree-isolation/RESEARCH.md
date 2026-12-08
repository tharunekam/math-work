# Deterministic rank-degree obstruction via punctured evaluation spaces

Research handoff only; W163 generation 16 is live (CONTROL revision 5009, expiry 2026-12-08T11:50:45Z at inspection). Parent is the radical-closure handoff 41b99e9edfa45472e206b679d24243c4ba397a47. No claim transfer, root solution, or priority claim. This concerns arbitrary adaptive pair switches subject to a rank-degree condition, not the previously proved fixed-offset random simplex theorem. All fields and Boolean polynomial evaluations are over F2.

## Theorem (rank-degree isolation on arbitrary restrictions)

Let X be ANY subset of F2^m, N=|X|, and let Q on exterior^2 F2^m have Boolean degree <=d0. Let g:X x X -> F2 be symmetric and alternating (diagonal zero), chosen with arbitrary dependence on Q. A vertex cut added to g changes no triangle colors and is allowed before imposing the following hypothesis. For each fixed u in X suppose the row g(u,x), as a function on X, lies in the sum of the restrictions of degree <=d1 Boolean polynomials and a common R-dimensional function space of arbitrary functions on X. Equivalently the image of the row space in F2^X modulo the punctured degree-d1 evaluation space has dimension <=R. Choose a common list f_1,...,f_R spanning representatives. Put d=max(d0,d1), and define the triangle color (also for repeated vertices)

    C(a,b,x)=Q((a+b) wedge (a+x))+Q(0)+g(a,b)+g(a,x)+g(b,x).

This is symmetric and vanishes on all repeated-vertex triples. The target color for the unnormalized coloring is Q(0). Write V(n,t)=sum_{i=0}^{min(n,t)} binom(n,i), with V(n,t)=0 if t<0. For target size k>=2 set s=k-1, M=binom(s,2), and b=s-1. Define

    D_ind(m,R,d,k) = sum_{h=0}^{min(R,s,M)}
        binom(R,h) V(m,d*(M-h)+b).                  (1)

If N>D_ind, some affine-independent k-point set has all triangle colors zero. In fact at most D_ind vertices fail to belong to such a set. For ordinary (not necessarily affine-independent) sets the same holds with b=floor(log2 s), denoted D_ord. In particular, every subset of X of size>D_ord contains an ordinary monochromatic k-set, so deleting all vertices belonging to disjoint greedily selected k-sets leaves at most D_ord vertices. One may replace the sum by the simpler upper bound V(R,s)*V(m,d*M+b).

Proof. Let E be the space of functions on X obtained by evaluating formal squarefree monomials in the m coordinate functions and R feature functions f_i, with feature degree h<=min(R,s,M) and coordinate degree <=d*(M-h)+b. Its dimension is at most (1); arbitrary feature dependencies or coincidences with coordinate functions only decrease the rank.

Fix an anchor z in X which belongs to no affine-independent monochromatic k-set. Greedily extend {z} to an inclusion-maximal affine-independent zero clique A containing z; t=|A|<=s. Write

    P_A(x)=product_{unordered {u,v} subset A} (1+C(u,v,x)).

An empty product is 1. P_A is 1 on A since all triples of A are zero, including repeated vertices. If P_A(x)=1 and x is outside aff(A), then A union {x} is affine-independent and still all its triples are zero, contrary to maximality. Hence P_A is supported on X intersect aff(A). Choose t-1 affine linear Boolean forms on the ambient space whose common restriction to aff(A) has z as its unique common 1-point (use coordinates in the affine basis anchored at z). Their product L_z has degree <=t-1<=b, equals 1 at z and vanishes at all other points of aff(A). Thus P_A L_z is exactly the delta function at z on X.

For the ordinary version take any inclusion-maximal zero clique containing z; then P_A is exactly its indicator on X. To isolate z among t points, choose l=floor(log2 t) linear forms so that the map to F2^l separates z from all t-1 other points. If t=1 no form is needed. For t>=2, l=floor(log2 t) is not always sufficient by the union bound (e.g. t=7), so instead choose the forms greedily: each form can reduce the number of remaining nonzero differences by at least a factor 2 rounded DOWN (averaging over all linear forms, including zero). After l steps at most floor((t-1)/2^l)=0 remaining. Set their affine constants to make all values 1 at z. Their product L_z has degree <=floor(log2 t)<=floor(log2 s), and again P_A L_z is delta_z. No independence assumption on A is used here.

It remains to check the degree accounting, which is crucial for the rank improvement. Write g(u,x)=p_u(x)+sum_i a_ui f_i(x), with deg p_u<=d1, and put formal row variables T_u=sum_i a_ui Y_i. For each pair u,v in A the factor of P_A is a degree <=d coordinate polynomial plus T_u+T_v. The normalized Q term has degree <=d0 because its direction-plane argument is affine-linear in x. Expand first in the t row variables T_u and the coordinate variables, using Boolean reduction. Every term with row degree j needs at least j of the binom(t,2) factors to supply row terms; coordinate degree is at most d*(binom(t,2)-j). Substitute the linear expressions for the T_u, then reduce Y_i^2=Y_i. A surviving feature monomial has degree h<=j<=min(t,binom(t,2)); its coordinate degree, including L_z, is at most d*(M-h)+b. This includes cancellations, which cannot introduce any term absent before cancellation. Consequently delta_z is in E. All delta functions for distinct bad anchors are linearly independent: evaluate a linear relation at each anchor. There are at most dim E<=D_ind of them. The ordinary proof uses the same argument with the smaller b. Restricting the features and coordinate polynomials to any subset preserves the hypotheses; this proves the induced-subset and packing statements. No distributional hypothesis, independence of the switch from Q, or affine-subspace hypothesis on X occurs.

## Asymptotic consequences

For each fixed alpha>0, d bounded independently of m and beta<infinity, suppose N>=2^(alpha*m) and log2(max(2,R))<=beta*sqrt(m) (for N<=2^m necessarily alpha<=1). Choose a constant c>0 sufficiently small that d*c^2/2<1/2 and H_2(d*c^2/2)+beta*c<alpha, where H_2 is binary entropy. At k=floor(c*sqrt(m)), s=k-1, b=s-1, the standard binomial estimate V(m,t)<=2^(m H_2(t/m)) for t<=m/2, and V(R,s)<= (s+1)max(2,R)^s, give

    log2 D_ind <= [H_2(d*c^2/2)+beta*c+o(1)]m < log2 N.

Thus EVERY such switch (even adaptive, chosen after observing Q) admits an affine-independent monochromatic set of size >=c*sqrt(m)-1. For full ambient space N=2^m this rules out beating the quadratic-exponent Ramsey scale with bounded-degree Plucker templates and *any* pair switch whose row-rank modulo bounded-degree functions, after an arbitrary vertex cut, is <=2^(O(sqrt(m))). In particular this permits row rank exponentially larger than any polynomial in m. No union bound over switch descriptions is needed. The theorem works for arbitrary restrictions of exponential ambient density and arbitrary feature maps. It also gives a positive proportion (indeed 1-o(1)) of extendible anchors. The constant is not asserted optimal.

When R=0 and X is the entire ambient space one obtains the sharper deterministic independent-clique threshold d*binom(k-1,2)+k-2<m by (1): V(m,t)<2^m iff t<m. In particular quadratic Plucker templates with row degree <=2 have independent zero cliques of size (1-o(1))*sqrt(m), no random choice. On arbitrary X, the punctured evaluation bound is the actual obstruction, not a Chevalley-Warning count on the entire cube.

## Limitations and next step

This is not the unrestricted adaptive-switch theorem. For arbitrary g the residual rank may be nearly 2^m, rendering (1) vacuous for the desired k. The next concrete step is to derive structure or compress the residual feature rank of a hypothetical avoiding switch, or replace feature dimension by its small-order Schur-product evaluation rank (the proof already allows this sharper exact rank). A high-rank obstruction or a construction exploiting this necessary high rank is still needed. Earlier random simplex, radical closure, and dense-flat results remain prior worker research. Related classical methods: Chevalley-Warning parity, punctured Reed-Muller evaluation spaces, polynomial delta-function arguments. No external originality claim; a quick prior-art search found general low-degree semialgebraic Ramsey work and Chevalley-Warning literature, not a priority determination. The full theorem here is analytic; finite executable checks and Lean helper candidates are separate from any official root checker.
