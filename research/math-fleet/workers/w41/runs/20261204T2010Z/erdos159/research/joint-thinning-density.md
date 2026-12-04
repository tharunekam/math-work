# Simultaneous local-minimum thinning and exact representative reinsertion

Scope: hand proof, not yet Lean-checked. This extends heterogeneous-anchor-thinning (6), using the same mixed family throughout. No root claim.

Let I=J disjoint union Z be a maximum independent set in a finite C4-free simple graph G. For each v in J fix a private neighbor p_v (its I-support is {v}); H is the representative graph on J. B is any outside family disjoint from the representatives. Write S_b=N(b) intersect I. Independently sample each i in I with probability t_i in (0,1]; write T for the sample. Put h_b=product_{i in S_b} t_i, choose 0<r<1 with r<=min_b h_b, and retain b in X iff S_b is contained in T and an independent coin of probability r/h_b succeeds. Each b has retention probability r.

## Exact products

For any w outside I, the I-supports of distinct neighbors of w are disjoint: otherwise w and their shared anchor have two common neighbors. Consequently conditional on b being retained, the retention events of its B-neighbors are mutually independent, with probabilities
q_{c|b}=r/product_{i in S_c intersect S_b}t_i.
Indeed conditioning fixes just the anchor variables of S_b and b's coin, and the remaining supports of different neighbors are disjoint. An adjacent pair has at most one shared anchor by C4-freeness.

Assign independent uniform [0,1] priorities to B, and retain the local minima in G[X]. This is an independent set Y, all of whose old I-neighbors lie in T. Its exact expected size is
P=sum_{b in B} r integral_0^1 product_{c in N_B(b)}(1-s q_{c|b}) ds.   (1)

For v in J let A_v={b in B adjacent to p_v with v in S_b}, D_v=N_B(p_v) minus A_v. At most one member of A_v exists by common-neighbor uniqueness for v,p_v. Conditional on v in T, retention events of all neighbors of p_v are independent, with probabilities r/t_v on A_v and r on D_v. Thus the probability that p_v is available (v in T, no neighbor in X) is exactly
g_v=t_v product_{b in A_v}(1-r/t_v) (1-r)^{|D_v|}.                 (2)
The empty product convention also covers A_v empty. This is at least the union-bound weight in (6) and can be strictly greater. For any fixed independent L of H, insert all available p_v for v in L. Alternatively assign independent uniform priorities to J and insert available p_v that are local minima among all sampled roots of H (not just available ones). The latter selection is independent; it is disjoint and anticomplete to X. Conditional on v sampled, the sampled-neighbor indicators for u in N_H(v) are mutually independent and independent of the availability test, since the singleton supports {u} and the supports of B-neighbors of p_v are disjoint by C4-freeness. Therefore this second selection has exact expected size
Q=sum_{v in J} g_v integral_0^1 product_{u in N_H(v)}(1-s t_u) ds.     (3)
No independence of availability events at different v is required.

In either construction, union Y, the chosen representatives, and I minus T. This is an independent set of G: every new vertex's support is in T, and all inserted reps avoid X. Maximum cardinality gives, after taking expectations,
P+max{Q, max_{L independent in H} sum_{v in L} g_v} <= sum_{i in I}t_i. (4)
This is a genuine global condition, valid for growing supports.

## Joint density and conflict budget on the same far family

Now B is mixed and far: no b is adjacent to p_v for v in S_b intersect J. Write m=|B|>0, j=|J|>0, z=|Z|, x_b=|S_b intersect J|, y_b=|S_b intersect Z|, x=min x_b, y=min y_b (both positive). Write e_B,e_H for the induced edge counts, d_v=|N_B(p_v)|, D=sum_v d_v, X_J=sum_b x_b, X_Z=sum_b y_b. Define tau_J to count ordered incidences (b,i) with i in S_b intersect J such that some B-neighbor c of b has i in S_c; define tau_Z similarly.

For each b, supports of distinct B-neighbors and adjacent representatives are pairwise disjoint. The singleton supports of adjacent reps do not intersect S_b by far-ness. The overlap with S_b among B-neighbor supports is counted exactly by tau_J,tau_Z. Counting in the J and Z universes gives
2 x e_B+D+X_J-tau_J <= m j,
2 y e_B+X_Z-tau_Z <= m z.                                          (5)
For each p_v the neighbor traces of B and H are disjoint, and all avoid v (far-ness and distinct representative indices). Hence
x d_v+d_H(v)<=j-1,    y d_v<=z,
x D+2e_H<=j(j-1).                                                 (6)
In particular the representative conflict degree is bounded on the positive side as well as on the zero side, and consuming capacity for conflicts or H edges reduces the budget for the same B's induced edges. Removing at most j nonfar vertices from any mixed family suffices to obtain a far family (each v accounts for at most one).

For b define eta_b=r sum_{c in N_B(b): S_b intersect S_c={i}}(1/t_i-1). Shared i occurs at most once among the neighbors of b. Product expansion yields eta_b<=r(1/h_b-1)<=1-r. Put eta=average eta_b. In triangle-free G, eta=0. Conditional on b retained, its local-minimum probability is E[1/(1+degree_X(b))]. Convexity gives >=1/(1+sum_c q_{c|b}). Averaging again gives
P>= mr/(1+2r e_B/m+eta).
The exact product also bounds P below by the ordinary edge-deletion expectation, by product(1-s q)>=1-s sum q. There is no new independence-number assumption beyond I maximum.

For uniform t_i=t on J and t_i=u on Z, g_v=t(1-r)^{d_v}. The same convexity applied to the H-neighbor sampling gives Q>=sum_v g_v/(1+t d_H(v)). Cauchy-Schwarz and convexity of the exponential then yield
Q >= jt(1-r)^{D/j}/(1+2t e_H/j).
With D_* = min{2 sqrt(m), (mj-D-X_J+tau_J)/(mx), (mz-X_Z+tau_Z)/(my)}, the verified C4 edge bound e_B<=m^{3/2} and (5) give the combined necessary inequality
mr/(1+r D_*+eta)+jt(1-r)^{D/j}/(1+2t e_H/j) <= jt+zu.               (7)
Here the same D, e_H, e_B and actual support incidences appear, rather than bounding density and reinsertion for unrelated subfamilies. Use (4) if the actual representative graph has large independent weight. For r near 1/sqrt(m), j=o(sqrt(m)) implies uniformly g_v/t_v ->1 by (6), regardless of how large z/y is.

Strict example for (2): on vertices 0,...,9 take I={0,1,2,3,4}, reps 5,6,7 for 0,1,2, B={8,9}, and edges 05,16,27,18,38,29,49,58,59,89. There is a perfect matching 05,16,27,38,49, hence I maximum; the only cycle is triangle 5,8,9. All B is far, and t_i=1/2, r=1/4 gives g_0=(1/2)(3/4)^2=9/32 rather than union-bound 1/4.

## Limitation and next obligation

Equations (4)-(7) constrain growing supports without fixing D, but do not yet contradict H2 and weighted support tail (5) of heterogeneous-anchor-thinning. In particular logarithmically growing supports may prevent meaningful thinning of Z, and a dense H can make its guaranteed independent weight small. The previous affine local barrier is NOT a maximum-set example and is not evidence of a counterexample to (4). Need use residual criticality and expansion to force stronger occupancy/conflict restrictions or exploit nonuniform t_i with the exact products. No change to the canonical root or verified helper packet.
