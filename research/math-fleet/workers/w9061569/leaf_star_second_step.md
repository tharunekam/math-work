# Two-step propagation excludes the saturated high-center leaf-star profile

This is a strict continuation of leaf_star_variance.md, not a reproof of its first variance bound. The previous stability alternative allowed almost all high leave-one vertices to attach to approximately 2d high centers, consuming the entire centered variance budget. The new second-step propagation proves that this alternative is impossible. It also quantifies the necessary low-center mass at the boundary.

## Statement

Let even d tend to infinity, N=d^2+d/2+1, and G be a simple C4-free graph of minimum degree d. As before all degrees are d or d+1 for large d. Let H={v:g_v=d+1}, alpha=|H|/N, L the leave, ell its degrees, b the incident original triangle-free degrees. Assume alpha->1/2 and |{v in H:ell_v>=2}|=o(N).

If uniformly on the low class b_v <= d/4+o(d), then at least (1-o(1))d distinct low vertices are unique leave partners of high leave-one vertices, and at least (1/4-o(1))N high leave-one vertices have low partners. In particular, the stronger uniform bound b_v <= b0*d for a fixed b0<1/4 is impossible along such a sequence.

Equivalently, for every fixed b0<1/4 there are epsilon>0 and d0 such that for every even d>=d0 at these orders, a witness with alpha>=1/2-epsilon and b_v<=b0*d on all low vertices must have at least epsilon*N high vertices of leave degree >=2. This follows by selecting a counterexample sequence if no such epsilon,d0 exist and applying the high-row concentration bound alpha<=1/2+O(d^(-1/2)). No explicit value of epsilon is claimed.

## 1. Saturated first-step variance

Use F = high leave-one vertices after removing both endpoints of every reciprocal high-high pair. The G16 isolated odd-pair packing bounds removed endpoints by O(d^(3/2)), so p=|F|/N->1/2. The unique partner set T=f(F) is disjoint from F. W18's commutator and the preceding star rigidity give s_F(w)=a_w=|f^(-1)(w)| on T, sum_T a_w=|F|, and a_w<=min(b_w,ell_w). For high centers, 2a_w<=K=d/2+1, since ell_w+s_H(w)=K and both summands are at least a_w. Low centers satisfy the assumed bound. Hence uniformly q_w=a_w/d<=1/4+o(1).

Put x=1_F-p1, r=A x, V=||r||^2. The exact variance identity in the preceding note gives V/(Nd)->1/8. For w in T,
 r_w/d=q_w-p*g_w/d=q_w-1/2+o(1).
In particular each such row costs at least (1/16-o(1))d^2, so |T|=O(d). Summing the uniform approximations is valid. The identity
 (1/2-q)^2=q/4+(1/4-q)(1-q)
now gives a baseline sum |F|/(4d)=(1/8+o(1))d for V/d^2. The remaining term has sum o(d), because each term is bounded below by -o(1) and there are O(d) terms. Thus for every fixed delta>0, only o(d) centers have q_w<=1/4-delta. It follows that
 |T|=(2+o(1))d,
 sum_T (q_w-1/4)^2=o(d),
 sum_{v not in T} r_v^2=o(Nd).
Consequently, with e=r+(d/4)1_T, we have ||e||^2=o(Nd). This conclusion holds for the non-strict low cap d/4+o(d); the proof in the first note did not need a strict cap until the final high-center conclusion.

## 2. Centered second-step propagation

Let P be orthogonal projection onto 1-perp. For z with sum zero, A^2=diag(g-1)+J-L gives ||Az||^2 <= (D-1+k)||z||^2, where D=d+1 and k=3d/2. For general z, decompose z=Pz+bar(z)1. Since g has only degrees d,d+1, ||Pg||<=sqrt(N)/2, and |bar(z)|<=||z||/sqrt(N). Therefore
 ||PAz|| <= (sqrt(D-1+k)+1/2)||z||.
Apply this to e. Because ||e||^2=o(Nd), we have ||PAe||^2=o(Nd^2). With n_T=A1_T, this means
 ||P A^2 x + (d/4)P n_T||^2=o(Nd^2).

We identify A^2 x/d in normalized L2. The exact row identity is
 (A^2 x)_v=(g_v-1)(1_F(v)-p)-a_v+p ell_v,
where a_v=|N_L(v) intersect F|, supported on T and equal to its group size there. On F, a_v=0 and ell_v=1, so the expression is d(1-p)+p. Off H and outside T, it is -(d-1)p+p ell_v. The high-neighbor concentration ||A(1_H-alpha1)||^2<= (D-1+k)N alpha(1-alpha)=O(Nd) shows s_H/d-alpha tends to zero in normalized L2. Thus ell_v/d=(k-s_H(v))/d tends to 1 in normalized L2 on the low class. The remaining vertices in (H minus F) union T number o(N); the displayed row expression is O(d) uniformly. It follows that
 ||A^2 x/d - (1/2)1_H||^2=o(N).
Centering is a contraction. Combining the last two estimates gives
 ||P n_T + 2(1_H-alpha1)||^2=o(N).
The mean of n_T is sum_{w in T} g_w/N=2+o(1), since |T|=(2+o(1))d. Therefore
 ||n_T-(3-2*1_H)||^2=o(N).
This is a full L2 statement, not merely convergence outside an exceptional set. It prevents a vanishing population of rows from hiding a macroscopic second-moment contribution.

## 3. Pair-count deficit and low-center capacity

The previous equation gives sum_v n_T(v)/N->2 and sum_v n_T(v)^2/N->5 (by Cauchy, or the elementary difference bound |x(x-1)-y(y-1)|<= (x-y)^2+5|x-y| for y=1 or 3). Thus
 sum_v n_T(v)(n_T(v)-1)=(3+o(1))N.
Every distinct pair of T vertices has zero or one common neighbor in G, so exactly
 2 e_L(T)=|T|(|T|-1)-sum_v n_T(v)(n_T(v)-1)=(1+o(1))N.
But all leave incidences from F to T consume a_w slots at center w, so
 2 e_L(T)<=sum_{w in T}(ell_w-a_w).
For high centers ell_w-a_w<=K-2a_w. For low centers ell_w-a_w<=k-2a_w. These follow from s_H(w)>=s_F(w)=a_w and the exact two degree-class row identities. The previous stability of q_w gives sum_{w in T}|a_w-d/4|=o(d^2). Hence
 sum_{w in T}(ell_w-a_w) <= d*|T minus H|+o(N).
Combining with the pair-count deficit proves |T minus H|>=(1-o(1))d. Since their group sizes sum to (d/4)|T minus H|+o(N), at least (1/4-o(1))N high leaves use low partners.

If the low cap were uniformly b0*d with b0<1/4, then the preceding stability would instead give |T minus H|=o(d), contradicting the necessary linear lower bound. The previously surviving high-center concentration is therefore excluded.

## Limits of the result

The proof handles even d at the upper nearest-square order and the near-half high-class, near-universal high-leave-one regime. It does not force such a regime for every hypothetical witness, and in particular does not solve the regular-factor branch or the full Ramsey theorem. The full graph-level second-step and L2 asymptotic extraction are mathematical proofs; the supplementary Lean module checks finite arithmetic and finite-sum steps. Preserve W18's commutator and G16's odd-pair bound attribution.
