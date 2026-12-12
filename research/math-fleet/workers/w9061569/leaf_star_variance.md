# Equal-degree odd leave-star partner packing and centered variance

Scope: actual simple C4-free graphs, no regularity of the original or leave graph assumed in the first lemma. The upper nearest-square band is treated explicitly; no unrestricted Ramsey conclusion. W18's commutator (a0088ed29d4370d0b2885feef83fa4ae3257f398) and G16's isolated odd-pair packing in paired_leave_bound.py are prerequisites, not new results.

Let A be adjacency, L the zero-common-neighbor leave, g original degree, ell leave degree, b number of original edges in no triangle. Then A^2=diag(g-1)+J-L, and (AL-LA)_{uv}=(g_u-g_v)(1-A_uv). Each original neighborhood induces a matching, so for odd g_u, ell_u=1 implies that the unique leave neighbor f(u) is an original neighbor.

## 1. Star-partner rigidity, exact variance and a packing bound

Let F be any set of equal odd original-degree vertices with ell_u=1, and assume T=f(F) is disjoint from F. This allows repeated partners, and partners need not have the same degree as F or as each other. For u,v in F the equal-degree commutator gives A_{u,f(v)}=A_{v,f(u)}. If f(u) != f(v), a positive cross entry would give two common neighbors f(u),f(v) of u,v, impossible. Thus A_{u,f(v)}=1 iff f(u)=f(v). In particular
 N(u) intersect T = {f(u)} for u in F,
 N(w) intersect F = f^{-1}(w) for w in T.
Write a_w=|f^{-1}(w)|. Then a_w<=min(b_w,ell_w), and sum_T a_w=|F|. This star conclusion is not confined to isolated leave-pair components.

Let p=|F|/N and x=1_F-p1. Since F has no internal leave edges and every member has leave degree one,
 V:=||Ax||^2 = sum_v (g_v-1)x_v^2 + 2p|F| - p^2 sum_v ell_v.
Moreover, by the exact partner rigidity,
 sum_{w in T}(a_w-p g_w)^2 <= V.
When g_w=g0 for all w in T, Cauchy gives
 (|F|-p g0 |T|)^2 <= |T| V.
When 0<a_w<=c<=p g_w, the weighted pointwise cost
 (a_w-p g_w)^2 >= a_w (p g_w-c)^2/c
follows from monotonicity of the square on [0,p g_w] and a_w/c<=1.
These statements apply to actual graphs; no arbitrary Gram realizability implication is asserted.

## 2. Upper band: finite exception theorem

Let d>=10000 be even, N=d^2+d/2+1, and min g=d. The local two-walk count g_v(d-1)<=N-1 implies max g<=d+1 (indeed d>4 suffices). Put H={g=d+1}, alpha=|H|/N, K=d/2+1, k=3d/2. Write s_v=|N(v) intersect H|. Exact leave rows give ell_v+s_v=K on H and ell_v+s_v=k off H. Total ell=Nk-2d|H|.

Suppose F consists of all or any subset of high vertices with ell=1 whose unique partner has degree d, and |F|>=49N/100. Thus p>=.49, T is low, and the preceding lemma applies.

First alpha<.52. For y=1_H-alpha1, the Gram identity and -2ab<=a^2+b^2 yield ||Ay||^2<=(D-1+k)||y||^2 <= (5d/2)N alpha(1-alpha). On H, s_v<=K, so if alpha>=.52,
 (alpha(d+1)-K)^2 <= (5d/2)(1-alpha) <= 5d/2.
But (.52(d+1)-K)^2=(.02d-.48)^2>5d/2 for d>=10000: .02d-.48>=.019d and (.019)^2*d>=3.61>2.5. Contradiction.

Consequently total ell>=.46Nd, and the exact centered variance gives
 V <= Nd/4 + 3N - (.49)^2*.46Nd < .14Nd
using d>=10000. Here sum_v (g_v-1)x_v^2 <= (d-1)Np(1-p)+N, and 2p|F|<=2N.
For any center w with b_w<=.22d, a_w<=.22d and
 (a_w-pd)^2 >= (.27d)^2 >= .33d*a_w.
Thus at most (14/33)N leaves can use such centers. At least (.49-14/33)N>N/20 leaves use low centers with b_w>.22d. Each center has at most d leaves. Therefore
 |{w:g_w=d, b_w>.22d}| >= N/(20d).
In particular, no witness satisfying the stated density of low-partner high leaves can have b_w<=.22d uniformly on the low class.

## 3. Limiting packing and stability with both high and low centers

Take even d tending to infinity at these same upper-band orders and suppose alpha->1/2. For any F as in section 1 consisting of high vertices, p->p0>0 along a subsequence, the exact variance gives
 V/(Nd) -> p0(1-3p0/2).
If all centers are low and b_w<=b0*d uniformly, with 0<b0<p0, the weighted cost gives
 (p0-b0)^2 <= b0(1-3p0/2).
Equivalently p0 <= b0/4+sqrt(b0-15*b0^2/16), whenever this hypothesis has a solution. At p0=1/2, it gives b0>=1/4. Cauchy packing gives p0(1-c)^2<=c(1-3p0/2) for every subsequential center-count limit c=|T|/d in (0,infinity); at p0=1/2 this forces 1/2<=c<=2. Boundedness follows directly from the same Cauchy inequality before taking limits (and |T|>=|F|/d). No uniform low-degree cap is needed for the packing inequality.

The following stability statement allows high centers, an important distinction from the finite result. Assume in addition that the count of high vertices with ell>=2 is o(N), and all low vertices satisfy b_w<=b0*d with a fixed b0<1/4. All high degrees d+1 are odd, hence their leave degrees are positive. Remove from the high leave-one set the endpoints of isolated reciprocal high-high leave edges. The earlier paired_leave_bound.py estimate gives O(d^(3/2)) such endpoints at this band. The remaining set F has p->1/2, and T=f(F) is disjoint from F (a partner in F would make a reciprocal pair). Partners in H can have large leave degree; their omission would not be justified.

For a high center w, rigidity gives a_w<=s_w, and a_w<=ell_w. Their sum is K, so a_w<=K/2=d/4+1/2. For low centers a_w<=b0*d. Set q_w=a_w/d. All q_w are in (0,1/4+1/(2d)], and g_w/d=1+O(1/d).
Since V/(Nd)->1/8 and p->1/2, every center contributes at least (1/16-o(1))d^2 to V; hence |T|=O(d). The uniform approximation
 (a_w-pg_w)^2/d^2=(1/2-q_w)^2+o(1)
may therefore be summed over T with error o(d). The cost decomposition is
 (1/2-q)^2=q/4+(1/4-q)(1-q).
The first sum is |F|/(4d)=(1/8+o(1))d, already the full budget V/d^2. The second sum is at most o(d), and its individual summands are nonnegative for q<=1/4 and bounded below by -O(1/d) for all q in the actual cap range. For every fixed epsilon>0, only o(d) centers have q<=1/4-epsilon, by the positive gap >=3epsilon/4 there. Thus sum_T q=|T|/4+o(d), so |T|=(2+o(1))d. Low centers are among these exceptional o(d) centers because of b0<1/4; they receive only o(N) leaves. All but o(d) high centers satisfy q_w=1/4+o(1), in the sense that a vanishing tolerance may be selected along the sequence. From ell_w+s_w=K and both ell_w,s_w>=a_w, these centers have ell_w/d,s_w/d->1/4. Finally all centered variance is asymptotically on T: sum_{v outside T}(s_F(v)-pg_v)^2=o(Nd).

In particular, if a proposed almost-half high class has all but o(N) vertices of leave degree one and uniformly small low triangle-free degrees, it cannot disperse the high leave stars arbitrarily. Almost all high leaves must attach to approximately 2d exceptional high centers, each of leave degree and high-original degree approximately d/4. Moreover sum_{w in H}(ell_w-1)>=(1/2-o(1))N, because the good high centers alone contribute (2+o(1))d*(d/4-o(d)). If instead total high leave excess is o(N), this entire profile is impossible. This is a concentration alternative, not a contradiction for all witnesses. It does not cover odd d, unrestricted leave degrees or the lower band, where the previous HLL theorem applies.

## Verification scope

The exact audit checks actual graph controls, the partner rigidity, centered variance and finite arithmetic. Lean module LeafStarVariance.lean formalizes the abstract partner projection from cross-symmetry and unique codegrees, high-center capacity, weighted cost, finite summation/exception, stability gap and packing interval. The graph commutator extraction and limiting theorem are mathematical proofs, not end-to-end Lean formalizations. The root remains open.
