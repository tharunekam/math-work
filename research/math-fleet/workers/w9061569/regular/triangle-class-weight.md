# G26: weighted triangle-class capacity beyond all one-label moments

New original-graph condition at the triangle-moment frontier. Preserve W103 rounded-cut attribution, G24 triangle partner-set capacity and previous triangle-moment transport. The new per-vertex positive excess and simultaneous weighted class capacity do not require the earlier restricted-partner-set hypotheses or any spectral factorization. No root proof is claimed.

## 1. Exact finite original graph theorem

In a simple C4-free graph G let C be the adjacency of edges in triangles, c=C1, T_c=sum c, and A the original adjacency. Each edge of C is in exactly one triangle. For any subset P and labels q_v in [0,1], assign weight w_v=1+q_v on P and -1 outside. On each triangle,
    2 sum_{v in triangle} w_v
       <= sum_{uv in triangle, u,v in P} 2(1+q_u+q_v).
Indeed if no or one vertex is in P the left side is <=0; if two are in P there is equality; if all three are in P the right minus left is 2 sum q_v>=0. Summing, since triangle edges are disjoint, gives
    2 c(P)-T_c + sum_{v in P} q_v c_v
       <= 2 e_C(P)+2 sum_{v in P} q_v deg_{C[P]}(v)
       <= 2 e_A(P)+2 sum_{v in P} q_v deg_{A[P]}(v).              (1)
Here c(P)=sum_{v in P} c_v and deg_{A[P]} denotes original neighbors in P. Choosing q=indicator of positive excess yields
    2 c(P)-T_c + sum_{v in P}(c_v-2 deg_{A[P]}(v))_+ <= 2 e_A(P). (2)
The stronger C-version replaces A by C on both sides. Equivalently,
    sum_{v in P}(c_v-2 deg_{C[P]}(v))_+ <= 2 e_C(V-P).            (3)
An independent proof of (3): for each vertex in P, the difference is twice the number of its triangles with both other vertices outside P minus twice the number with both other vertices inside P. Taking positive parts and summing charges at most twice the triangles with exactly one vertex in P, each consuming a distinct edge outside P.

This preserves actual triangle partner information even when both inside and outside triangle edges exist. It charges positive excesses vertexwise, unlike ordinary signed cut capacity. In particular for three disjoint classes X,Y,Z covering V, use P=X union Y and q=1_X in (1):
    2 c(X)+c(Y)-c(Z) <= 6 e_A(X)+4 e_A(X,Y)+2 e_A(Y).             (4)
The inequality holds with C in place of A as well.

## 2. Every fixed Ramsey offset, regular and irregular

At N=(d+j)^2+floor((d+j)/2)+eta, fixed j>=0, eta in {0,1}, d=min degree tends to infinity. The row count g_v(d-1)<=N-1 gives g_v=d+O_j(1); leave degrees O_j(d) follow from A²=J+diag(g-1)-L. On vectors perpendicular to 1, ||Az||²<=O_j(d)||z||², so A/d acts as mean projection up to o(1) in normalized L2 uniformly on bounded vectors.

Let s_v=c_v/d clipped to [0,1], and take subsequential limiting averages. For a subset P of limiting density x, deg_{A[P]}(v)/d -> x in normalized L2 uniformly in P. Divide (2) by Nd and pass to the limit:
    2 E[1_P s]-E s+E[1_P(s-2x)_+] <= x².                       (5)
This applies to arbitrary subsets at each finite graph, so in particular to top x-fraction of the empirical triangle-degree distribution. If s↓ denotes decreasing quantile of a limiting law, then for every x in [0,1],
    integral_0^x [2 s↓(u)+(s↓(u)-2x)_+] du <= E s+x².             (6)
One may prove the passage by top subsets with floor(Nx) vertices, or by continuous approximation and splitting atoms, using boundedness. The expression is increasing in s for fixed x. No regularity restriction or leave-clustering assumption is needed. For three classes of limiting densities x,y,z, (4) gives
    2 E[1_X s]+E[1_Y s]-E[1_Z s] <= 3x²+4xy+y².                  (7)
This is a new incidence-distribution exclusion, independent of the current transport clustering cap.

## 3. Exact strict separation from ALL earlier one-label rounded and Jensen moments

Consider an abstract symmetric block edge-mass ledger (not a graph) with class masses lambda=(1/6,1/6,2/3) and directed triangle-edge masses
       M = [[1/36,1/36,1/16],
            [1/36,1/36,1/24],
            [1/16,1/24,0]].
Each entry is nonnegative and <=lambda_i lambda_j. Thus it has a pairwise original-edge split C,B with A the complete graphon and B=A-C. The triangle-degree masses are c=(17/144,7/72,5/48), T_c=23/72. The corresponding degree law s is (17/24,7/12,5/32). In particular this ledger is not merely a separately feasible collection of binary cuts: the same symmetric pair matrix works for every label.

For any measurable label in [0,1], let p,q,r be its means on these three classes. Then
    M_q=c^T(p,q,r),
    Q_q=(p+q)^2/36+pr/8+qr/12.
The directed cut M_q-Q_q is
    (1-r) E(p,q) + r E(1-p,1-q),
    E(p,q)=u(1/3-u)+p/16+q/24, u=(p+q)/6.
For 0<=p<=1, E(p,q)=u(1/3-u)+u/4+p/48
     <= 1/48+(7/12)u-u² <= 61/576.
Equality is attained at p=1,q=3/4,r=0. The rounded triangle bound is therefore satisfied by EVERY label, because
    61/576 < T_c/3 = 23/216,
with slack 1/1728. The other two rounded lower bounds Q_q>=0 and Q_q>=2M_q-T_c follow from entrywise nonnegativity and complement. The elementary adjacency mass bound holds from C<=A.

Moreover the previous triangle Jensen condition holds for every real bounded label, not just binary or constant labels:
    Q_q + (17/144 p²+7/72 q²+5/48 r²)/2 - 3 M_q²/(2 T_c)
       = (283/13248)(p-r-(346/283)(q-r))²+(q-r)²/13584 >=0.
For labels nonconstant inside classes, replace the class mean squares by the mean of squares, which only increases the left side. Thus the same block ledger passes all one-label rounded and Jensen inequalities from TriangleMomentTransport, even with arbitrary labels across each class.

But the new three-class bound (7) requires
    2(17/144)+7/72-5/48 = 11/48 <= 2/9,
false by 1/144. In (5) for P=first two classes, the ordinary cut is saturated at x²=1/9; the new positive-excess term is 1/144. Therefore the entire three-atom triangle-degree law is impossible for any fixed-offset actual graph sequence, regular or irregular, with these limiting masses and degrees. This is an exact separation from the specified one-label and ordinary pair-capacity tests; no claim that it passes every earlier independent necessary condition is made. It is not a graph construction.

## 4. Explicit finite Ramsey-scale regular exclusion

Suppose G is d-regular C4-free at N=d²+floor(d/2)+eta with classes of exactly the preceding masses and c_v/d exactly (17/24,7/12,5/32). Numerical integrality constraints alone may already exclude some d; there are infinitely many eligible d multiples of 192 with eta=0. The leave degree ell=N-1-d(d-1)<=3d/2 and centered adjacency operator norm <=sqrt(d-1+ell)<=sqrt(5d/2).

The right side of (4) is u^T A v where u=1_X+1_Y and v=3 1_X+1_Y. The means are 1/3,2/3; the centered variances are 2/9,11/9. Thus after division by Nd, (4) requires
    11/48 <= 2/9 + sqrt(5/(2d))*sqrt(22)/9.
The positive gap is 1/144; squaring shows the displayed inequality fails for d>14080. Hence no such d-regular graph exists at either nearest band when d>=14081. This is an actual graph family exclusion at the Ramsey scale, not a proof of universal nonexistence at infinitely many orders.

## 5. Exact checks and controls

Local Python exact integer and rational audit: 155 genuine C4-free graph executions, 113 irregular, 13288 subset ledgers, 3408 positive original-A debits, 4263 positive C debits, 10877 equalities in C bound, 560 positive A debits with nonnegative old cut. 5832 weighted triangle scalar checks, 15625 rational label regressions, 1000 exact finite threshold checks. Two final executions byte-identical. Rational grids are regression only; endpoint and Jensen square identities prove ALL labels. The abstract block control is not a graph.
- Regular expanded Petersen with two adjacent vertices expanded to triangles, N=14,d=3, subset all three ports of vertex 0 plus port (1,2) of vertex 1: ordinary signed cut 4, new debit 2, RHS 6, equality.
- Actual nearest-band atlas 42, N=5,d=2, subset last two vertices in atlas ordering: ordinary signed cut 0, debit 2, RHS 2.
Both are small positive controls; no large-order witness.

Source SHA256 16d6a1505ae544f779029d0e78fa62578c38c04dfe6bcaf284725ce5f0cd696c; JSON SHA256 d3d0124f43ce238f634e27f9dd540f507004b2e4f711478fbfba4930ef27abf0. Local attachment bytes only, require earlier graph-generator helper.

## 6. Scope

TriangleClassWeight.lean contains eight scalar and finite-sum supporting declarations: weighted triangle inequality, its sum, endpoint parabola, all fractional cuts, Jensen square identity and nonnegativity, exact separation, finite threshold. Graph extraction, limiting quantiles and spectral mixing transfer are mathematical rather than end-to-end Lean formalizations. The full Ramsey root remains open. No canonical proof submission is warranted by this result.
