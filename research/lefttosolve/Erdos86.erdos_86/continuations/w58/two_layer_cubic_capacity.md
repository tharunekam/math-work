# Cubic two-layer capacity for a marked crossing row

Written mathematics; the three-cube input below has a short independent proof, and the finite table is separately replayable. No unrestricted proof or new kernel certificate is claimed.

Let A,B be square-free spanning subgraphs of Q_m (m>=3), N=2^m. Let T be a vertex cover of their common graph A intersect B. Write q=|T|/N and S=Q_m minus T. In the marked-row application S is exactly the set of retained crossing sites. Put P=(e(A)+e(B))/(mN), the mean layer edge density. This uses the simultaneous square exclusion in BOTH layers, not merely in the common graph.

## 1. Exact face penalty

On each data square the total number of edges in A and B is at most six. If all four sites lie in S, the two edge sets are disjoint there, so the total is at most four. Thus P<=3/4-F0/4, where F0 is the fraction of data squares avoiding T.

Equivalently, if t_F counts T vertices in a geometric square F, then
```
e(A)+e(B) <= m*N/2 + m*|T| - (2/(m-1))*sum_F max(t_F-1,0).
```
Indeed the sum equals (4q-1+F0) times the number of squares, which is m(m-1)N/8. Let B2 count unordered pairs in T at distance two and E_T count host edges internal to T. Square by square, 2 max(t_F-1,0) is at least twice the number of opposite T pairs plus half the number of adjacent T pairs (check t_F=0,1,2 adjacent,2 opposite,3,4). Consequently
```
P <= 1/2 + q - 2*B2/(m*N*(m-1)) - E_T/(2*m*N).
```
For a(x)=|N_Q(x) intersect T|, 2B2=sum_x binom(a(x),2). Jensen gives the explicit improvement over the earlier common-graph bound:
```
P <= 1/2 + q - (m*q*q-q)/(2*(m-1)) - E_T/(2*m*N).
```
The same Jensen argument separately on the two parity classes replaces q^2 by q^2+a_0^2, where a_0 is half the difference of the two shore densities of T.

## 2. A sharper three-face correction

On a data Q3 let k be the number of T vertices, b the number of distance-two pairs in T, and c the number of same-parity triples in T. Then
```
e(A)+e(B) <= 12 + 3*k - 2*b + 2*c.             (1)
```
Here and in the next paragraph the edges are restricted to that Q3. A direct proof uses the two parity counts k0,k1 in {0,1,2,3,4}. Each parity class contributes 2 binom(k_i,2)-2 binom(k_i,3) to 2b-2c, with respective values 0,0,2,4,4. Both layers have at most nine edges by counting missing edges over their six squares, so (1) follows for k>=4 (for k=4 the sum of the two contributions is at most four, while 12+3k-18=6). For k=0,1 the trivial bound 12+3k follows by forbidding common edges on S. For k=2 with opposite parities, the contribution is zero. For k=2 in the same parity, the two T vertices are opposite corners of one data square. All four of its edges are incident to T; the two square exclusions together force at least two absent edge copies below the trivial 12+3k budget. For k=3 split across the parities, the contribution is two and the bound of 18 suffices. For k=3 in one parity, the sole vertex of that parity outside T has all three neighbors in S. The three edges of this star can each occur in at most one layer. Thus at least one layer omits two of these edges. A nine-edge square-free Q3 has exactly one missing edge per square (three missing edges, each incident to two squares), and cannot omit two incident edges. So at least one layer has at most eight edges and the total is at most 17, as required.

Averaging (1) over all actual 3-faces yields, with x uniform in Q_m and U=a(x)/m,
```
P <= 1/2 + q - E[ a(x)(a(x)-1)/(m(m-1)) ]
    + (2/3) E[ a(x)(a(x)-1)(a(x)-2)/(m(m-1)(m-2)) ].        (2)
```
Indeed each Q3 has twelve distance-two pairs and eight same-parity triples. A uniform such pair can be sampled by choosing a uniform center and two distinct directions; a uniform such triple has a unique common neighbor in that Q3 and can be sampled by a center and three distinct directions. The expected k is 8q, the expected b is 12 times the two-neighbor probability, and the expected c is 8 times the three-neighbor probability. The expected restricted total divided by 24 is P. These statements hold for arbitrary T, not just independent or parity-balanced sets.

Sampling without replacement gives the exact two-neighbor probability U^2-U(1-U)/(m-1), and the three-neighbor probability is at most U^3. Write
```
g(u) = u^2 - (2/3)*u^3,
phi(u) = g(u)                   for 0<=u<=1/4,
         (3/8)*u - 1/24         for 1/4<=u<=1.
```
The linear part is the common tangent at 1/4 and secant to (1,1/3); in fact g(u)-((3/8)u-1/24)=(2/3)(1-u)(u-1/4)^2. Therefore phi is a convex minorant of g on [0,1]. Since E U=q, Jensen in (2) yields
```
P <= 1/2 + q - phi(q) + 1/(4*(m-1)).                        (3)
```
For q<=1/4 the penalty is q^2-(2/3)q^3, twice the leading quadratic coefficient of the preceding two-face bound, and four times that of the earlier common-cover quadratic bound. This is a genuine simultaneous-layer improvement; it makes no assumption on the location of T.

## 3. Marked-row and guard consequence

Let h(q)=q-phi(q), an increasing concave function. Fix a positive limiting vacancy-priced surplus delta=L(lambda)-1/2, if it exists. The earlier three-cube density bound ensures delta<=1/4 (a stronger bound is already known). In any marked-row subface of dimension m, with omitted fraction q and data score deficit A_J relative to L_m(lambda), nonnegative vacancy price gives P>=L_m(lambda)-A_J. Hence (3) implies
```
h(q) >= delta - A_J - 1/(4*(m-1)).
```
For 0<gamma<delta let beta be the unique root h(beta)=gamma. Since h(1/2)>1/4, beta<1/2. Its positive tangent slope c=h'(beta) gives
```
q >= beta - (A_J+1/(4*(m-1)))/c .
```
This may replace the earlier cap in marked_row_fourier_capacity.md and guard_adaptive_query_capacity.md; in the limit the new beta improves the preceding quadratic and nonlinear common-cover coefficients for the small surplus regime (beta<=1/4). In particular for an adversarial marked direction of mean g and any Boolean predictor of sublinear transverse influence, the previous resampling argument gives error >= beta*g/(1-beta)-o(1), with this larger beta. For unpriced extremizing sequences the same conclusion holds on every adversarial linear-size coordinate pool by the additive complement deficit identity from the previous checkpoint. The finite error 1/(4*(m-1)) is carried through the tangent and vanishes as m grows.

This theorem controls the mean layer density, not the density of their common graph. It does not construct a repair or imply the fixed-price inequality for unrestricted graphs. High-complexity rows and CofinalSparseWitnesses remain open.

## 4. Finite replay

The companion JS enumerates all 4096 Q3 edge masks (2902 square-free), computes for each of the 256 omitted sets the exact maximum simultaneous edge count using an exhaustive first layer and a subset-DP optimum second layer subject to forbidden common edges on S. It independently checks (1) for each exact optimum, and compares it against the two-face cap. Larger examples are sampled. The analytic proof and the finite replay are distinct from kernel verification.

## 5. Localization of the strict three-face correction

Written refinement; no new kernel certificate. Let E be the event that the intersection of T with a uniformly sampled data three-face is (i) exactly two same-parity vertices, (ii) exactly three same-parity vertices, or (iii) a closed radius-one star (one vertex and all three of its neighbors). In the first case exactly one of the six squares avoids T, and (1) gives total at most 16, strictly below the two-face bound of 17. In the second case no square avoids T, and (1) gives total at most 17 instead of 18. In the third case no square avoids T either. Its complement is the closed star at the antipodal vertex. The three edges of this complementary star can each occur at most once across the two layers, so one layer omits at least two incident edges. As above it cannot have nine edges, and total is at most 17. These disjoint types contain respectively 12, 8, and 8 omitted masks. The pinned exact replay counts precisely 28 strict masks; hence together with these written arguments this identifies all the strict masks in that replay, without claiming a new independent classification run.

On every three-face the two-face bound on total edges is 18 minus the number of squares avoiding T (each edge lies in two of the six squares). The above arguments subtract an additional 1 on E. Averaging over three-faces therefore gives the unconditional local improvement

```
P <= 3/4 - F0/4 - Pr(E)/24.
```

This is a structural correction independent of the cubic moment bound (3); no positive lower bound on Pr(E) sufficient for the unrestricted root is proved. The localization is written mathematics, with its finite mask count corroborated by the preceding pinned replay.
