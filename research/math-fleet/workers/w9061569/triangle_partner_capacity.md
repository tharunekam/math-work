# Triangle partner-set capacity (G24 continuation)

Research only for Erdős 552(ii), not a root solution. This uses the prior
triangle-slot bound and centered norm bound (W18); no new claim about those
inequalities. The new step is to charge the *third* triangle edge to a
restricted partner set, rather than only bounding pairwise triangle-edge
degrees.

Let G be a finite simple C4-free graph, n its order, g_v its original
degree, d=min g, D=max g, R=D-d, L the leave, k=n-1-d(d-1).
Write b_v for the original edges at v in no triangle and q_v=g_v-b_v
for the triangle-edge degree. Let S_v=sum_{w in N(v)}(g_w-d).
The preceding triangle-slot result says that if uvw is a triangle,
b_u+S_u+b_v+S_v <= k+(g_u-d)(g_v-d)+(g_w-d).
Thus put K=k+R^2+R and B_v=b_v+S_v; every pair in a triangle has
B_u+B_v<=K.

## Exact capacity (all degree distributions)

For disjoint sets S,T, if every triangle meeting S has its other two
vertices in T, then
    sum_{v in S} q_v <= min(2 e_G(T), (sum_{v in T} q_v)/2).
Indeed no original edge lies in two triangles (two distinct third
vertices would give a C4). Each such triangle contains one vertex in S
and two in T. It contributes 2 to q(S), 4 to q(T), and consumes a
distinct original edge inside T. This proves both bounds, independently
of any spectral or degree approximation.

More generally for a partition S,T=V-S, let a_i count triangles with i
vertices in S; let e_triangle(S) count triangle edges internal to S.
Then q(S)=2(a_1+2a_2+3a_3), e_triangle(S)=a_2+3a_3 and
e_G(T)>=a_1+3a_0. Consequently q(S)<=2e_G(T)+4e_triangle(S).
The stronger restricted partner bound above applies whenever S has
no internal triangle edge and T contains all its triangle partners.

In particular for any h>K/2 take S={v:B_v>=h}, T={v:B_v<=K-h}.
These are disjoint and every triangle through S uses two T vertices.
The resulting two bounds constrain the entire joint budget distribution.

## Limiting distribution inequality at every fixed offset

Suppose n=(d+j)^2+floor((d+j)/2)+eta with fixed j>=0, eta in {0,1},
d tending to infinity, and put beta=2j+3/2. Since g_v(d-1)<=n-1,
R is bounded. Let alpha=lim mean(g_v-d) along a subsequence and let
nu be the weak limit of the empirical distribution of b_v/d, supported
on [0,1]. Set c=beta-2alpha. The centered norm bound
||Af||^2 <= (D-1+k)||f||^2 for f perpendicular to 1 shows that
mean((S_v/d-alpha)^2) tends to zero (apply to the centered surplus
vector). Hence B_v/d has the limiting law of z+alpha, z distributed
as nu. Also q_v/d=1-b_v/d+O(1/d) uniformly.

For x>c/2 with no atom of nu at x or c-x, choose h=d(x+alpha).
The masses of S,T converge respectively to nu([x,1]) and
nu([0,c-x]) (interpret out-of-support intervals as empty, or the
full support where appropriate). For t=|T|/n and f=1_T-t*1,
  2e_G(T) = t sum_{v in T} g_v + <1_T,Af>
           <= n[t^2 D + sqrt(D-1+k)*t*sqrt(1-t)].
Divide the exact capacity by nd and pass to the limit. This proves
  integral_[x,1](1-z) dnu <= min(nu([0,c-x])^2,
                                      (1/2) integral_[0,c-x](1-z) dnu).
In particular this is not simply the previous high-budget set bound
or the global variance inequality. This is a mathematical limit proof,
not an end-to-end formalization.

## Explicit regular profile excluded

At n=d^2+floor(d/2)+eta, d-regular, d>=200, suppose the three exact
vertex classes have masses (3/5,1/5,1/5) and b/d=(9/10,7/10,2/5).
When integer/parity conditions fail the profile is already impossible.
Otherwise the first class S can have triangle partners only in the
third class T: 9/10+7/10>3/2, 2*9/10>3/2, and k<=3d/2.
The normalized triangle degree q(S)/(nd)=3/50 and t=1/5.
For a regular graph the centered norm gives the sharper estimate
2e_G(T)/n <= d t^2 + M t(1-t), M=sqrt(d-1+k).
The new inequality requires 3d/50 <= d/25 + 4M/25, i.e. M>=d/8.
Since M^2<=5d/2 and d>=200, this is impossible.

The following symmetric matrix of ordered triangle-edge incidences,
normalized by nd, meets all pairwise class capacity and degree demands:
  [[0,0,3/50],[0,1/25,1/50],[3/50,1/50,1/25]].
Every entry is at most the corresponding product of class masses,
and it is zero on forbidden triangle pairs. Its complement relative to
the class product matrix has precisely the required triangle-free
row sums. The old high-budget set and variance conditions hold:
rho=19/25, variance=24/625 >= (rho-3/4)(1-rho).
The partner triangle-degree bound alone is tight, q(T)=2q(S).
But the third-edge bound fails, since 3/50>1/25.
This is only a separation from these listed necessary limiting tests,
not from all preceding graph/Gram conditions.

## Explicit irregular profile excluded

At the same nearest-square orders and d>=2000, original degrees
are d or d+1. Suppose the degree-(d+1) mass is exactly 2/5, and
every minimum-degree vertex has b_v/d in [61/100,63/100].
No constraint on the higher degree vertices' b_v is imposed.
Write H for the higher class, p=2/5. Centering its indicator gives
  sum_v (S_v-p*g_v)^2 <= (D-1+k)n*p(1-p) <= (3/5)nd.
At most 60n/d <= 3n/100 vertices have absolute error >d/10.
Let S be the remaining minimum-degree vertices; |S|/n>=57/100.
Their B_v>=91d/100, so no original triangle contains two members
of S (2*91d/100>k+R^2+R, as R=1).
Take T=V-S, t<=43/100. On S, q_v>=37d/100.
Hence the exact third-edge capacity requires
  (57/100)(37/100) <= t^2 (1+1/d)+(M/d)t*sqrt(1-t).
Since d>=2000, M^2<=5d/2 implies M/d<=1/25. The RHS is at most
  (43/100)^2*(1+1/2000)+(43/100)/25 < 2109/10000.
Contradiction.

For illustration the limiting histogram low mass 3/5, b/d=31/50,
high mass 2/5, b/d=1/25 passes the old row, high-budget-set and
variance conditions. Its triangle-edge class matrix
[[0,57/250],[57/250,39/250]] obeys the pairwise product capacities,
row demands and allowed-pair constraints. About 61.2% of its edges
are in triangles. The new partner bound fails (57/250>4/25);
the triangle-degree bound also fails. No claim that every earlier
condition passes.

## Audit

Local exact Python audit (source and output SHA256 respectively
4456296611e622b0977e63ae715ea56397049c3349ae9e3b17783dca8d0720b7
and 574033553c1b91980dda4dd153eda63067ff748ac0e69f9f7e5ebca73a4923e5):
218 actual C4-free graphs, 200 irregular, 20958 general subset ledgers,
13567 restricted partner ledgers, 3888 positive, 3768 sharp edge
capacities, 3480 proper partner sets. Two byte-identical executions.
9801 regular and 8001 irregular scalar threshold checks and both
limiting transport matrices passed. Small controls include atlas,
polarity and deleted-polarity, Petersen, Hoffman-Singleton and windmill.
No large near-band graph realization is claimed. The canonical Ramsey
root is still open.
