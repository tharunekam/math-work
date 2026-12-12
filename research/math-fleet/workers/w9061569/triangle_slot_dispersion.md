# Triangle-edge slot dispersion for actual C4-free graphs

Problem: Erdos552.erdos_552.parts.ii. Research only, not a root solution.
The new scope is unrelated to the previously ongoing rank-two twin leakage or
the preceding SRG-template discrepancy argument. No strongly regular hypothesis.

## Definitions and exact cell ledger

Let G be a nonempty finite simple C4-free graph, with order N, degrees g_v,
minimum d and maximum D. Let L be its leave: distinct vertices are joined
precisely if they have no common G-neighbor. Write ell_v=deg_L(v),
r_v=g_v-d, R=D-d, S_v=sum_{w in N_G(v)} r_w, k=N-1-d(d-1).
Let b_v count G-edges at v belonging to no triangle; put q_v=g_v-b_v.
Each triangle edge belongs to exactly one triangle. Counting unique 2-walk
endpoints gives ell_v+(d-1)r_v+S_v=k.

Fix v, U=N_G(v), and for u in U set P_u=N_G(u) minus (U union {v}).
The induced graph on U is a matching, since two neighbors in U of the
same vertex would yield a C4. Let tau_u be 1 if u has a mate in U, 0
otherwise. Put s_u=|P_u|=g_u-1-tau_u and delta_u=1-tau_u.
The P_u are disjoint, every member of P_u has u as its sole neighbor
in U, and H=V minus ({v} union U union all P_u) is the exterior.

For fixed u, call w in U allowed if w is neither u nor u's mate.
The G-edges between P_u and P_w form a matching (two incidences
from one endpoint would give a C4 via a parent). Let e_uw count these
edges, so e_uw<=min(s_u,s_w). There are no G-edges between P_u
and the cell of u's mate, since such an edge would close a C4 through
the parent edge. Every vertex in H has at most one neighbor in P_u.
Write e_uH for the total edges P_u--H; e_uH<=|H|.

The following exact identity holds:
  ell_u-b_u = sum_{w allowed}(s_w-e_uw) + |H|-e_uH.       (1)
Indeed leave neighbors of u within {v} union U union P_u that are
original neighbors of u contribute exactly to b_u. Other members of U
have common G-neighbor v with u; if u has a mate m, all P_m have common
neighbor m with u. For y in P_w for allowed w, a common neighbor with
u can only be in P_u, because y has no neighbor v or m. It is unique
if it exists. For y in H, the same statement holds because y has
no neighbor v or any member of U. This partitions every non-G-neighbor
leave incidence. Thus
  ell_u-b_u >= sum_{w allowed} max(0,s_w-s_u).             (2)
This is an actual local matching-slot restriction, including at ell_u=0
and with unequal original degrees.

## Symmetric triangle edge budget

Suppose uv is an original triangle edge and m is its unique third vertex.
At center v, u's cell has size d-2+r_u, while any w has size
d-2+r_w+delta_w. Sum the signed differences over allowed w:
  sum (s_w-s_u) = S_v-(g_v-1)r_u-r_m+b_v.
Using (2) and the exact row ledger for ell_u gives
  b_u+b_v+S_u+S_v <= k+r_u*r_v+r_m.                       (3)
This applies to every triangle edge without any regularity assumptions.
In particular if G is d-regular, b_u+b_v<=k. If u and v both have
minimum original degree, the right side is at most k+R.
If ell_u=b_u, (2) forces all allowed cell sizes to be at most s_u;
for minimum-degree u and a triangle edge uv, all allowed w therefore
have degree d and vw is itself a triangle edge.

Sum (3) over all ordered triangle edges to obtain
  2 sum_v q_v(b_v+S_v) <= (k+R^2+R) sum_v q_v.            (4)
For regular graphs, d>0, put rho=mean(b_v/d) and
variance=mean((b_v/d-rho)^2). Since R=S_v=0, expanding (4) gives
  variance >= (rho-k/(2d))(1-rho).                       (5)

## Mixing, irregular asymptotics and high-budget sets

The elementary identity A^2=diag(g-1)+J-L yields for centered f
  ||Af||^2 <= (D-1+k)||f||^2,                            (6)
using the max row sum of L, or 2|f_i f_j|<=f_i^2+f_j^2.
This standard centered bound is not claimed as a new discovery; earlier
W18 work used it. The new ingredient is the triangle-cell capacity (1).

At fixed-offset orders N=(d+j)^2+floor((d+j)/2)+eta, j fixed,
eta in {0,1}, k/d -> beta=2j+3/2. Since g_v(d-1)<=N-1,
R is uniformly bounded. Put alpha_d=mean(r_v), rho_d=mean(b_v/d).
Apply (6) to f=r-alpha_d*1. Then
 mean((S_v/d-alpha_d)^2)=O(1/d).
Indeed S=Af+alpha_d*g and g/d=1+O(1/d).
Also q_v/d=1-b_v/d+O(1/d), uniformly, and S_v/d is bounded.
Divide (4) by Nd^2, expand, and use Cauchy-Schwarz for the centered
error. Along any sequence with alpha_d->alpha and rho_d->rho,
  liminf variance(b_v/d) >= (rho+alpha-beta/2)(1-rho).    (7)
In the regular nearest band, asymptotically uniform triangle-free
degree fractions strictly between 3/4 and 1 are impossible.
This is not an obstruction to all graphs with that mean: dispersion
may be substantial.

An independent consequence of (3) is exact set capacity.
If T is any nonempty set all of whose vertices have
b_v+S_v>(k+R^2+R)/2, no internal original edge of T lies in a triangle.
For t=|T|/N and f=1_T-t*1, (6) and Cauchy-Schwarz give
 sum_{v in T} |N_G(v) intersect T|
 >= t sum_{v in T}g_v - |T| sqrt((D-1+k)(1-t)).
Every such incidence is triangle-free, so
  mean_{v in T}(b_v) >= td-sqrt((D-1+k)(1-t)).             (8)
No assumption on the degree or the distribution of T is used.
Asymptotically any positive-mass group whose b_v/d is bounded
above by s and bounded below by beta/2-alpha+epsilon must have
mass at most s (up to o(1)), by the mean-square concentration
of S_v/d. This is a joint distribution restriction, not merely
an inequality on the global mean.

## Explicit irregular nearest-band forbidden profile

Suppose d>=20000, N=d^2+floor(d/2)+eta. From g_v(d-1)<=N-1,
all degrees are d or d+1. Let p be the fraction of degree-(d+1)
vertices. The following profile is impossible:
  9/20 <= p <= 23/50,
  17/50 <= b_v/d <= 7/20 for every degree-d vertex.

Let H1 be the high-degree class, so S_v=|N_G(v) intersect H1|.
By (6), sum (S_v-p*g_v)^2 <= (5/2)d*N*p(1-p) <= (5/8)Nd.
At most 1000N/d <= N/20 vertices have |S_v-p*g_v|>d/40.
Let T be the remaining degree-d vertices. Then |T|/N>=
1-23/50-1/20=49/100. On T, S_v/d>=9/20-1/40=17/40.
Any triangle edge within T would, by (3), force
 (153/100)d <= b_u+b_v+S_u+S_v <= k+1 <= (3/2)d+1,
 impossible. All internal G incidences are therefore triangle-free.
Using the same calculation as (8) (which only needs this property),
 the mean internal degree on T is >=
 d*(49/100-sqrt(5/(2d))) > d*(49/100-1/50) > 7d/20.
This contradicts the stipulated b_v upper bound.

For illustration, the limiting histogram p=9/20, low b/d=17/50,
high b/d=1/50 passes the basic average two-walk and separate leave
row constraints: normalized expected leave degrees are 21/20 and
1/20 respectively; both exceed the stipulated b/d. Its overall
triangle-free incidence fraction is 49/250, so about 80.4% of its
edges would be in triangles. The new local budget excludes it.
No claim is made that it passes all earlier W103 or other worker
conditions, or that it is a realized graph.

## Verification and limits

The exact Python audit checks (1)--(5) on actual C4-free atlas,
Petersen, Hoffman-Singleton, polarity and deleted-polarity graphs,
with rational arithmetic for (5) and the finite threshold ledger.
TriangleSlotDispersion.lean formalizes six auxiliary finite-sum and
arithmetic implications, not the full graph extraction or asymptotics.
The graph theorem and mixing argument above are mathematical proofs.
The full Ramsey root remains open; the restrictions here only
exclude structural/distributional subfamilies at the actual bands.
