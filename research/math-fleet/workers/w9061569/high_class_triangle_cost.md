# High-class triangle variance cost (G24)

Research for Erdos552.erdos_552.parts.ii, not a solution of the root. Inherit
the triangle-slot edge inequality and W18 centered adjacency norm estimate;
do not claim those as new. The new ingredient is charging each required
one-high-two-low triangle to *reciprocal* centered degree variance at its
two low endpoints, rather than the previous unweighted partner-edge budget.

## Exact local and global ledgers

For an arbitrary finite simple C4-free graph, mark a subset H. Write s_v
for the number of original neighbors in H, g_v for the original degree,
b_v for its incident triangle-free original edges, ell_v for its leave
degree. Write a_v for the number of triangles containing v in H and two
vertices outside H. The neighbors of v induce a matching, and at most s_v
of the g_v-s_v outside-H neighbors can be paired with a marked neighbor.
At most b_v further neighbors are unmatched. Thus
  g_v <= 2*s_v + b_v + 2*a_v.                         (1)
Every original edge belongs to at most one triangle, so b_v<=ell_v and
g_v-b_v is even. The number of one-H-two-outside triangles through an
outside vertex u is at most s_u, since each consumes a distinct edge
from u to H. Consequently for any real z, and any family F of such
triangles with outside endpoints u,v,
  sum_{uvw in F} ((s_u-z)^2/s_u+(s_v-z)^2/s_v)
       <= sum_{u outside H} (s_u-z)^2.                (2)
Zero s_u terms need not be divided: such a vertex cannot occur in F.
The per-edge charge obeys the exact Cauchy inequality
  (s_u-z)^2/s_u+(s_v-z)^2/s_v >= (s_u+s_v-2z)^2/(s_u+s_v).
This holds because the difference equals z^2(s_u-s_v)^2 /
(s_u*s_v*(s_u+s_v)), a nonnegative rational quantity.

## Nearest-square order, forced triangles

Let d>=4 be the minimum degree, N=d^2+floor(d/2), t=floor(d/2),
k=N-1-d(d-1)=d+t-1. Counting distinct two-walk endpoints gives
g_v(d-1)<=N-1, hence g_v in {d,d+1} for d>=4.
Let H={v:g_v=d+1}, h=|H|, p=h/N. The row identity on H is
  ell_v+s_v=t.
Combining it with (1) and b_v<=ell_v gives
  2*a_v >= d+1-2*t+ell_v.                            (3)
In particular every v in H participates in at least one such triangle:
if d is odd, d+1-2t=2; if d is even, g_v=d+1 is odd, hence
b_v>=1 and ell_v>=1. Thus the total number of HLL triangles is at
least h. This last bound uses the lower of the two nearest-square
orders (eta=0); do not claim it for eta=1.

For f=1_H-p*1, write W=||Af||^2, R_H=sum_{v in H}ell_v and
R=sum_v ell_v. Let L be the leave adjacency matrix. The exact square
identity gives
  W=sum_v(g_v-1) f_v^2 - f^T L f,
  f^T L f=p^2 R-2p R_H+1_H^T L 1_H.
Here R=N(k-2dp) by the degree-square row sum.
Therefore
  W <= Nd p(1-p)-p^2 N(k-2dp)+2p R_H.                (4)
We used g_v-1<=d, and nonnegativity of the last term in f^T L f.
The inherited centered bound M^2=D-1+k<=5d/2 implies
  sum_{v in H}s_v >= p(d+1)h-M Np(1-p),
using f^T Af=1_H^T Af plus a correction: explicitly,
  1_H^T Af=f^T Af+p*1^T Af, and
  1^T Af=g^T f=Np(1-p)>=0.
Thus the stated lower bound follows from f^T Af>=-M||f||^2.
Since R_H=ht-sum_H s_v,
  0<=R_H/(Nd)<=p(1/2-p)+(M/d)p(1-p).               (5)
The positive correction from g^T f only strengthens the inequality.

## Finite theorem: at least N/(10d) exceptional low vertices

Suppose d>=10000 and p>=49/100. Let X be the degree-d vertices
with b_v<49d/100. Then
  |X| >= N/(10d).
Proof: M/d<=1/50 by M^2<=5d/2 and d>=10000.
Since p>0, (5) implies p<=1/2+(1-p)/50<51/100.
Also p(1/2-p)<=1/200 and p(1-p)<=1/4. So R_H/(Nd)<=1/100.
As k/d>=149/100, (4) gives
  W/(Nd) <= 1/4 - (49/100)^2*(47/100)
                    + 2*(51/100)*(1/100) < 3/20.
At most d|X| HLL triangles meet X, since each such triangle
consumes an original H--X edge. Hence at least h-d|X| HLL
triangles have both low endpoints outside X.
For any such triangle uvw (w in H), the previous triangle-slot
edge inequality at the low-low edge gives
  b_u+b_v+s_u+s_v <= k+1 <= 3d/2.
Thus s_u+s_v<=52d/100. With z=pd and p>=49/100,
the charge in (2) is at least
  (2pd-s_u-s_v)^2/(s_u+s_v)
       >= d*(46/100)^2/(52/100) > 2d/5.
For low vertices, (s_u-pd)^2 is precisely their contribution to W.
Equations (2) and (4) now bound the good HLL triangle count by
  (3/8)N.
Since (3) forces at least h HLL triangles in total,
  d|X| >= h-3N/8 >= (49/100-3/8)N > N/10.
This excludes the entire profile with all low b_v>=49d/100, without
assuming anything about high triangle-free degrees.

## Limiting strengthening (uniform lower bound)

If p tends to 1/2 along a sequence at the same eta=0 order, (5)
gives R_H=o(Nd). The exact identity for W and R/(Nd)->1/2
implies W/(Nd)->1/8: the first term divided by Nd tends to 1/4,
and 1_H^T L 1_H<=R_H. If all low b_v/d>=b0 for a fixed
b0>1/4, every HLL low-low edge has (s_u+s_v)/d<=3/2-2b0.
When b0>=3/4 the pair capacity is already impossible. Otherwise
(2), (3) and the limit of W give
  (1/2)*(2b0-1/2)^2/(3/2-2b0) <= 1/8,
hence b0 <= (3+sqrt(17))/16 = 0.445194... .
Thus the infimum low triangle-free fraction cannot uniformly
stay above this threshold. The finite result is stronger than
a mere existence of an exceptional vertex at b0=0.49.

The limiting histogram with high mass 1/2, b_high/d=0, b_low/d=1/2
satisfies the previous degree-row and triangle-slot variance tests,
and the partner and third-edge capacities at equality. Its limiting
ordered triangle-edge incidence matrix in low/high order is
[[0,1/4],[1/4,1/4]]. The new result excludes a uniform realization
near this profile at eta=0 and forces at least order d exceptional
low vertices. It does NOT exclude that limiting empirical law if
a vanishing fraction of exceptions occurs. No claim of separation
from every earlier lattice test or of general Ramsey nonexistence.

## Verification scope

Exact Python audit: actual C4-free atlas, polarity and deleted-polarity
graphs, Petersen, Hoffman-Singleton and windmill; arbitrary marked
sets test (1), (2) and the exact centered square identity. There are
no actual irregular nearest-band controls with degrees d,d+1 in
the tested collection; the high-class specialization is checked
arithmetically, not via a large extremizer. Lean module covers local
arithmetic, reciprocal weight inequality, finite sum capacity and
threshold arithmetic; full graph extraction remains mathematical.
