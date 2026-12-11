# Wrong-gap internal pole rigidity (G23)

Continuation of leave_support_rigidity.md and private_cover_rigidity.md.
W18 centered bound and W103 rounded-cut attribution preserved. No claim
of a solution to the Ramsey root. All statements concern actual simple
C4-free graphs, not prescribed Gram factors.

## 1. Finite wrong-gap elimination

Let G have N vertices and let k be a degree attained in G. Let
S={i: deg(i)!=k}, s=|S|, and a_v=|N(v) intersect S| for ALL vertices v.
For a fixed leave value ell0 set
    Hgap=N-1-k*(k-1)-ell0 != 0.
Define the wrong-gap set W={i in S: deg(i)-k != Hgap}, w=|W|.
Let b count outside vertices whose leave differs from ell0. Write
H,P,M for outside rows with a_v=0,1,>=2, with h=|H|, r=|M|.
Take an integer C>=1 such that all degrees lie in [s-C,s+C],
w<=C and b<=C. Assume
    s>=max(30*C,4*C+24,12).                              (T)
Then w<=1; every wrong-gap vertex has its entire neighborhood in S.
Moreover h+r=b exactly. At most one vertex of S lacks a private
neighbor; if it exists, its entire neighborhood lies in S.

Proof. For v outside S,
    ell_v=N-1-k*(k-1)-sum_{j~v,j in S}(deg(j)-k).
Thus every good outside row has gap sum Hgap and h<=b. Fix i in W.
Partition outside neighbors of i into bad rows, good rows with another
wrong-gap neighbor, and remaining good rows. There are at most b of
the first type and w-1 of the second, by the unique common-neighbor
property at i. A row of the last type must have >=2 correct-gap
neighbors: with t=0 such neighbors, the wrong gap would equal Hgap;
with t=1 the wrong gap would be zero, impossible. Distinct rows of
the last type have disjoint correct-gap neighborhoods (otherwise a
pair i,j would have two common neighbors). Hence there are at most
(s-w)/2 of them. This gives the exact finite incidence bound
    2*a_i >= 2*deg(i)-2*b-w-s+2.                         (1)
In particular a_i>=s/2-3*C.

For ANY i in S and outside neighbor v of i, the two-walk count into
S at v is <=s. At least k-a_v-h of its outside neighbors have a>=1.
Together with the contribution a_i this gives the independent transfer
    a_v >= a_i+k-s-h.                                    (2)
Consequently every outside neighbor of a wrong-gap row has
a_v>=s/2-5*C>=s/3. The universal ordered-pair ledger is
    sum_v a_v*(a_v-1)<=s*(s-1).
For a_v>=s/3 and s>=12 one has a_v-1>=s/4, hence each such vertex
consumes at least s^2/12 of the ledger. There are at most 11 such
vertices. Therefore a_i>=deg(i)-11>=s-C-11. If an outside neighbor
v still exists, (2) gives a_v>=s-3*C-11. But a_i+a_v<=s+1 since
distinct vertices share at most one marked neighbor. Contradiction
by (T). Thus every wrong-gap vertex has a_i=deg(i). Two would violate
the same intersection capacity since both have a>=s-C. This proves
w<=1. Now no outside row sees a wrong gap, so its leave is ell0 iff
a_v=1 (because Hgap!=0). Thus h+r=b.

If a marked vertex i has no private neighbor, every outside neighbor
is a multi row. Hence a_i>=s-C-r>=s-2*C, and by (2) any outside
neighbor v has a_v>=s-4*C. Their intersection is >1 by (T).
Thus a_i=deg(i), and the same intersection bound gives uniqueness.
Call this vertex an internal pole. A wrong-gap vertex is necessarily
that pole.

## 2. Single-pole reduction, including correct-gap poles

Let u=s+1-k. At a private row v of i in S the previous private-row
ledger applies to arbitrary S:
    a_i + sum_{z~v,z in M}(a_z-1)<=u+|N(v) intersect H|.
A heavy outside multi row with a_z>=u+h+2 cannot neighbor a private
row. It has a_z>=k-(h+r-1)>=s-2*C+1. Two heavy rows cannot coexist,
by the common-neighbor intersection bound. Every other nonprivate
outside row y has a_y<=u+h+1<=2*C+2 and at least
k-a_y-(h+r-1)>=s-4*C-1 private neighbors. If y neighbors a heavy row,
its two-walk count into S exceeds s, since
    (s-4*C-1)+(s-2*C+1)>s.
So a heavy row has no outside neighbor, and all k of its neighbors
are in S. This is an exterior pole. An exterior and an internal pole
cannot coexist since their marked neighborhoods overlap in >=2 points.

Extract the unique pole, if present, from the vertex set, and take
the marked core T=S minus the internal pole, if any, of size t.
All core vertices have common degree g=k+Hgap and a private cell.
All ordinary vertices (neither core nor pole) have degree k; their
marked neighborhoods are unchanged by the extraction, since the
internal pole has no outside neighbor. Every pole neighbor is in T.
Write p for the original degree of the pole (if present), epsilon=1
if it exists and 0 otherwise, and M' for the ordinary multi rows.
Put
    E=2*e(G[T])+sum_{v in M'}(a_v-1).
Counting core incidences gives the exact order identity
    N=t*(g+1)+h-E-epsilon*(p-1).                        (3)

The core must satisfy t>=k-1. In fact every private vertex has k-1
ordinary neighbors; with the two-walk count into T, if t<k-1 it
must have a hole neighbor. Each hole meets at most one private
vertex in each cell, giving |P|<=h*t. But N>= (s-C)*(s-C-1)+1 by
the minimum degree two-walk bound, and |P|=N-s-b> C*s under (T).
Contradiction. This argument needs no equitable partition.

## 3. Sharp boundary t=k-1, now allowing a wrong-gap pole

At this boundary a core vertex i with a private neighbor has
a'_i=|N(i) intersect T|<=h by the private-row ledger into T. Every
ordinary multi row v has a private neighbor (its original marked
degree <=2*C+2 and it has at most C-1 other nonprivate ordinary
neighbors); the same ledger then gives a_v<=h+1. Write r'=|M'|.
Let n_i be private cell sizes and p_v the number of private
neighbors of v in M'. Since a core vertex can have at most one
pole neighbor,
    n_i>=g-h-r'-1,
    p_v>=k-a_v-(h+r'-1)>=t+1-2*h-r'.
The weighted private-row ledger into T, summed over all private rows,
is
    sum_i n_i*a'_i + sum_{v in M'}(a_v-1)*p_v <= h*t.
Each hole meets at most one private row per cell. With
    D0=max(0,t-g+h+r'+1,2*h+r'-1),
this implies (t-D0)*E<=h*t. If t>(h+1)*D0 then integrality gives
E<=h. This condition is automatic for sufficiently large t with C
fixed. Hence
    t*(g+1)-epsilon*(p-1)<=N<=t*(g+1)-epsilon*(p-1)+h.     (4)
An exterior pole is impossible here because it would have degree
k=t+1 but only t possible neighbors. If a pole exists it is internal,
p>=s-C and p<=t. A private vertex has leave
    ell0=(t-1)*(g-t)+h-E-(p-1)>=0.
As p>h+1, this forces g>=t+1; but g!=k=t+1, so g>=t+2. Thus the
internal pole is necessarily a wrong-gap vertex. Its degree is below
the majority degree, while every core vertex has degree above the
majority degree. This gives a genuinely three-degree alternative.

If h=0, E=0, so there are no internal core edges or ordinary multi
rows. Every private row has exactly one neighbor in each private
cell, including its own (at most one in each, and exactly t such
neighbors). All intercell matchings are perfect and all cells have
the same size. They have sizes g or g-1 depending on pole adjacency.
The pole has positive degree; equal sizes therefore force it to
meet ALL core vertices. In particular
    p=t, g odd, N=t*g+1.                                 (5)
The parity follows because each cell of size g-1 has an internal
perfect matching. These conclusions extend the previous exact
product boundary to the genuinely three-degree case, not a proof of
nonexistence at all prime orders.

## 4. Integration with inherited support stability

For fixed B and bounded additive excess in m=d+O(1), the earlier
cover branch of leave_support_rigidity.md gives s=d+O(1), original
degree range O(1), and w=O(1). Its q0=|{i in S:ell_i=ell0}|=O(1)
bound gives b=m-s+q0=O(1). Choose fixed C bounding these quantities
and all |deg(v)-s|. Then (T) holds for all sufficiently large d.
Hence the asymptotically surviving cover branch has NO dispersed
wrong-gap vertices: all correct-gap vertices form the core, and
at most one wrong-gap vertex exists, necessarily the internal pole.
The outside nonprivate count is bounded, not merely O(d).

## 5. Genuine positive controls and scope

Use the previous characteristic-two private-cell construction with
t=q-2 labels, q private rows per cell, ordinary degree k=q-1.
Join one new vertex to all t marked vertices and to nothing else.
All marked degrees become g=q+1, pole degree p=t=q-2. Distinct marked
vertices originally had no common neighbors; adding the pole gives
exactly one. The pole and a private vertex share at most its unique
marked neighbor, and the pole and a marked vertex share none. Thus
the graph remains C4-free. The former two-hole extension also works:
the new pole has no ordinary neighbors, so no additional four-cycle
can occur. The two orders are (q-2)*(q+1)+1 and +3 respectively,
attaining both endpoints of (4) with h=0 and h=2. At q=64 they have
orders 4031 and 4033 and satisfy (T) with C=2, w=1. The genuine
even-characteristic projective polarity graph gives the exterior
pole alternative.

Exact local Python audit and repeat replay passed; the executable
and JSON are supplied as attachments. Source SHA256
9e7b1c305641aef8b42adc25254446c96606eaa8c17c588280dd791e5ff842b1;
JSON SHA256
6c9e0755727ba22f95da64cdde837516a2ad6882c05f4356ef1711b00413ffbc.
Six Lean auxiliaries requested in regular/WrongGapPole.lean. The
complete graph-level extraction is mathematical, not kernel-certified
by the scalar/finite-sum lemmas alone. Neither the boundary t>k-1
nor arbitrary high-support or regular witnesses are excluded.
