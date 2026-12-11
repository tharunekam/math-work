# Private-cover boundary rigidity (G23)

Continuation of leave_support_rigidity.md, not a new root solution. Let G
be a finite simple C4-free graph and S a set of s>=2 vertices, all of
degree g, with every vertex outside S of degree s+1. The complement is
nonempty. Put B=|g-s|. Write a_v=|N(v) intersect S| for every v, and split
the outside vertices into H (a=0), P (a=1), M (a>=2). Write h=|H|.
For i in S, P_i consists of the private rows whose unique marked
neighbor is i, and n_i=|P_i|. For v in M write p_v=|N(v) intersect P|.
The statements apply to actual graphs, regardless of the leave spectrum.

## 1. Local weighted ledger

For any v outside S the two-walk bound is sum_{u~v} a_u <= s:
each endpoint in S has at most one common neighbor with v. If v is
private with marked neighbor i, its s outside neighbors consist of
private, multi and uncovered rows. Substituting gives
    a_i + sum_{u~v,u in M}(a_u-1) <= |N(v) intersect H|.       (1)
For any fixed uncovered vertex z, it has at most one neighbor per
private cell P_i (otherwise z and i have two common neighbors).
Summing (1) over private rows yields
    sum_{i in S} n_i a_i + sum_{v in M} (a_v-1) p_v <= h*s.   (2)

For v in M, at least s+1-a_v-p_v-h outside neighbors belong to M.
The two-walk bound, with nonnegative contributions from S, gives
    p_v >= s+2-2*a_v-2*h.                                   (3)
Call v light if 2<=a_v<=h+1 and heavy if a_v>=h+2. Equation (1) says
heavy vertices have no private neighbors, whereas (3) gives p_v>=s-4h
for light vertices. This controls both the internal marked edges and
multiple covers using a single budget rather than separately.

## 2. Exact fully covered boundary (no largeness hypothesis)

If h=0, every multi vertex has no private neighbor. By (3) its marked
neighborhood has size at least ceil((s+2)/2). Two such vertices would
have at least two common marked neighbors, impossible. A single multi
vertex would have all its s+1 neighbors in S of size s, also impossible.
Hence M is empty, so all outside rows are private. Counting cut edges,
    N=s*(g+1)-sum_{i in S}a_i.
The leave degree of a private row is
    ell=N-1-s*(s+1)-(g-s-1)
       =(s-1)*(g-s)-sum_{i in S}a_i >=0.
Thus g>=s; since a_i<=s-1, every marked vertex has a private neighbor,
and (1) then forces a_i=0 for all i. Consequently
    N=s*(g+1), n_i=g.
Every private vertex has s outside neighbors, with at most one in each
of the s private cells (unique common neighbor with the corresponding
marked vertex). It must have exactly one in every cell, including its
own. Each induced private cell is a perfect matching, hence g is even.
If g=s, s is even and each private row has odd original degree s+1
and leave degree zero. This is impossible: every neighbor of a
leave-isolated vertex has a common neighbor with it, so the induced
neighborhood is a perfect matching. Thus g>s. In a nonregular graph
(g != s+1) this gives g>=s+2.

This result does not assume equitability; exact full cover forces it
at the private-cell level. It excludes the lower-degree minority
on this boundary, and every prime order for this fully covered profile.

## 3. Robust bounded-hole extension

Assume s>=(h+2)*(B+4*h+3). This explicit threshold is not claimed optimal. From (2),(3),
    sum_{light v}(a_v-1) <= h*s/(s-4h) < h+1,
so the integer sum and number of light vertices are at most h.
For a heavy row, p_v=0 and (3) gives 2*a_v>=s+2-2h. Three heavy rows
would have total marked-neighborhood sizes at most s+3, since pairwise
intersections are at most one. This contradicts s>6h+2.
There are thus at most two heavy rows. Each has at most h+h+1 outside
neighbors (holes, light rows, one other heavy), hence a_v>=s-2h.
Two such neighborhoods would intersect in at least s-4h>1 marked
vertices. Therefore there is at most one heavy row. If it exists, its
outside degree b=s+1-a_v satisfies 1<=b<=2h.

In fact the single heavy row is also impossible. Every hole has at
least s+1-[(h-1)+(h+1)]=s+1-2h private neighbors, since all its
s+1 neighbors are outside S. If it neighbored the heavy row, its
two-walk sum would be at least 2*(s+1-2h)>s. Every light row
has at least s-4h private neighbors; if it neighbored the heavy row,
its two-walk sum would be at least (s-4h)+(s+1-2h)>s. Thus the heavy
row cannot neighbor a hole or a light row. It has no private neighbor
and no other heavy row. All its neighbors would belong to S, impossible
because its degree is s+1. Therefore M consists entirely of at most h
light rows. Retain the weaker count h+1 for the next estimates.

There are at most h+1 multi rows. A marked vertex without a private
neighbor has at least g-(h+1)>=s-B-h-1 marked neighbors. Two such
vertices would share more than one marked neighbor by the threshold.
If there is one such vertex, all of its marked neighbors have private
neighbors; (1) forces a_i<=h at those vertices, and their cells have
size n_i>=g-h-(h+1)>=s-B-2h-1. Since all these marked neighbors have
a_i>=1, their contribution to (2) is at least
    (s-B-h-1)*(s-B-2h-1)>h*s,
a contradiction. Thus all marked vertices have private neighbors and
a_i<=h. Also n_i>=s-B-2h-1 for every marked vertex.

Let C=max(B+2h+1,4h). Applying (2) with the lower bounds on the private
cell sizes and light private-neighbor counts,
    (s-C)*(sum_{i in S} a_i + sum_{light v}(a_v-1)) <= h*s.
Since s>(h+1)*C, the integer budget
    E0 = 2*e(G[S]) + sum_{light v}(a_v-1) <= h.               (4)
All elementary threshold comparisons follow from the new threshold:
C<=B+4*h+3 and s>(h+1)*C; also s>4*h*(h+1), s>6*h+2,
s>2*B+2*h+3. Both factors in the displayed product are at least
s/2, since s>=2*(B+2*h+1), and s^2/4>h*s.
This also gives e(G[S])<=floor(h/2).

Counting the cut between S and its complement gives the exact order
identity
    N=s*(g+1)+h-E0.
Consequently
    s*(g+1) <= N <= s*(g+1)+h.
This is a single one-sided short order band, not merely an O(s) estimate.

A further exact observation holds even without the largeness threshold:
for z in H the two-walk sum equals
    s+1-deg_H(z)+sum_{v~z,v in M}(a_v-1) <= s.
Hence deg_H(z)>=1+sum_{v~z,v in M}(a_v-1). In particular the
uncovered induced graph has minimum degree at least one if nonempty;
exactly one hole is impossible for any s.

A private vertex has leave degree ell=(s-1)*(g-s)+h-E0.
Since h<s-1 and ell>=0, g>=s. If g=s, N=s*(s+1)+r with 0<=r<=h,
and ell=r. The total original degree N*(s+1)-s must be even, so s is
even and then N and r are even. Since the private original degree
s+1 is odd, ell cannot be zero. Hence 2<=r<=h. In particular a
lower-degree exceptional class is impossible with at most one hole
under the stated threshold.

## 4. Actual positive controls

For q=2^a>=4 take q-2 distinct nonzero labels x in GF(q), one marked
vertex per label, and q private vertices (x,y) per label. Join each
marked vertex to its private cell; join private rows (x,y),(z,w)
precisely when y+w=x*z. The self-cell shift x^2 is nonzero, so no
loops. Symmetry is immediate. Two private rows of the same label have
no common private neighbor, and exactly one common marked neighbor.
For two different labels x,z, a common private neighbor with label
t must solve (x+z)t=y+w, which has at most one solution; no common
marked neighbor exists. Two distinct marked vertices have disjoint
cells, and a marked vertex and any private vertex have at most one
common neighbor because each label is met at most once. Thus the
construction is genuinely C4-free. It has s=q-2, g=q, outside degree
s+1=q-1, N=(q-2)(q+1), h=0. This attains the exact product bound and
shows the higher-degree exception branch is nonvacuous. A two-hole
extension attains the other endpoint. Choose labels GF(q)^* minus
{t0} for t0 != 0, and set r=t0^2. The inversion x -> r/x permutes the
labels. Add two vertices z0,zr, join them, and join z0 to every (x,0)
and zr to every (x,r). Delete the matching (x,0)--(r/x,r).
Each old private vertex keeps its degree. Both new vertices have
degree s+1 and no marked neighbors. Within either selected set,
distinct vertices have no common old neighbor (the required slope is
zero, not a label). Every old edge between the two selected sets was
deleted, so no four-cycle contains the new edge. The two new
neighborhoods in the old graph are disjoint, so no other four-cycle
uses both new vertices. Thus the extension is C4-free, with h=2,
M empty, S independent and N=s*(g+1)+2. This supplies genuine
positive-hole controls and proves the upper endpoint is sharp.

The result requires exactly s=d0-1 exceptional vertices of one common
degree, with bounded uncovered rows. It does not assert this profile
is forced by the earlier almost-cover theorem, which only gives
s=d+O(1), O(1) wrong gaps, and O(d) nonprivate majority rows.
It does not establish universal forbidden orders or resolve the
regular case. W18 centered estimate and W103 rounded-cut attribution
preserved. Five scalar Lean auxiliaries requested in
regular/PrivateCoverRigidity.lean; acceptance requires actual receipt.
