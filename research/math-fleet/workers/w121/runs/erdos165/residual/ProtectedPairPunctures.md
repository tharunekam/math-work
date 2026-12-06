# Exact protected-pair rank punctures in critical-witness fans

W121 generation 37, continued after TightGainUncrossing.md.
This is an auxiliary finite deletion theorem, not an asymptotic solution.

## Statement

Let F(A) be a semicomplete r-slot fan, with t_i,x_i,y_i, endpoints u,v,
and arc i->j denoting x_i y_j. Fix a nonempty subset H of slots,
h=|H|, and a desired rank drop g>=1. A protected-pair puncture Z
must delete t_i and retain BOTH x_i,y_i for every i in H. Other
vertices may be deleted freely. Define d_g(F;H) to be the minimum
size of such a puncture with residual rank at most k=r+1-g, or
infinity if none exists.

For each i in the full slot set define it to be BAD for H if BOTH
of the following conditions hold:

  * No j in H minus {i} has both arcs i->j and j->i.
  * There are no distinct j,l in H minus {i} with
    i->j, j->l, l->i (a directed three-cycle through i).

Let D_H be the set of bad slots.

The exact classification is:

* If k<h, no puncture is possible.
* If k=h, a puncture is possible iff D_H intersect H is empty;
  then its optimum cost is 3g+h-1.
* If k>=h+1, the optimum cost is 3g+h-1 precisely when
  D_H intersect H is empty and |D_H|<=g-1.
  In every other case its optimum cost is 3g+h.

In particular for a fully bidirectional fan and h>=2 every
feasible positive rank drop has cost 3g+h-1, while for h=1 the
feasible range is 1<=g<=r-1 and the cost is 3g+1.
The classification is unchanged if we require H to be EXACTLY the
set of slots with t deleted and x,y retained: all exhibited optima
have this property.

## Proof: lower bound and its equality structure

Let a,b be the indicators of deleting u,v, and let T,X,Y be the
three deletion index sets. Write p=|T intersect X|, q=|T intersect Y|.
The endpoint-plus-matching witnesses in FanDeletionProfile.md give

    g<=a+q,  g<=b+p.

Also |T|>=max(p,q)+h, since H is disjoint from X and Y,
and |X|>=p, |Y|>=q. Therefore

    |Z|=a+b+|T|+|X|+|Y| >= 3g+h-min(a,b) >= 3g+h-1.

If the cost is below 3g+h, equality must hold in all the above
bounds. Both endpoints are deleted, p=q=g-1, and
|T|=g-1+h, |X|=|Y|=g-1. As H is disjoint from the two
intersections, their union must have size at most g-1; each
has size g-1, so they coincide. Consequently there is a set P
of g-1 full deleted slots, disjoint from H, such that

    T=P union H,  X=Y=P.

Conversely every puncture of this form has cost 3g+h-1.
The problem is exactly when it achieves the rank cap.

## Proof: exact rank of the equality residual

After that deletion the remaining slot set L has k=r-g+1 slots.
It contains H. Each slot outside H has all three vertices; each
in H retains exactly its independent pair x_i,y_i. No endpoints
remain. Every independent set uses at most one full double slot,
by semicompleteness of the remaining arcs. The residual has an
independent set of size k (take all x), and rank at most k+1.

A set of size k+1 must use a full double slot i in L and one
vertex in every other slot. In slots outside H and i we can
replace a selected x or y by its t without creating any edges.
For j in H minus {i}, double i excludes x_j if j->i and excludes
y_j if i->j. A bidirectional incidence excludes both, making
such a set impossible. Otherwise exactly one direction exists:
if i->j, the only allowable choice is x_j; if j->i, the only
allowable choice is y_j. Among these forced choices the only
possible conflict is an arc j->l from a forced x to a forced y,
which together with i->j and l->i is the directed triangle
in the definition above.

Thus the residual rank is exactly k+1 iff L contains a bad
slot, and otherwise exactly k. To achieve the lower cost we
must delete all bad slots with the g-1 full slots P, and cannot
delete any protected slot in H. This is possible iff
D_H intersect H is empty and |D_H|<=g-1, provided k>=h.

If k>=h+1 and that condition fails, delete g complete slots
outside H, delete t_i for i in H, and leave both endpoints.
There are enough outside slots because r-h>=g. The remaining
semicomplete fan on r-g slots, possibly with some t's removed,
has rank at most r-g+1=k. Its cost is 3g+h, matching the
lower bound plus one.

Finally if k<h, the protected x_i are an independent set of
size h, so the problem is infeasible. If k=h, the protected
bipartite graph on x_i,y_i (i in H) is itself unavoidable.
The previous double-slot argument restricted to H says its rank
is h+1 iff H contains a bad slot, otherwise h. In the latter
case delete every full slot outside H, both endpoints, and the
protected t's. This is the lower-cost construction with
g-1=r-h. The former case is infeasible. Equivalently at k=h,
the bipartite graph must have a perfect matching by König's
theorem; in terms of A[H] this is a directed cycle cover.
All cases prove the classification.

For fully bidirectional A, if h>=2 every slot has a different
protected bidirectional neighbor, so D_H is empty. When h=1 the
protected slot itself is always bad, independent of A. These
give the stated special cases and show the arithmetic lower
bound is generally sharp. No orientation assumption beyond
semicompleteness is used for the main classification.

## Consequence for common neighborhoods in a genuine ambient graph

Keep the decomposition F,S,W of TightGainUncrossing.md. For
an independent J⊆W let B(J),U(J),g(J) be its support, core
neighborhood, and gain. If h distinct double-slot vertices t_i
are common neighbors of EVERY vertex of a nonempty J, then
each t_i lies in U(J). By triangle-freeness, no vertex of J
can touch x_i or y_i, because both are adjacent to t_i.
Thus U(J) is a protected-pair puncture at these h slots.

For positive gain, the exact deletion theorem implies

    |U(J)|-3g(J) >= max(1,h-1).

Indeed if h=1 the putative smaller cost cannot occur because
that protected slot is bad, and if h>=2 the general lower
bound suffices. Terminal gain is impossible because the
protected pairs survive. If gain is nonpositive, the same
bound follows from |U(J)|>=h. Therefore for every nonempty
subset of the independent common-neighbor pool J0,

    3|B(J)|+|U(J)| >= 3|J| + max(1,h-1).

The pool is independent since it is contained in a neighborhood
of at least one vertex. This is a strict capacitated Hall
inequality, not just an inequality at J0. Create three copies
of each exterior vertex and three resource copies of each
support vertex in S; give each fan vertex one resource copy.
Join all copies of an exterior vertex to all resource copies
of each of its neighbors. For an arbitrary nonempty set of left
copies, let J be the set of its underlying vertices. It has
at most 3|J| copies, and its resource neighborhood is exactly
3|B(J)|+|U(J)|. Hence after adversarial deletion of any at most
max(1,h-1) resource copies, Hall still covers the entire left
side. This establishes robust weighted Hall for every common
double-slot neighborhood, including the individual exterior
neighborhood of each t_i.

In particular no positive tight gain witness can be contained
in the neighborhood of a double-slot vertex. More generally
any tight positive gain block cannot delete even a single t_i
while retaining both of its private neighbors (without assuming
all vertices share t_i). This rules out some equality scenarios
in the simultaneous-gain analysis. The new robustness applies
to deletion-critical graphs, where the individual t_i have high
minimum degree and two core neighbors, but does not by itself
bound the number of double slots or the asymptotic constant.
