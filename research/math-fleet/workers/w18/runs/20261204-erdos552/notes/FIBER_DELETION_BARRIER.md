# A saturation barrier for interpolation by deleting field-cover fibers

Date: 2026-12-04 UTC. Worker w18, full Erdős 552(ii).

This is an elementary paper derivation, not a Lean-checked theorem. It
concerns a specific construction and a specific class of repairs. It is
not an obstruction to arbitrary covers or to the all-orders graph family.

## 1. The field cover and its induced fiber deletion

Let F be a finite field of order q. On F × F, join (i,x) and (j,y) when

    i ≠ j and x+y=ij.

Each of the q fibers {i} × F is independent, and each pair of distinct
fibers is joined by a perfect matching. The graph is C4-free: for two
vertices in distinct fibers, a common neighbor's fiber coordinate is
uniquely determined by subtracting the two adjacency equations; two
distinct vertices in the same fiber have no common neighbor.

Delete g complete fibers and retain all vertices in the remaining fiber
set S, with |S|=q−g. The induced graph G_S has

    N=q(q−g),    degree=q−g−1.

The question addressed here is whether adding edges on these same
remaining vertices, while retaining all G_S edges, can restore a degree
within a fixed constant of sqrt(N).

## 2. Nonedges in different fibers have many surviving three-edge paths

Fix u=(i,x), v=(j,y), with i,j in S, i≠j, and u,v nonadjacent. Put

    s=x+y,    a=s−ij ≠ 0.

For each k other than i and j, set

    l=i+a/(j−k),
    z=(k, ik−x),
    w=(l, kl−ik+x).

The three adjacency equations for u−z−w−v hold because

    l(j−k)+ik=s.

The value l is never i. For this to be a path on four distinct fibers,
we additionally exclude l=j and l=k. The former excludes at most one k;
the latter is a nonzero quadratic equation and excludes at most two.
There are initially q−2 possible k. The fractional linear map k↦l is
injective, so requiring k,l in S excludes at most 2g further values.
Consequently there are at least

    q−5−2g

surviving three-edge paths between u and v.

These paths are edge-disjoint. Their first edges are distinct, their last
edges are distinct, and none of their middle edges touches u or v. A
middle edge could be repeated only with its endpoints interchanged.
Those two endpoints would then be two distinct common neighbors of u
and v, contradicting C4-freeness. Therefore adding this nonedge requires
deleting at least q−5−2g old edges if the resulting graph is to remain
C4-free. This last statement is a bound for one added edge; it is not
summed over different repairs, whose obstructing paths may overlap.

## 3. Nonedges inside one fiber

Now fix distinct u=(i,x), v=(i,y), and put a=i²−x−y. If a≠0, choose

    k≠i,    l=i+a/(k−i),
    z=(k, ik−x),    w=(l, kl−ik+x).

Again u−z−w−v satisfies all adjacency equations. Here l≠i automatically;
l=k excludes at most two values of k. Removing the g forbidden k-fibers
and the g forbidden l-fibers leaves at least

    q−3−2g

three-edge paths. They are edge-disjoint by the same argument (in fact
u and v have no common neighbor at all).

If a=0, there is no three-edge path. To see this, any such path would
have fiber sequence i,k,l,i with k,l≠i; its adjacency equations give
(k−i)(l−i)=a=0, impossible in a field. Thus precisely the potential
within-fiber pairs

    x+y=i²,    x≠y

escape this obstruction. They form a matching in each fiber: each x has
at most one partner y=i²−x. Fixed points are loops and are excluded.

## 4. Consequence for edge additions retaining the old graph

Assume 2g<q−5, so the lower bound for paths between distinct fibers is
positive. Every new edge of a C4-free supergraph of G_S on the same
vertices must belong to one of the within-fiber matchings in Section 3.
Thus every vertex gains at most one edge and

    maximum degree ≤q−g.

In particular its minimum degree has deficit at least

    sqrt(q(q−g))−(q−g)
      = g(q−g)/(sqrt(q(q−g))+(q−g)).

When 0≤g≤q/2 this is at least g/4. Therefore, for an unbounded number of
deleted fibers with 2g<q−5, adding edges while keeping the surviving
field-cover edges cannot give a uniform additive minimum-degree deficit.

This does not rule out removing and rebuilding a substantial part of the
old edge set, changing the vertex/fiber structure, or constructing a
different cover from scratch. It records why the direct strategy of
deleting many full fibers and then merely filling missing edges fails.

## 5. Connection to the active global route

Deleting only a bounded number of fibers is useful: it interpolates
bounded gaps between admissible cover parameters, as proved in
`COVER_ROUTE.md`. This result explains why the same operation cannot
bridge unbounded prime-power gaps by simple edge additions. A successful
construction beyond those gaps still needs a different global mechanism.
