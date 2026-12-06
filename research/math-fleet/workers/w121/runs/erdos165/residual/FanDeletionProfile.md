# Exact deletion profile of semicomplete critical-witness fans

W121 generation 36, auxiliary finite result, not an asymptotic Ramsey solution.
Continue CriticalWitnessFans.md. For a loopless semicomplete digraph A on r
slots, write F=F(A) for the triangle-free fan with vertices u,v and triples
t_i,x_i,y_i, edges uv, ux_i, vy_i, t_i x_i, t_i y_i, x_i y_j for arcs i->j.
Its rank is r+1 (previous note).

For 0<=g<=r+1, let d_g(F) be the minimum number of deleted vertices needed
to leave rank at most r+1-g. Then, uniformly over all orientations,

    d_0(F)=0,
    d_g(F)=3g for 1<=g<=r,
    d_{r+1}(F)=3r+2.

In particular the deletion profile is independent of all the cross arcs,
including bidirectional ones. The result is exact for r=0 as well.

## Proof

Let Z be a deletion set, a,b the zero-one indicators of u,v in Z, and
T,X,Y the sets of indices whose t,x,y vertices respectively belong to Z.
Put p=|T intersect X|, q=|T intersect Y|. The induced graph on
{u} union {t_i,y_i: all i} is an isolated vertex and r disjoint edges.
The analogous v,t,x graph is another isolated vertex plus matching.
Their residual ranks after deletion are respectively r+1-a-q and
r+1-b-p: choose one survivor from each surviving edge and the endpoint
if present. Thus a+q>=g, b+p>=g whenever the required rank cap holds.
Also |T|>=max(p,q), |X|>=p, |Y|>=q. Consequently
    |Z| = a+b+|T|+|X|+|Y|
        >= a+b+(g-min(a,b))+(g-b)+(g-a)
        = 3g-min(a,b) >= 3g-1
for g>=1. If |Z|<3g, all inequalities must be equalities, so a=b=1,
p=q=g-1, and T=X=Y with size g-1. (Intersection inclusion and equality
of cardinalities imply the set equalities.) If g<=r there is an intact
slot i. Both x_i,y_i and every t_j of the other intact slots then form
an independent set in the residual of size r-(g-1)+1=r-g+2, impossible.
This proves the lower bound 3g for g<=r. For the upper bound delete any
g complete triples; what remains is a semicomplete fan on r-g slots,
of rank r-g+1 by the earlier theorem. Rank zero requires every vertex
deleted, giving the final case.

A useful structural refinement: if exactly 3g vertices are deleted and
neither endpoint is deleted, the two matching inequalities force
|T|=|X|=|Y|=g and T=X=Y. Thus the only optimal punctures avoiding both
endpoints are unions of g full slots. If exactly u is deleted and
g>=1, equality forces g-1 full slots and one partially removed slot i
with t_i,x_i deleted and y_i retained. The cap holds iff every intact
slot j has arc j->i. Indeed if j->i is absent, y_i,x_j,y_j and all
other intact t vertices give rank r-g+2. Conversely, if all intact j
have j->i, an independent set containing y_i excludes v and every
intact x_j, hence uses at most one vertex per intact slot plus y_i.
A set omitting y_i is in the smaller fan and respects the cap. The
case deleting v only is the reversed statement (x_i remains and i->j
for every intact j). These assertions extend to a complete classification of the optimum
punctures deleting both endpoints, as follows.

Assume 1<=g<=r, both endpoints deleted, and cost exactly 3g. Then
|T|+|X|+|Y|=3g-2, and the matching inequalities force all three
cardinalities >=g-1. Thus precisely one is g and the other two g-1.

* If X has size g, then T=Y subset X has size g-1. There are g-1
  full deleted slots and a partial slot i retaining t_i,y_i. This
  reaches the rank cap iff g=r: if any other slot k is intact,
  x_k,y_k together with the t vertices of all other surviving slots
  exceed the cap; if no slot is intact the remaining edge has rank one.
  The case Y of size g is symmetric (retained edge t_i,x_i).
* If T has size g, then X,Y subset T, each missing one element of T.
  If these missing elements coincide, the partial slot retains its
  independent pair x_i,y_i, which together with all intact t vertices
  exceeds the cap.
* Otherwise let i be the element of T minus X, j the element of T
  minus Y, so i!=j. There are g-2 full deleted slots, partial slots
  retaining only x_i and y_j, and K consisting of the r-g intact
  slots. The cap holds iff i->j, i->k and k->j for every k in K.
  The first arc is necessary because otherwise x_i,y_j and all
  intact t vertices exceed the cap. For any k in K, if i->k is
  absent then x_i and the full pair x_k,y_k and all other intact t
  vertices exceed the cap; similarly if k->j is absent. Conversely
  these arcs force the two partial vertices to be adjacent, and
  each partial vertex blocks a full double pair in every intact slot.
  A selection omitting both partial vertices has size at most
  |K|+1 by semicompleteness; a selection containing one can use at
  most one vertex per intact slot, hence again has size <=|K|+1.

Together with the no-endpoint and one-endpoint cases this is an exact
classification of every minimum g-rank puncture of every semicomplete
fan, including arbitrary bidirectional arcs. For g=r+1 the unique
optimum is deleting every vertex; for g=0 the unique minimum is empty.

## Exact exterior gain formula and forced neighbor budget

In the ambient critical-edge witness setting from CriticalWitnessFans.md,
let S be the unused witness vertices, so G-N[S]=F, S independent and
anticomplete to F. Write W=V(G) minus (V(F) union S). For each independent
J subset W write B(J)=N(J) intersect S, U(J)=N(J) intersect V(F), and
g(J)=|J|-|B(J)| (an integer). For any edge e inside F, including the
case of no edge deletion, one has the exact formula
    alpha(G-e) = |S| + max_J [g(J)+alpha((F-e)-U(J))].
This is obtained by partitioning an independent set into W,F,S; for a
fixed J, all S minus B(J) can be inserted alongside an optimum set
of (F-e)-U(J), and conversely these choices exhaust the possibilities.
The formula holds for any core F anticomplete to an independent S.

Since alpha(G)=|S|+r+1, every J with g(J)>0 must satisfy
    |U(J)| >= 3g(J)              if 1<=g(J)<=r,
    |U(J)| = 3r+2               if g(J)=r+1,
and g(J)<=r+1. This is an exact deletion-profile obstruction stronger
than a mere count of gain blocks or a bound on their total rank:
any positive gain in the exterior has to remove three core vertices
per unit of rank (except when the entire fan disappears). When the
gain block has exactly 3g core neighbors and avoids both endpoints,
its core neighborhood must consist of whole slots. If it meets exactly
one endpoint, the oriented dominance condition above is necessary.

For an edge e inside F that is not rank-critical in F (in particular
a redundant directed cross arc with its reverse present), it can only
be rank-critical in G if some independent J in W has positive gain
g(J), leaves core rank exactly r+1-g(J), and e is critical in the
residual F-U(J). In fact this condition is sufficient as well:
deleting one edge increases rank by at most one (remove one of its
endpoints from a new independent set), and the formula attains the
new rank precisely at such a maximizing J. If g(J)<=0 the new rank
cannot reach r+2 in the bracket because alpha(F-e)=r+1. Thus redundant
fan arcs require genuine exterior gain, and every witness to such an
arc has the forced neighborhood budget above. In an ambient graph
where the exterior satisfies the independent Hall condition relative
to S, all redundant arcs can be deleted without changing rank
(even simultaneously, keeping the fan semicomplete).

This establishes a local exact rank obstruction, not an improved
asymptotic coefficient. No proof forces many double slots or proves
that exterior gains cannot pay for ambient critical arcs.
