# Propagating a defect along a strip of ten-cycles

Session sess-20261210-0059-a615, mask 4680 under global maximality.
This is a structural argument to reduce the perfect-root search. It
does not claim nonexistence of the perfect case.

Use the original cubic bipartite girth-ten graph on 70 vertices. For
a vertex x let D(x) be the four vertices of the same color at distance
at least six. Assume each edge has a perfect matching between the D-sets
at its ends, equivalently DB is binary on both colors.

For every x the four vertices D(x) are pairwise nonadjacent in the
same-color collinearity graph. Indeed two on one line would contribute
two to one entry of DB. For z in D(x), exactly one of the three neighbors
of z belongs to D(l) for each of the three neighbors l of x. These three
chosen neighbors of z are all different. A repeated neighbor would be
distant from two collinear vertices through x, contrary to the dual
binary condition. The same principle applies with colors reversed.

If there is no five-clique in either distance graph, choose any x and
two distinct z,z' in D(x) not mutually distant. By independence their
distance is exactly four. Write their unique shortest path as

    z — a — y — b — z'.

The vertex y is not distant from x by independence and cannot be within
two of x by the distance to z. Thus x and y have a unique length-four
path. Its end at y avoids a and b because otherwise one of z,z' would
be within four of x. Let l and r be the neighbors of x with a in D(l)
and b in D(r). They are distinct since otherwise D(l) would contain
two vertices collinear via y. The x-to-y path must start at the third
neighbor of x, since starting at l or r would put a or b within four
of its respective distant partner.

Let c be the neighbor of z' chosen by the perfect matching for x-l.
It differs from b. The shifted length-four path a — y — b — z' — c
has both ends in D(l). The girth guarantees that it is a shortest
path. The same argument with l as center gives the next rung from l
to b, and the matching in the reverse direction across l-x restores
the previous state. Continuing in both directions gives nonbacktracking
walks x_i and y_i, and simple four-edge rungs between x_i and y_i,
one for every integer i. In the indexing at the first step put x_0=x,
y_0=y, x_1=l, y_1=b, y_(-1)=a, y_(-2)=z, y_2=z'. Then

    dist(x_i,y_(i±2)) ≥ 6,  dist(x_i,y_i) = 4.

Every rung uses the third edge at each endpoint. Each pair of consecutive
rungs therefore forms a ten-cycle. The ordered state (x_i and the
five-vertex segment centered at y_i) advances reversibly on a finite
set, hence is periodic. No period bound is assumed.

Six consecutive rungs contain exactly thirty distinct vertices. For two
vertices of heights p,q between 0 and 4 on rungs i≠j, the shorter walk
through a rail has length |i-j|+min(p+q,8-p-q) ≤ 9 when |i-j| ≤ 5.
It is nonbacktracking since both rails avoid the rung edges. Equality
of the endpoints would exhibit a cycle of length below ten. For more
widely separated rungs identifications need explicit checking. The
cross distances also imply dist(x_i,y_j) ≥ 8-|i-j| when |i-j| ≥ 2.
This is a useful lower bound even though it need not be attained.

This yields a canonical partial graph for a bounded search, including
the distant pairs on the two rails. If every neighborhood D(x) already
forms a clique then x together with D(x) supplies the desired five
centers immediately. The remaining search must treat all allowed
identifications, and no certificate is claimed by this note.
