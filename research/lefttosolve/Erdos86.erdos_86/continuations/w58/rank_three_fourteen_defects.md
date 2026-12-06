# Parallel-edge defects in the remaining rank-three endpoint

In a square-free \(Q_s\) with every direction of density \(5/8\) and
private parity rank at most three, let \(\pi_{ij}\) be the fraction
of \(ij\)-squares retaining exactly two parallel edges. Then
\[
 \sum_{i<j}\pi_{ij}>0\quad(s=13,14).
\]
In the fourteen-dimensional case the pairs with \(\pi_{ij}>0\) have
vertex-cover number at least two and there are at most four of them.
Their total defect obeys
\[
   1/4\le \sum_{i<j}\pi_{ij}\le 1/2 .
\]
These are necessary conditions for a private-rank-three graph to
attain total surplus \(7/4\). The existence of that endpoint is open.

Use the actual full-cube character spaces and exceptional cosets of
[the component theorem](rank_three_components.md). We first work
under the hypothesis \(\sum\pi_{ij}=0\). The main-character cuts
\(S_i\) orient a simple graph with outdegrees \(d_i=|S_i|-1\).
Its connected components with edges have four-dimensional spans
\(H_C\), and every proper component has at most eight vertices.
These properties were proved using only \(5/8\) density, the rank
bound and the exclusion of full and parallel-two squares. The
signed sum \(T=\sum X_i\) has \(\mathbb E T=s/4\) and
\(\mathbb E T^2=s\). The signed coefficient computation for
\(\deg=(s+T)/2\) therefore gives
\[
          \sum_i(3-d_i)^2\le64\,\operatorname{Var}(\deg)
                       =s(16-s).
\]

If the graph of directions is connected, the \(s\) ambient
coordinates give distinct nonzero labels in the component four-space
dual. For \(s=14\) every nonzero character vanishes on at least six
used labels, giving \(d_i\ge5\) throughout. The cost exceeds 28.
For \(s=13\), write \(b,c\) for the two missing nonzero labels.
For a main character \(u\) we have \(d_i-3=3-\#\{a\in\{b,c\}:u(a)=0\}\).
Across all fifteen nonzero characters the squared values are three
ones, eight fours and four nines. Distinctness of the thirteen main
characters gives total cost at least \(71-18=53>39\).

Here is a stronger use of a component whose main characters span
its four-space. For every exterior \(j\) its marked-pair flag versus
\(i\in C\) is an affine codimension-two flat disjoint from the
positive flag on \(i\). The latter is supported on the coordinates
in \(C\), because all external coordinates give the same evaluation
on \(H_C\). Two disjoint nonempty affine flats must share a nonzero
annihilator character. Thus, for every \(i\in C\), the subspace of
\(V_j\) supported on \(C\) contains a nonzero character vanishing
at \(e_i\). This subspace has dimension at least two: in dimension
one its unique such character would vanish on every coordinate
of \(C\), contradicting its support. It has dimension exactly two
when there is another exterior direction, since \(V_j\) detects
every other coordinate. All exterior \(e_k,\ k\ne j\), therefore
give the same nonzero evaluation on \(V_j\). Vertex \(j\) points
to every other exterior direction or to none.

Suppose a proper component has size at least five. Its main
characters span the four-space, as they are distinct and all
evaluate to one outside \(C\). At least \(s-8\ge5\) directions
are exterior. If any is an exterior source, they form a second
component of size at least five, contrary to the disjoint-coordinate
pair argument of the component theorem. Otherwise each exterior
vertex has outdegree zero, requiring cost at least \(5\cdot9>39\).

It remains to consider components of size at most four. For \(s=14\)
the mean outdegree in each is at most \(3/2\), giving cost at least
\(14(3/2)^2>28\). For \(s=13\), every size-four component costs at
least 12. Indeed, if its four main characters span the four-space,
the exterior-source argument just given either produces an exterior
component with at least nine vertices or gives cost at least 81.
Otherwise these four distinct characters, all evaluating to one
outside, are a full affine plane in a space of dimension at most
three. Their sum over \(\mathbb F_2\) is zero. The four supports
\([13]\setminus S_i\) therefore have empty symmetric difference,
and the same holds for the four \(S_i\). Each label in the component
appears in its own block and in those for its incoming arcs. Its
indegree is consequently odd. With at most six arcs, either all
four indegrees are one, giving cost at least \(4(3-1)^2=16\) by
Jensen, or the indegrees are \(3,1,1,1\). In the second case the
orientation is a tournament and the outdegrees \(0,2,2,2\) cost
12. Components of size at most three cost at least four per vertex
by Jensen. Since 13 is not divisible by four, the total exceeds
39. This proves that zero defect is impossible in both dimensions.

For \(s=14\), the degree-square calculation also gives
\(\mathbb E(T-2)(T-4)=1-2\sum\pi_{ij}\). The even integer \(T\)
makes this nonnegative. Every positive \(\pi_{ij}\) is a multiple
of \(1/8\). For a trivial shift of the \(i\)-row, the entire positive
\(j\)-pair flag lies in the double absence of \(i\); its mass
is \(1/4\) or \(1/2\). The reverse double-absence contribution
is either zero or a multiple of \(1/8\): when the \(j\)-row shift
exchanges its halves it has no double absence, and when it preserves
them its occupied flag has mass \(1/2\), too large to lie in
the \(3/8\) missing \(i\)-row. Thus only the exchange case is
possible. For two nontrivial exchanges neither row has a double
absence. For two plane-preserving shifts their occupied halves are
complementary and \(\pi_{ij}=1/2\). When only the \(i\)-shift
preserves its half, the occupied \(j\)-flat and the double absence
of \(i\) are affine halves inside the same affine hyperplane.
Their intersection has mass \(0,1/8\) or \(1/4\), and the reverse
contribution vanishes. This proves the quantization. There are at
most four defective pairs.

Finally fix one coordinate. On its two thirteen-facets the sum of
signed surpluses over the thirteen surviving directions averages
to \(13/8\). The [mixed-row bounds](rank_three_components.md)
and the integer-square budget show that in dimension thirteen the
only profile reaching \(13/8\) is thirteen \(5/8\) rows: a quarter
row gives at most \(3/2\), a larger row at most \(5/4\), and
otherwise at most thirteen positive units are possible. Thus both
facets have exactly this profile. Each must contain a defective
pair by the thirteen-dimensional result. No single removed direction
can cover all defective pairs of the full graph. At least two defective
pairs occur, giving the claimed lower bound and also excluding two
reciprocal plane-preserving shifts, which would use all \(1/2\)
of the available defect in a single pair.
