# The four-dimensional normalized torsion obstruction needs nonbalanced facets

Suppose the vertices of a finite family of 5-subsets admit a coloring with five colors such that every facet is rainbow (each contains every color). Then its full signed simplicial boundary has rank over every field at least half its rational rank. There is no vertex-count, facet-count, or degree bound. The conclusion holds for every subfamily with the same coloring.

Pick a rationally independent set of columns. Whenever some nonzero ridge row has degree one or two, reserve that row and remove all incident remaining facets, at most two. The reserved row vanishes outside the removed facets; hence its independent pivot can be added to the rank bound for the remainder. Work now on the nonempty core with all nonzero ridge degrees at least three.

Choose independent uniform orderings of the vertices in the separate color classes, and order the rainbow facets lexicographically by their five colored vertices. For a given facet F and one of its ridges R, the event that F precedes all other cofacets of R is exactly that its omitted vertex is earliest among the possible extensions, since only this one colored coordinate varies. The probability is $1/t_R$, with $t_R$ the number of these cofacets. For different ridges of the same F these events depend on different color-class orderings and hence are independent. A facet winning at least one ridge can reserve one such row. These rows are distinct, and the chosen-row and winning-column square submatrix ordered by the winning columns is triangular with unit diagonal: all other incident columns occur later.

Write $u_F=\sum_{R\subset F}1/t_R$. Then $0<u_F\le5/3$. By AM–GM,
$$
1-\prod_{R\subset F}(1-1/t_R)\ \ge\ 1-(1-u_F/5)^5 .
$$
The function on the right is concave and vanishes at zero. On this interval it lies above the chord of slope $(3/5)(1-(2/3)^5)=211/405>1/2$. Summing probabilities establishes field rank at least $(211/405)\sum_F u_F=(211/405)h$ on the core, h being its nonzero ridge count. Since $h$ is at least the rational rank, reinstating peeled pivots proves the claim.

Thus a genuine four-dimensional factor with normalized modular top Betti number exceeding one half must have a family of facets with no such coloring. In particular every four-dimensional order complex and every five-way array of facets indexed by tuples, irrespective of which tuples survive, is excluded as a super-half factor.

More generally, for a k-partite rainbow family in any dimension with constant $u_F=u$ (in particular, any facet-transitive balanced family), the same pivot argument directly gives
$$
\operatorname{rank}_{\mathbb F}(\partial)\ \ge\ f(1-e^{-u})
\ \ge\ (1-e^{-1})\min(f,h)
\ \ge\ (1-e^{-1})\operatorname{rank}_{\mathbb Q}(\partial).
$$
Here $h=uf$ and f is its cardinality. For $0<u\le1$ use concavity to bound $1-e^{-u}\ge u(1-e^{-1})$, and for u at least one use monotonicity. This statement compares ranks of the indicated family. A nontransitive subfamily in higher dimension need not have constant u. The proof in dimension four already covers all balanced subfamilies, including highly nonuniform ones.
