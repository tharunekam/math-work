# Old avoiding cores and the trace of a new critical graph

Write R(k,l) for the canonical two-color Ramsey number. In any finite coloring G avoiding red K_(k+1) and blue K_(l+1), choose an inclusion-maximal vertex subset M on which G avoids red K_k and blue K_l. The empty set is available for k,l positive. Maximum cardinality among the finitely many candidates gives inclusion maximality.

For every outsider v, adding v to M creates a red K_k or a blue K_l. Delete v to obtain a witness P inside M. All outsiders with the same red adjacency to M as v have the same color of adjacency into P. In the red case, two of these outsiders cannot have a red edge: adjoining them to P would make a red K_(k+1). Hence their whole trace class is a blue clique and has at most l vertices. In the blue case their class is a red clique and has at most k vertices. Empty and singleton classes satisfy the same conclusion.

Consequently the number of occupied outside traces is at least ceil((|V(G)|−|M|)/max(k,l)). For a genuine diagonal critical graph of order R(k+1,k+1)−1, |M|≤R(k,k)−1, so
$$
 R(k+1,k+1)-R(k,k)\le k\,\#\{N_R(v)\cap M:v\notin M\}.
$$
This unconditional statement uses an arbitrary inclusion-maximal old avoider. Such an M need not attain the old critical order. The separately recorded published-increment argument concerns actual embedded old critical copies.

There is a second constraint on every fiber of an arbitrary old avoiding set, even before assuming maximality. Write S for a subset giving the red trace, a for the maximum red clique order inside S, and b for the maximum blue clique order inside M minus S. Then
$$
 |M|+2\le R(a+1,l)+R(k,b+1),\qquad
 |\mathrm{cell}(S)| < R(k+1-a,l+1-b).
$$
The first inequality follows by applying the Ramsey thresholds to the two sides of the cut. The second follows by adjoining their respective maximum cliques to every same-color clique in the fiber. These inequalities explain which residue classes can be large when M is known to be large.

In the 17-vertex quadratic-residue graph, direct exhaustive counting determines 272 induced old critical C5s, all with 12 singleton outside trace classes. The independent finite certificate also gives the layer counts ordered by minimum vertex: 80, 60, 40, 32, 20, 14, 12, 10, 4, then eight zeros. The general conclusions do not assert that all trace classes have size one. They restrict the number and sizes of genuine row profiles and leave the canonical Erdős 77 limit open.
