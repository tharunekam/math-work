# Monochromatic configurations under arbitrary colorings of the remaining gaps

Keep A,L,α,β,γ,q,t and the time interval from SCHUR-TRIPLE-PACKING.md. Fix p ≥ 1 colors and r ≥ 3 marks, and let R be the multicolor Ramsey number for a monochromatic complete graph on r vertices in a p-coloring of pairs. Color the available multiples of q below t in an arbitrary way. Even if the coloring depends on t,q and the earlier prefix, there exist disjoint monochromatic bundles in the fresh differences. Each bundle consists of *all* r(r−1)/2 positive differences of one r-mark set of later points in a common bin and residue. A bundle may use a different color from another. If M is the maximum number of disjoint bundles for the indicated coloring, then

$$
 \liminf_{t\to\infty}\ \min_{q\le t^\alpha}\ \min_{\text{colorings}}
        \frac{qM}{t}
 \ \ge\ \frac{L^2}{4r(r-1)(R-1)}
           \log\frac{\beta}{\max(1,\gamma)} .
$$

To prove this, work in a cell with k points and color each edge of its complete graph by its positive difference. Greedily remove the edges of monochromatic copies of the r-vertex complete graph until none remain. Let H be the graph consisting of the removed edges and let m be the number of cliques selected. Then H has r(r−1)m/2 edges. Its independence number is at most R−1, since any independent R-set would have all its original edges still present, and hence a monochromatic r-clique by finite Ramsey.

For k>0, pick a random ordering of the vertices of H. The vertices that precede all their neighbors form an independent set, with expected size sum_v 1/(deg(v)+1). Cauchy–Schwarz bounds this expectation below by k²/(2|E(H)|+k). It follows that

$$
 r(r-1)m \ge k^2/(R-1)-k.
$$

The inequality also holds at k=0. Sidon uniqueness makes all labels of different removed edges distinct across every disjoint cell. Summing this inequality and applying Cauchy–Schwarz over residues gives r(r−1)M ≥ sum_j b_j²/(q(R−1))−S. The localized prefix estimate and endpoint error from the companion proof now give the claim.

For r=3, every fixed p-coloring of the fresh multiples contains disjoint monochromatic triples {u,v,u+v} at a positive proportion, measured against t/q. In particular, after deleting o(t/q) labels, the remaining fresh labels cannot be partitioned into p sum-free sets, for any fixed p. For r>3, order the r marks. The bundle consists of all nonempty contiguous sums of their r−1 consecutive positive gaps. This conclusion concerns gap labels represented inside the prescribed later interval. The argument does not give incompatibility across different t.

[Finite Ramsey theorem](https://mathworld.wolfram.com/RamseysTheorem.html) · [The uncolored packing and prefix estimate](SCHUR-TRIPLE-PACKING.md)
