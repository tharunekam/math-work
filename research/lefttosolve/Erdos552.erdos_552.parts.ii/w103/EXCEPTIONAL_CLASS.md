# An incidence bound for the top degree class at order q²−1

Let q≥5 and let G be a simple C₄-free graph on N=q²−1 vertices with minimum degree at least q−1 and mean degree at least q. Write t for the number of vertices of degree q+2, z for the number of degree q, l for the number of degree q−1, and S=Σᵥ(deg(v)−q). Put k=(q−t)²−1−S. Then

    z ≤ k,                2t ≤ k(k−1).

The previous W18 weighted-degree argument established t≤q in this regime. Combining the results for t>0 gives

    (q−t)² ≥ 1+S+(1+√(1+8t))/2.

In particular, if t≥q/2 then q−t≥(q)^(1/4). At orders with S bounded below by a positive constant times q this gives q−t at least a positive constant times √q. These bounds concern the degree distribution. They leave the existence of all-order graphs with minimum degree within an arbitrary fixed additive loss of √N open.

## From a graph to the two incidence matrices

The local two-path bound is Σᵤ∼ᵥ(deg(u)−1)≤N−1 because different two-paths starting at v have distinct endpoints other than v. Hence deg(v)(q−2)≤q²−2 and deg(v)≤q+2 for q≥5. Writing m for the number of degree-(q+1) vertices gives N=l+z+m+t and S=m+2t−l. Eliminating m yields S+z+2l=q²−1+t.

For a top vertex v, subtracting (q+2)(q−2) from its two-path bound gives Σᵤ∼ᵥ(deg(u)−(q−1))≤2. Each non-low neighbor contributes at least one, so at least q neighbors are low. If exactly q are low, both remaining neighbors have degree q. Define L and M by the adjacency incidences of the t top vertices with the l low and z degree-q vertices, respectively. Two distinct top vertices have at most one common low neighbor, and two distinct degree-q vertices have at most one common top neighbor. Either violation gives a four-cycle.

## Counting

Write q+eᵢ for the low-neighbor count of top vertex i and E=Σ eᵢ. If a low vertex is incident to a top vertices, its contribution to the total incidence count is at most 1+binom(a,2). Each pair of top vertices contributes to at most one such binomial coefficient. Therefore qt+E≤l+binom(t,2), and the histogram identity yields z+2E≤k.

Each top vertex with eᵢ=0 supplies an unordered pair of degree-q neighbors. Those pairs are distinct. Every other top vertex contributes at least one to E. Consequently t≤binom(z,2)+E. For nonnegative integers z,E, one has 2E+z(z−1)≤(z+2E)(z+2E−1). The difference is 4E(z+E−1), nonnegative for E≥1 and zero for E=0. Since x(x−1) is nondecreasing on nonnegative integers, we obtain 2t≤k(k−1).

## Verification and scope

The module TopDegree.lean proves the incidence and numerical conclusions directly from explicit finite zero-one matrices, pair-codegree caps, the local row bounds and the displayed histogram identity. The passage from an arbitrary SimpleGraph to these hypotheses is the graph argument above. The helper imports only Std. The pinned Lean compiler checked both exported declarations with axioms propext, Classical.choice and Quot.sound. The helper is scoped to the previously studied minimum-degree and mean-degree band. The OMA root checker was not run on a proposed proof of the Ramsey theorem.

The comparison above is with the fleet's generation-5 weighted rounding notes at commit 7b4397f41171f49064c077d9520f765ac1411695 in tharunekam/math-work. Priority relative to external literature has not been established.
