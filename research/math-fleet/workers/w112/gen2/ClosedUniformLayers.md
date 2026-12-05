# A linear bound for closed binary-independent uniform families

Let \(F\) be a nonempty family of distinct \(k\)-element simplices, with \(k\ge3\). Call the family closed if every occupied \((k-1)\)-ridge occurs at least twice. If the signed top boundaries are independent over \(\mathbb F_2\), then
\[
                         |F|>4k-4 .
\]
Consequently on every registered input with \(k=m-n\ge3\), if \(\binom{m-1}{n}-f_n(X)\le 4k-4\), the complete same-vertex integral extension exists. This strengthens the elementary first estimate in [TopFacetDeficit.md](https://github.com/tharunekam/math-work/blob/9daa4124121123a36e104b47e88535c222bb1221/research/math-fleet/workers/w112/gen2/TopFacetDeficit.md). Its independent codimension-four threshold of 24 remains stronger at \(k=4\).

## Graphs around one odd ridge

The sum of the binary columns is nonzero. Choose a ridge \(R\) of odd valence \(q\ge3\) and mark its \(q\) outside coface labels \(P=\{v:R+v\in F\}\). Write \(s=|R|=k-1\). For each \(x\in R\), form a graph \(G_x\) whose edges are the outside pairs \(uv\) with \((R-x)+\{u,v\}\in F\). These layers contain disjoint groups of facets. The ridge \((R-x)+v\) of \(R+v\) forces every mark to have degree at least one in \(G_x\). Any occupied outside vertex not in \(P\) has degree at least two in \(G_x\), since there is no coface \(R+v\) to cover that ridge a second time. In particular \(|E(G_x)|\ge\lceil q/2\rceil\).

The common graph \(G_*=\bigcap_xG_x\) is a forest with at most one mark per component. A simple cycle \(C\) in it gives the nonzero binary top cycle \((\partial R)*C\) supported in \(F\). A simple path \(L\) in it between distinct marks gives \(\partial(R*L)=(\partial R)*L+R*(\partial L)\), again nonzero and supported in \(F\). Here these are joins of chains on disjoint vertex sets, with the augmented boundary; the displayed terms have distinct literal simplex supports. Therefore all \(G_x\) cannot coincide: a common nonempty tree component in an identical layer would have two leaves, both marked by the degree condition, and a cyclic component is already excluded.

For each unequal pair of layers \(x,y\), an edge \(uv\in E(G_x)\setminus E(G_y)\), or conversely, forces a further physical top face missing just \(x,y\) from \(R\). The ridge \((R-\{x,y\})+\{u,v\}\) has only the one known coface among the first two layers and those on \(R\). A second coface must add a third outside vertex. It can serve at most three edges in the symmetric difference for that fixed pair \(x,y\), and cannot serve an unequal pair with other base labels. If there are at least two different layer graphs, at least \(s-1\) unordered pairs of layers differ. For at least three distinct graphs this bound is \(2s-3\), since the largest possible number of equal pairs is \(\binom{s-2}{2}\), attained with multiplicities \(s-2,1,1\).

For \(q\ge5\), counting marked cofaces, edges in all layers and one further coface per unequal pair proves \(|F|\ge q+3s+(s-1)\ge4k\). For \(q=3\), a two-edge layer must be a path on the three marks. An unmarked endpoint would need both edges, which leaves room for at most two marks. If at least three different graphs occur, the three counts give \(|F|\ge3+2s+(2s-3)=4k-4\).

Suppose there are exactly two layer graphs and \(q=3\). If both have at least three edges then \(|F|\ge3+3s+(s-1)=4k-2\). Two different minimal paths on the three marks have a common marked-marked edge, which the common graph forbids. If just one graph is such a path, the other contains neither of its edges for the same reason, so every unequal layer pair has at least five different edges and requires at least two of the three-outside-vertex cofaces. This yields \(|F|\ge3+(2s+1)+2(s-1)=4k-2\).

## Equality also gives a free row

Equality at \(4k-4\) can occur only in the case of at least three layer graphs with \(q=3\). All layers then have two edges, hence they are paths on the three marks. Each unequal pair uses exactly one further coface. Its outside triple must contain the two differing edges of the paths, whose union is precisely the three marks. No facets remain available in the count. Thus *all* of \(F\) lies on \(R\cup P\), a set of \(k+2\) vertices.

On \(k+2\) vertices identify \(k\)-sets with complementary pairs, and view the unselected pairs as a graph. This graph must be connected. Otherwise all pairs in a nontrivial cut are selected, and the sum of their complementary columns is a nonzero binary dependence. Each ridge corresponds to a triple of vertices, and the number of its pairs crossing a cut is even. A connected graph missing a pair has a pair at distance exactly two. A corresponding two-edge path makes a triple with exactly one selected complementary pair. Its ridge is free in \(F\), contradicting closure. This finishes the strict inequality.

Every nonempty subfamily of a binary basis of at most \(4k-4\) columns therefore has a free ridge. Successive pivots of magnitude one give a signed triangular full-column minor. The Alexander-dual deficit reduction proves the same-vertex geometric conclusion. The proof applies to arbitrary old lower skeleta and every allowed positive dimension. It is a paper proof. The larger tetrahedral census and its signed checker provide the separate \(k=4\) improvement.
