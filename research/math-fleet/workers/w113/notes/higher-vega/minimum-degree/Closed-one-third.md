# Erdős sparse halves at minimum degree at least one third

**Theorem.** Every finite triangle-free graph \(G\) on \(n\ge1\) vertices of minimum degree at least \(n/3\) has a set of \(\lfloor n/2\rfloor\) vertices spanning at most \(n^2/50\) edges. Equality holds exactly for balanced complete blow-ups of the five-cycle whose five parts have even size.

There is a uniform inverse theorem at the same closed degree threshold. If every floor half contains at least \((1/50-\varepsilon)n^2\) edges for \(0\le\varepsilon\le1/50000000\), **every maximal triangle-free completion of \(G\) is a proper complete blow-up of the five-cycle**. In the five resulting classes, every weight lies between \(1/5-2\eta\) and \(1/5+3\eta\), and at most
\[
      5\varepsilon n^2\,\frac{1/5+3\eta}{1/10-6\eta},
       \qquad \eta=\sqrt{9/400+2\varepsilon}-3/20\le20\varepsilon/3 ,
\]
allowed cross-edges are absent from the original graph. The fractional physical-half version, including its inverse statement, holds for every positive real probability weighting of a finite triangle-free graph for which every vertex has neighbourhood mass at least \(1/3\).

The assertion concerns the closed minimum-degree range of the Erdős sparse-half problem. Bedenknecht, Mota, Reiher and Schacht proved the conjecture for every graph homomorphic to an Andrásfai graph, giving the condition \(\delta>10n/29\) and the three-colourable case with \(\delta>n/3\). The structural input here is the strong Brandt–Thomassé theorem of Łuczak, Polcyn and Reiher. [Andrásfai sparse halves](https://www.math.uni-hamburg.de/home/schacht/2019/Andrasfai.pdf) · [Strong Brandt–Thomassé theorem](https://doi.org/10.1002/jgt.70117).

## Reduction to an actual tight six-cycle

Fix any maximal triangle-free completion \(H\) on the same vertices. Its degrees can only increase; its minimum half cost dominates the original. Write \(\mathcal D_j\) for the assertion that, for every \(1\le m\le j\), every sequence of \(3m\) vertices has \(m+1\) positions with a common neighbour. Positions may repeat. If a sequence fails for some \(m\), count the incidences of its \(3m\) positions with all physical vertices of \(H\). The upper bound \(mn\) from failure equals the lower bound \(mn\) from minimum degree. Every physical vertex therefore sees exactly \(m\) positions, and each position has degree exactly \(n/3\). The graph on positions is a triangle-free \(m\)-regular graph on \(3m\) positions. Odd \(m\) is impossible by the parity of its degree sum.

If \(\mathcal D_4\) holds, the strong Brandt–Thomassé theorem makes \(H\) a proper Andrásfai or Vega blow-up. All four Vega variants have the [closed-degree upper bound](Above-one-third.md) \(359977/18000000\). For an Andrásfai index at least three the [common-seam bound](Five-cycle-stability.md) is \(120409/6223392\); index one is bipartite and index two is the five-cycle. Both numerical caps are strictly less than \(1/50-1/50000000\).

If \(\mathcal D_2\) holds but \(\mathcal D_4\) fails, \(\mathcal D_3\) holds by parity. The [closed-degree separator classification](endpoint/Extremal-D3-separators.md) gives one 16-type family with normalized half minimum at most \(1/64\). This uses the complete twelve-slot enumeration, including its separate fourth and fifth type reductions.

Otherwise \(m=2\) supplies six positions, and the only triangle-free two-regular graph on six positions is a six-cycle. Its six neighbourhoods on those positions are distinct, so they represent distinct physical vertices. Every vertex in \(H\) sees exactly two of the six. Since each landmark has degree exactly \(n/3\), every one of its incident edges was already in \(G\).

## The four possibilities for this six-cycle

The [landmark equations](C6-boundary-half.md) partition \(V(H)\) into nine independent classes. For the even landmarks \(E_i\) and their opposite odd partners \(O_i\), \(A_i\) sees the two even landmarks other than \(E_i\), \(B_i\) sees the two odd ones other than \(O_i\), and \(X_i\) sees \(E_i,O_i\). Put \(t_i=|A_i|/n=|B_i|/n\), \(s=\sum_i t_i\); then \(|X_i|/n=t_i+1/3-s\). Call a diagonal active if there is a physical edge from \(A_i\) to \(B_i\). This distinction depends on the chosen witness. It suffices to use any one witness.

| Active diagonals | Conclusion for the completed graph |
|---|---|
| None | The [threshold-order theorem](C6-threshold-order.md) maps the graph to a cyclic host. The [all-cyclic theorem](endpoint/All-cyclic-images-at-one-third.md) yields \(1/50\); [cyclic five-cycle recognition](endpoint/Cyclic-five-cycle-recognition.md) gives a five-cycle map whenever \(\beta\ge1/50-1/50000000\). |
| One | An empty opposite internal pair permits a new witness with no active diagonals. Otherwise the [one-active physical proof and 168-tetrahedron certificate](endpoint/one-active-certificate/One-active-middle-certificate.md) covers the whole middle interval \(1/4\le s\le2/5\) at \(153587178673/7680000000000\). The exterior ranges are strictly smaller, as detailed below. |
| Two | The [all-sign classification](endpoint/Two-active-complete-classification.md) gives a different regular 16-type family, whose half minimum is at most \(1/64\). Its six landmarks already violate \(\mathcal D_2\). |
| Three | The [three-active exclusion](endpoint/Three-active-exclusion-all-signs.md) rules out every sign of \(1/3-s\) using the actual endpoint degree bounds. |

For completeness, in the nonrecentered one-active case write \(T\) for the active outer mass, \(u\ge v\) for the other outer masses, \(J=u+v\), \(k=u-v\). All three masses are at most \(1/6\). On \(s\le1/4\) the active edge forces \(2T+J\ge1/3\), hence \(J\le1/6\). If \(J+6k^2\ge1/10\), the complementary selector costs at most \(1/36-(J+6k^2)/12\le7/360\). Otherwise \(J\le1/10\), \(T\ge(1/3-J)/2>J\), and \(3J+k\le3/10+k-18k^2\le3/10+1/72<1/3\). As \(T\le1/6\), this gives \(1/3-T+v>2J\), activating the [entire 16-site template](C6-entire-active-template.md) at \(17/900\). For \(s\ge2/5\), take all \(A\) classes and a mass \(r=1/2-s\) from the two passive \(X\) classes, which have combined capacity at least \(r\). Their edges to the chosen outer vertices cost at most \(r/6\) and their bipartite internal cost is at most \(r^2/4\), giving \(23/1200\). The largest intermediate bound, \(153587178673/7680000000000\), is strictly below \(1/50-1/50000000\).

Each argument gives a genuine subweight \(0\le x_v\le w_v\) with \(\sum x_v=1/2\). On an ordinary graph the energy \(\sum_{uv\in E}x_ux_v\) is concave along a transfer between two partly selected vertices. Moving to an endpoint without increasing cost leaves at most one partial vertex. Dropping it gives exactly \(\lfloor n/2\rfloor\) vertices. Conversely, a lower bound on every floor half bounds every fractional half from below.

## Stability and attainment

It follows from the preceding exhaustive cases that a completion with \(\beta\ge1/50-1/50000000\) has a five-cycle homomorphism. All five classes are occupied since a proper subgraph of the five-cycle is bipartite. Maximality fills every compatible cross pair. Apply the [five-class and ten-half inequalities](Five-cycle-stability.md) on the original graph inside these classes to obtain the stated size and missing-edge estimates. At equality all parts are equal and every allowed edge is present. For part size \(b\), two nonadjacent parts and \(\lfloor b/2\rfloor\) vertices in a third cost \(b\lfloor b/2\rfloor\), strictly below \(n^2/50\) for odd \(b\). For even \(b\) rounding a minimizer at the class level leaves two whole parts and half of a third. The minimum is \(b^2/2\), as claimed.

For a positive real weighting of a fixed finite support, the degree constraints and the probability simplex form a rational polytope. Approximate by rational points in the same face, retaining every positive coordinate, and blow up by common denominators. Fractional half cost is continuous in the capacities. For the inverse result, all non-cyclic obstructions have the displayed strict numerical margins. Alternatively, the [weighted cyclic recognition proof](endpoint/Cyclic-five-cycle-recognition.md) is direct at the endpoint constant, and the finite structural alternatives are properties of the fixed positive support. A zero coordinate is dealt with by first restricting to the actual positive support.

## Verification

The individual papers link their replay sources, input certificates and exact outputs. In the last non-cyclic numerical case the independent rational verifier reconstructs the physical selectors on the original nine classes, verifies the seven root tetrahedra have disjoint interiors and total sixfold volume \(2409/2000\), and checks 3,840 polarized inequalities covering all 168 terminal tetrahedra. Two-active exclusion replays 8,208 initial orders and 72,930 refinements with 341 integer nonnegative combinations. The all-cyclic proof instead uses a continuum interval construction and two explicit physical selectors. These are mathematical proofs and exact computational certificates. The combined graph theorem has no registered Lean kernel verification in this manuscript.
