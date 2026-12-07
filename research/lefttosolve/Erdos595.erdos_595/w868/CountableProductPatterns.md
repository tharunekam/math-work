# Countable products of ordered tuple spaces

Let each $X_n$ be a family of finite tuples from a linearly ordered set $L_n$, with a fixed tuple length at that coordinate. On the full product $X=\prod_{n<\omega}X_n$, suppose adjacency depends only on the sequence of all cross-comparison matrices of the two local tuples. An arbitrary subset of the space of complete sequences of matrices may specify the edges. Every $K_4$-free graph obtained this way has a countable triangle-free edge cover.

## A blocking coordinate

For an ordered pair of product vertices, let $p_n$ be its comparison pattern at coordinate $n$. Say that a local pattern repeats on four entries if there are $a,b,c,d\in X_n$ for which all six forward pairs in this list have that pattern. The entries may repeat. In particular a constant choice at a coordinate where the four vertices agree is allowed.

Every global edge has a coordinate where its local pattern fails to repeat on four entries. Otherwise choose a local four-tuple at each coordinate. Reading the four columns gives four product vertices, with the complete pattern of the original edge on all six forward pairs. All six are edges. Looplessness makes the four vertices distinct, giving a forbidden clique. This is the only step that needs the full product.

Choose the first blocking coordinate $n$. Fix an order of the global vertices and paint a forward edge $ab$ by $n$, its local pattern $p$, and one bit. The bit is one if a local tuple $d$ has pattern $p$ from $a_n$ to $d$ and from $d$ to $b_n$. These colours form a countable palette, since each local tuple has finite length.

Suppose $a<b<c$ formed a triangle of one colour. At the common coordinate the middle $b_n$ witnesses the bit on $ac$, so the same bit on $ab$ supplies a tuple $d$. For each entry position, the value in $d$ lies between the corresponding values in $a_n$ and $b_n$. Those two values have exactly the same comparison with every entry of $c_n$, giving the same comparison for $d$. Thus the six forward pairs of $a_n,d,b_n,c_n$ all have the pattern $p$, contrary to how $n$ was selected.

The argument applies to any countably coded local patterns satisfying this insertion property. With an arbitrary index set, the same conclusion holds when some fixed countable set of coordinates meets the blocking coordinates of every accepted edge pattern. For example, give the possible local patterns the discrete topology. The sets of patterns blocked at individual coordinates are open. If the set of realised edge patterns is Lindelöf in the product topology, their open cover has a countable subcover. A compact set of realised edge patterns needs only finitely many coordinates. With finite local palettes this last case gives a finite triangle-free cover.

## All increasing omega sequences in an arbitrary chain

Let $L$ be any linearly ordered set. Take as vertices **all** strictly increasing sequences $a:\omega\to L$. Suppose adjacency is invariant under equality of the entire matrix comparing $a_i$ with $b_j$, for all $i,j<\omega$. Every $K_4$-free graph on these vertices has a countable triangle-free edge cover. No definability or finite-prefix condition on the set of accepted matrices is required.

Two sequences are mutually cofinal if each term of either is bounded above by a term of the other. This is an equivalence relation. For sequences in distinct classes, some term of one lies strictly above every term of the other. Since the sequences are strictly increasing, one may replace a weak upper bound in the sequence by a strict one.

Only countably many matrices arise on edges between different classes. To see this, suppose $b_k$ lies strictly above every $a_i$. For $j\ge k$, the whole column records $a_i<b_j$. For $j<k$, record the first $i$ with $b_j\le a_i$ and an equality bit, or record that no such $i$ exists. This finite list determines every comparison. Swapping the two sequences yields another countable set of matrices.

Colour these cross-class edges by their oriented entire matrix and the middle bit used above, now with complete sequences as the local entries. The insertion calculation works at every pair of integer positions. A monochromatic triangle would therefore supply four sequences whose six forward comparison matrices equal the matrix of an actual edge. All six pairs would be edges of the original graph, contradicting its clique bound. This part also works on arbitrary subfamilies.

Inside one mutual-cofinality class, fix a sequence $r$ in the class. Split its range of possible entries into the initial interval below $r_0$ and the intervals $[r_j,r_{j+1})$. Every entry of every member lies in one such interval. Each member has only finitely many entries in any initial union of the intervals, because it eventually passes any given $r_j$. The list of block lengths is consequently an element of $\mathbb N^\mathbb N$.

Edges whose endpoints have different block-length lists admit a countable bipartite cover. Inject the lists into $2^\omega$, then colour an edge by the first differing bit position. The two values at that position give a bipartition of its colour class. The choice of injection can be made separately in each cofinality class.

Fix a realised length list. The vertices with that list form the full product of the sets of increasing local tuples of the prescribed lengths in their respective intervals. Indeed any sequence of such choices concatenates to a strictly increasing sequence mutually cofinal with $r$. Infinitely many blocks are occupied, since the original list was realised. Comparisons between distinct blocks are fixed, and comparisons within one block form its local tuple pattern. The product theorem now gives a countable triangle-free cover on this piece. Use the same palette on the disjoint pieces and distinguish the three kinds of edges in the colour. Each resulting layer is triangle-free.

Thus a counterexample based on an arbitrary rule on full order-comparison matrices of increasing omega sequences would need an additional restriction on its domain. The Erdős 595 question for general graphs remains open.

## Verification

The ordinary module `ProductPatterns.lean` proves the full-product graph assertion with the repository's `Erdos595.IsCountableUnionOfTriangleFree` conclusion. The five new declarations and their three tuple-pattern prerequisites passed strict supplemental Lean checking at commit `1c7837e8fd30e80efa5cf389d058d5fecd4ef7ce`. The independent module `SequenceCuts.lean` proves the cut-table encoding and the countability of separated comparison matrices. Its three declarations passed the same supplemental checker and its source is at `d2da82d92f2684aa45ced19d56a5d07407359570`. The cofinality-class and block-product assembly in the second section is a written proof. The supplemental checks used Lean 4.37.0-rc2. The canonical Lean 4.33.1 replay of these two modules is pending.
