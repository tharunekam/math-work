# A small balanced tree in every obstruction at degree three

For an arbitrary finite exact relative pair at degree three, a failed cut between the binary and ternary column matroids of ∂₃ would force the following condition, regardless of the number of vertices. Take any rational basis of columns of the cut interface C, consistently color all tetrahedra including discarded ones, and express each selected column by the smaller of the two color classes of tetrahedron facets in its 4-simplex. The signed incidence graph of these minority classes must contain an unanchored tree with at most **seven** edges. A numerical inequality below also bounds the number of such tree components from below. This is a necessary condition for failure. The arbitrary-size prescribed-apex theorem remains open.

## A field-rank sum for every actual tetrahedron boundary restriction

Let D be any row/column restriction of the genuine oriented tetrahedron-to-triangle boundary, and let a>0 be its rational rank. Then
\[
 \operatorname{rank}_2 D+\operatorname{rank}_3 D>5a/4.
\]
Select any rationally nonsingular a-square, use a perfect matching as its diagonal, and decompose into irreducible diagonal blocks by the strongly connected components of the directed support on the matched pairs. The matrix is block triangular. Over each field its rank is at least the sum of the ranks of its diagonal blocks, by combining their maximal nonzero minors. Every block is rationally nonsingular; a singleton is a signed unit. Each row and column of any other diagonal block has at least two nonzero entries inside that block, since its vertex has an incoming and an outgoing non-loop edge.

Take such a nontrivial block A of order b. Every pair of distinct tetrahedron columns has at most one common row, hence its inner product inside A has magnitude at most one. For each column z of degree four select four distinct neighboring columns, one across each triangle row (the other incident column exists by the row degree condition). Order all columns by a uniform random permutation. For z the number l of its four selected neighbors that occur earlier is uniform on 0,...,4. Sign these l neighbors individually so their inner products with z are +1. Their sum v has squared norm at most 4l+l(l−1), and its inner product with z is l. The squared distance of z to the earlier column span is therefore at most 4−l/(l+3), with the l=0 case given by the norm. A column with fewer than four entries has squared norm at most three in this block. The determinant squared is the product of the successive squared distances for every order. Average logarithms over permutations, using linearity of expectation without any independence between columns. Since
\[
 4\cdot(15/4)\cdot(18/5)\cdot(7/2)\cdot(24/7)=648,
\]
we obtain |det A|²≤648^(b/5). Here the bound 3≤648^(1/5) covers the lower-degree columns.

Set x=rank₂ A and y=rank₃ A. SHARP-SIMPLICIAL-RANK.md gives x≥4b/7, by the perfect matching on this tetrahedron restriction. Smith divisibility gives |det A|≥2^(b−x)3^(b−y). Were x+y≤5b/4, these bounds would give
\[
 |\det A|^{2/b}\ge 4(3/2)^{8/7}/\sqrt3>648^{1/5}.
\]
The strict comparison raised to power 70 reduces to 2^18>3^11. This proves the rank sum in each block and hence for D.

## Applying the rank sum to minority tetrahedra

Extend the red/blue coloring consistently to all tetrahedra on the vertices. For a retained triangle in a selected 4-simplex, both containing tetrahedron facets are retained. Thus the given entry of C is obtained by taking the boundary of the full red tetrahedron chain with the signs induced from the simplex, or equivalently the negative boundary of the full blue chain. Rows may then be restricted back to retained triangle coordinates. In each nonzero selected column use whichever color class among the five tetrahedra has size at most two. These minority supports are nonempty. A pair of tetrahedra in a support shares a triangle. Write C_F=DG on a rationally independent basis F of h columns. The nodes are all active minority tetrahedra, D is the tetrahedron boundary on these nodes restricted to the retained triangle rows, and each G-column has one or two signed unit entries with the coherent simplex signs, up to its individual overall sign. A pair is an edge and a singleton is an anchor. The rational rank a of D is at least h. The columns of G are rationally independent.

Ignore anchors when drawing edges between nodes and take connected components of this graph. A connected component is called balanced when its edges can be put, by row/column sign changes, into ordinary oriented incidence form (one + and one − per column). A signed spanning tree always permits such a normalization. With no anchor, its left nullspace is one-dimensional over characteristic zero or any odd characteristic if balanced, and is zero otherwise. Indeed the tree equations set all vertex variables equal and a remaining inconsistent edge imposes 2x=0. Over characteristic two the dimension is one in either case. An anchor forces the variable to vanish in all characteristics. Let f be the number of unanchored balanced components and u the number of unanchored unbalanced ones. Independence of the columns implies that the former components are trees, the latter each contain just one cycle, and any anchored component is a tree with just one anchor. This follows by counting independent columns against the respective rational ranks, starting with the spanning tree.

Each unanchored unbalanced component has at least five columns. Its unique cycle has an integer square incidence minor of absolute value two by the tree normalization. All its nodes have the same minority color because every edge connects two tetrahedra of the same color. More precisely the entire signed incidence minor is a row/column restriction of the actual ∂₄: in each selected edge's simplex exactly its two endpoint tetrahedra have this color, so no other selected node on the cycle can be an additional incident facet. Actual simplex boundary minors through size four have absolute value at most one, as recorded in theory/POSITIVE-CASES.md and checked in the prerequisite census of NINE-ELEMENT-UNIT-BASES.md. The cycle length must therefore be at least five.

The image of G in its node space has codimension u+f over F₂ and f over F₃ by the left-nullspace computation. Applying D can lose at most these respective numbers of ranks relative to the ranks of D. In any failed interface cut the two field ranks of C sum to less than h. Restriction to the selected columns only decreases the field ranks, so the tetrahedron rank-sum bound forces
\[
 u+2f>5a/4-h\ \ge h/4.
\]
If all f trees had at least eight edges, their total edge counts together with at least five per unbalanced component would imply u+2f≤h/4. This is impossible. More quantitatively, let f_k count the unanchored balanced tree components having exactly k edges. Charging at least four of the h available columns per unbalanced component, and eight per balanced component except for its shortfall on small trees, gives
\[
 \sum_{k=1}^{7}(8-k)f_k>5(a-h).
\]
One may add u to the right-hand side because each unbalanced component in fact uses at least five columns. This proof applies to every rationally independent interface column basis and every globally consistent extension of the coloring. For prescribed-apex applications at dimension four use the actual (deletion,link) relative pair as in ../PRESCRIBED-APEX-PRIME-PAIRS.md.
