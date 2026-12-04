# Independent audit of the nine-element criterion for an integral basis

**Verdict.** The ordinary theorem in NINE-ELEMENT-UNIT-BASES.md holds under its stated integral exactness hypothesis. It applies component by component in arbitrary simplicial degree. An original or prescribed-apex completion follows in the respective charts of the author's statement. The argument does not settle a component with both rank and corank above nine and a basis of index exceeding four. The original unrestricted catalog problem remains open.

An independent C++ census reconstructed all connected seed families through seven rows, all required eight-row squares and every nonsparse nine-row border of a three-minor. It uses neither the author's pattern generator nor the author's fraction-free determinant routine. verify.py checks the counts and an explicit simultaneous relabeling of the two determinant-three witnesses. The numerical result at order nine is an upper bound of four on absolute determinants of order-nine square submatrices. Attainment of four was not tested. Throughout, an order-k minor means the determinant of a k-by-k *square* submatrix.

## Lattices and the matroid cut

Let I be one rational column-matroid component of E. Put L=E(Z^I), retaining L's own integral coordinates. The rational spans of distinct components form a direct sum. In particular every integer relation of E restricts to an integer relation in each component, and every component relation extends by zero. Restricting the coordinate rows of Q to I therefore produces integer generators of K=ker(E_I). No primitive embedding of L in the original chain group is needed here.

For a partition I=R⊔B let A=L_R, D=L_B, H=A∩D and r=rank L. If a=rank A and b=rank D, then h=rank H=a+b−r. Rational intersections of rational spans are obtained by tensoring H, since denominators can be cleared on both sides. Over a prime field use E_I expressed in a lattice basis of L. Its total field rank is r because its columns generate L. For either side of rank a, a rational basis of that side can be extended by r−a columns to a rational basis of I. A side rank loss d modulo p bounds this full basis rank by r−d. Smith form forces its index to be divisible by p^d. If every rational basis index is at most four, red loss at 2 is at most two and blue loss at 3 is at most one. A failed matroid-intersection cut would give d₂+d₃>h, hence h≤2.

The columns of C=Eπ_R Q generate H integrally. Each represents the red part of a projected kernel column and is the negative of its blue part. Conversely, subtract a blue expression from a red one for any element of H, express the resulting component relation via the projected Q, and retain the red part. In computing C in the original rows, one simply colors every column outside R blue. Those columns need not be physically removed. Distinct matroid components contribute no hidden red expression.

For a retained ridge of one upper simplex, the two intermediate facets both survive in the relative pair, since the subcomplex contains neither that ridge nor any simplex containing it. The two induced coefficients are opposite. Thus a nonzero interface entry is a signed unit. If two distinct upper simplices share two nonzero ridge rows, their intersection is one common intermediate facet, by cardinality of the union of the two distinct ridges. This facet is present. At the common rows one may use its contribution if red and its negative if blue. The two interface columns thus agree up to sign on all shared nonzero rows. Their fully supported two-square has zero determinant, and a square with at most three nonzero entries has absolute determinant at most one.

There is a direct argument for the nonprimitive ambient case. When h is one or two, a rationally nonsingular ambient h-square of C has determinant ±1. Its h columns therefore generate the entire integral lattice in their rational span inside the ambient chain group: the selected rows recover rational coefficients integrally. Consequently H is saturated there, in L, and in each of A,D. For h=0 the same assertion holds since L is torsion-free. Now L/A≅D/H and L/D≅A/H are both torsion-free. Each side consequently has its full rational rank after reduction in L at every prime. The proposed failed cut is impossible. This also verifies the author's weaker field-rank comparison under an arbitrary ambient inclusion. Matroid intersection gives a common r-element basis at 2 and 3. Its index is coprime to 6, and the bound of four leaves only index one.

## Why rank and corank bound actual basis indices

Choose r original rows injective on span_Q(L) when r≤9. For any column basis indexed by B the determinant on those rows is the fixed index of the projected L in Z^r multiplied by [L:E(Z^B)]. This determinant is an actual boundary minor. The factor from the ambient embedding is a positive integer, so the minor bound also bounds the basis index.

Write s=|I|−r. Choose s independent actual columns of the restriction of Q to I and let K₀ be their integer span. This is finite index in K. For a rational E-basis B, coordinate projection K→Z^(I\B) is injective, because no nonzero relation is supported on B. Its cokernel is Z^I/(K+Z^B)≅L/E(Z^B). Hence the determinant formed by the chosen Q columns and the complementary s original rows has magnitude [K:K₀]·[L:E(Z^B)]. It is a submatrix of the unaltered next simplicial boundary. The order-nine bound applies whenever s≤9. Rank zero and corank zero use the empty determinant. Choosing a basis in each component combines integrally, since their lattices sum with trivial pairwise aggregate intersections.

## The degree-three obstruction at order nine

Suppose every row and column has at least three incidences. Fix a chosen column F with degree d and name the d selected facets F−x. For each, take two other incident columns F−x+u, with u outside F. These 2d columns are distinct. Each requires at least two chosen rows other than F−x, and each such row lies outside F. An outside row shared among the neighbors can only have the form F−{x,y}+u and can be present in at most the two neighbors indexed by (x,u) and (y,u). This gives at least 2d outside rows, in addition to the d inside F. For order at most eight this is impossible.

At order nine the inequality applies to every F and forces every column to have degree three. Counting total incidences then forces every row to have degree three. For fixed F, write its omitted vertices a,b,c. Every one of the six outside rows now realizes the upper bound of two neighbor incidences. Each neighbor requires two distinct shared rows; for fixed u there is just one common row with each of the other omitted-vertex choices. Thus every represented u occurs with all three choices a,b,c. The six neighbors form two triples, with new vertices u,v. On deleting the common F−{a,b,c}, the rows are exactly the nine edges of a complete graph on a,b,c,u,v with uv omitted. Each selected column is the union of two of its rows, is a triangle after common-vertex deletion, and has all three edges selected. There are only seven such triangles. Hence nine distinct columns cannot occur. Deleting common vertices preserves absolute determinants: first permute the global vertex order to put the common vertices last; this only reorients simplices. Deleting those last vertices now preserves all selected incidence signs.

## Independent finite enumeration

For a connected nonsparse square, two selected rows in a common selected column differ by one vertex exchange. Its rows therefore have an ordering in which each new row neighbors some earlier row in the Johnson graph. Choosing a leaf of a spanning tree of the row adjacency graph gives a last row with connected predecessors. The row sets were encoded by the multiset of incidence masks of the ground vertices, dropping always-present and always-absent vertices. For each new row the independent program reinstates one common and one absent vertex, then tries **every one-vertex exchange** with any earlier row. One representative of each constant type suffices, since at most one vertex leaves and at most one enters in an exchange. The canonicalization refines row colors by pairwise intersection sizes and incidence weights. It then tries all remaining row permutations and compares the sorted multiset of vertex masks. Thus it neither merges nonisomorphic set systems nor depends on a probabilistic hash.

At eight rows the new row must lie in at least two distinct candidate columns, since every selected column is nonsparse and only one row is new. Its two predecessor rows R,S lie in distinct unions with the new row T. If R,S differ by two exchanges, T consists of their intersection plus one element of each difference. If they differ by one exchange, the only qualifying common neighbors are their intersection plus an element outside their union: common neighbors dropping an intersection element give the same union with R and S. Larger distance precludes a common neighbor. This verifies the author's tighter generator. The independent exchange generator imposed neither of those explicit descriptions.

| Count | Independent value |
|---|---:|
| Connected row isotypes at orders 2–7 | 1, 3, 10, 52, 496, 7,881 |
| All distinct labeled trial rows over seven-row representatives | 847,929 |
| Trial rows belonging to two different unions with predecessors | 238,387 |
| Such trial rows dropping the padded common vertex | 0 |
| Viable labeled incidence-pattern multisets | 13,696 |
| Viable eight-row isotypes | 2,024 |
| Nonsparse eight-row squares | 7,460 |
| Absolute determinant 0, 1, 2, 3 | 6,560 / 681 / 218 / 1 |

The determinants were computed by summing signed permutation products by subsets of occupied columns, independently of fraction-free elimination. The same program reproduces the lower-order histograms through seven. Disconnected nonsingular squares have square nonsingular components, because each component must have equal numbers of selected rows and columns. Two nonunit blocks would require total order at least ten. Any degree-zero or degree-one row or column either kills the determinant or reduces to a smaller minor. Thus the unique enumerated eight-square of magnitude three represents all possible such minors up to relabeling, reorientation, and common/unused ground labels.

An order-nine determinant of magnitude at least five must have every degree at least two. The degree-three obstruction supplies a degree-two expansion. At least one of its two eight-cofactors has magnitude three, by the triangle inequality. So it suffices to border the unique eight-square. Both new objects are genuine rows/columns even when the cofactor was found by expanding a column. The new row is contained in some old column, as it needs a second incidence. It cannot involve an unused old ground vertex and can omit at most one formerly common vertex. Restore one such representative by padding every old row and column; all additional common vertices may be placed last and deleted. The new column, containing two distinct selected rows, is exactly their union and introduces no further ground vertex.

The independent border program enumerates every top-size subset of the entire padded ground instead of constructing columns by pairwise unions, then checks both row and column degrees. There are 23 possible new rows and 23 qualifying borders, with magnitude one in four cases and two in nineteen. In particular no nine-square has absolute determinant at least five.

## Verification

Run in this directory:

```sh
g++ -std=c++17 -O3 -Wall -Wextra -pedantic recount.cpp -o recount.tmp
./recount.tmp > recount.json 2> recount.log
python verify.py > receipt.json
sha256sum -c SHA256SUMS
```

The census itself uses only the C++ standard library. The Python comparison reads the frozen author and prerequisite packets through the paths recorded in receipt.json. This audit concerns ordinary mathematics and finite integer computations; no official catalog check or Lean certification was performed here.
