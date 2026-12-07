# The sharp 432 bound for the abstract block packing

For any 109 four-subsets on 112 points with pairwise intersections of size at most one and degrees \(r_s=1+3w_s\), the moment \(Q=\sum w_s^2\) is at most 432. The only degree multiset attaining 432 has one \(w=12\), 32 points with \(w=3\), and 79 points with \(w=0\). An explicit block system attains it. The accompanying construction concerns the abstract four-subsets. Representing those blocks as projective quadrangles and extending them to a complete 2,187-point geometry require additional conditions.

## An independent packing-only upper bound

Double counting gives \(4\cdot109=112+3\sum w_s\), hence \(\sum w_s=108\). Each point has \(3r_s\le111\) distinct neighbors, giving \(w_s\le12\). The [pair-packing proof](BLOCK-PACKING.md) gives positive support size at least 30, its single-pivot test and both common-neighbor inequalities directly from these block hypotheses. An independent sorted-weight enumeration uses precisely these assumptions. It uses neither a finite-field representation nor any flat-weight or code bound.

For each support size \(30\le m\le108\), extend a descending sequence of \(m\) positive integers of total 108. If \(l\) slots remain under the current maximum \(v\), assign one to each slot and concentrate the remaining excess into as many slots of weight \(v\) as possible, then one partial slot. Convexity of the square gives the largest possible remaining square total. Branches below 432 can be discarded. All packing inequalities applied to a chosen prefix already hold independently of subsequent entries. The exact enumeration visits 22,869 partial states. Eighty-five completed sequences meet its first tests; the full star and neighbor inequalities leave the same nine profiles at or above 432 as in the [earlier receipt](block-packing-receipt.json). [Independent packing-only checker](verify-abstract-packing.mjs)

The [earlier geometric support theorem](../support31/SUPPORT-31.md) previously used class-composition integer separators for histograms at support 30. We apply that method to the eight global extremal moment profiles listed here. For each discarded profile choose integral coefficients \(c_i\) for the degree classes \(w=i\), and nonnegative integral penalties \(z_{ij}\) on unordered pairs of classes. The [frozen certificates](packing-class-duals.json) verify on **every possible four-member block** \(B\) that
\[
  \sum_{s\in B}c_{w_s}\le \sum_{\{s,t\}\subseteq B} z_{w_s,w_t}.
\]
Summing over the 109 blocks, the left side is exactly \(\sum_i N_i(1+3i)c_i\). Since each pair is used at most once, the right side is bounded above by the corresponding total on *all* pairs of distinct points. For the eight certified profiles the left side exceeds that upper bound by 28, 6, 60, 53, 2, 18, 28 and 2 respectively, using only integer addition, multiplication and comparison. This independently excludes the profile at 434 and seven of the eight profiles at 432. [Exact Python replay](verify-packing-extremal.py)

## Explicit equality construction

Start with four labelled groups of eight vertices. For \(a,b\in\mathbb F_8\) use the transversal block
\[
(0,a),(1,b),(2,a+b),(3,a+\alpha b)
\]
where \(\alpha^3=\alpha+1\). Each of the 64 blocks meets each group once, and each intergroup pair occurs exactly once because any two of the four displayed affine forms are linearly independent. Partition each eight-element group into two blocks of four. These eight internal blocks give 72 blocks in total, of degree nine at each of the 32 points.

Add a vertex \(p\). For each of the 32 old vertices \(q\), add a block containing \(p,q\) and two new private zero-weight vertices. Add five blocks containing \(p\) and three further private zero-weight vertices apiece. The resulting 109 blocks have 112 vertices and 654 distinct within-block pairs. The degrees are 37 for \(p\), 10 for the 32 old vertices and one for the other 79. The squared weights total \(12^2+32\cdot3^2=432\). Direct comparison gives 2,106 intersecting unordered block pairs and 3,780 disjoint ones. [All 109 blocks](packing-q432-witness.json)

## The displayed transversal symmetry cannot act projectively over the ternary field

This particular 64-block transversal design has the translation action of \(V=(\mathbb F_8^2,+)\cong(\mathbb F_2)^6\). Each of the four labelled groups is a transitive eight-element orbit with stabilizer \(K_j\), the kernel of its displayed linear form. Any two \(K_j,K_k\) are complementary three-dimensional binary subspaces.

Suppose the 32 vertices are distinct projective points in \(\operatorname{PG}(6,3)\), their transversal blocks are quadrangles, and this specified \(V\)-action is induced by projectivities. Since dimension seven is odd and \(\mathbb F_3^\times=\{\pm1\}\), every projectivity has a unique determinant-one lift. Thus the action lifts linearly, and the commuting involutions are simultaneously diagonalizable over \(\mathbb F_3\). Write the underlying vector space as a sum of character eigenspaces for the binary character group \(V^*\).

Take a nonzero vector \(u_j\) for the vertex labelled zero in group \(j\). Each character in its support has the same restriction to \(K_j\), since \(K_j\) preserves its projective point. Thus its support is in a coset of the three-space \(K_j^\perp\). The cosets for any two groups meet in one character, by complementarity of the stabilizers. The four zero-labelled points form a quadrangle, so their representatives have a dependence with all four coefficients nonzero. In each character eigenspace, every character appearing in \(u_j\) must therefore also appear in some other \(u_k\). Its support contains at most three characters, one for each other group. Under the diagonal involutions its projective orbit thus has size at most \(2^{3-1}=4\), contradicting the required orbit size eight.

This excludes projective realizations inducing this particular translation action. Existence of an asymmetric representation of this abstract extremizer, or of a different block system with the same degree multiset, remains open here.
