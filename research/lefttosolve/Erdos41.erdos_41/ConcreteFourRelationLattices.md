# Exact integral four-sum groups of three deadline witnesses

The unique global depth-16 minimizer, the depth-19 witness at 267/289, and the depth-20 witness at 1111/1125 all have universal physical four-sum group isomorphic to the free group of rank two in the category of abelian groups. Thus every marking of one of these rows into any abelian group that preserves physically equal quadruples has the form $f(a)=f(0)+av$. Each row contains 0 and has site gcd 1.

| Sites | Selected physical equalities | Total comparisons to one representative per physical four-sum | First order containing a full-diameter interval | Longest run at that order |
| --- | --- | --- | --- | --- |
| 16 | 14 | 527 | 6 | 278 through 7095 |
| 19 | 17 | 910 | 6 | 530 through 14738 |
| 20 | 18 | 1,132 | 6 | 2485 through 18292 |

The certificate gives actual unordered quadruple pairs, an integer vector $u$ of degree zero and physical sum one, and explicitly expresses every vector $e_i-e_0-a_i u$ as an integral combination of the selected physical relations. Any relation vector $c$ with $\sum_i c_i=0$ and $\sum_i c_i a_i=0$ is the sum of those targets with coefficients $c_i$. Thus all relations are generated integrally; passing to a rational span would not suffice for a torsion-valued marking. The selected submatrix after omitting columns 0 and 1 has determinant $-3$ for each row, consistent with the physical gap 3 between those two sites. The explicit combinations independently prove generation without needing a determinant-normalization convention.

Run `python check_physical_four_lattices.py` in this directory to verify the three objects in [the coefficient ledger](receipts/physical-four-relation-lattices.json). [The separate interval receipt](receipts/true-interval-buffers-three-rows.json) gives all sumset cardinalities and maximal run lengths at orders one through six. Those literal order-six intervals yield a common positive buffer for all relation moves of order seven by [the carry construction](TrueIntervalBasisAndFreimanRigidity.md). The order-four certificate concerns generation as an integer lattice; it does not assert buffer-free Markov connectivity at order four.
