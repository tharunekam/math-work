# Three matching colors of size three

Let A,B,C be three matchings of three edges each in an arbitrary bipartite graph; different colors may use the same edge. A choice of one edge of each color with six distinct row and column endpoints exists unless two colors are identical and the third is one of the two three-cycle permutations of their common rows and columns. The two endpoint sets of the bipartite graph may be infinite.

The complete finite check in PR #485 proves this by enumerating 30,669,444 pairs. Here is a structural proof.

## An obstruction cannot use an outside endpoint

Put C on the three diagonal edges 0→0,1→1,2→2. Each A edge has a disjoint B edge since it can meet at most two edges in that matching. In an obstruction every such pair must meet all three C diagonals. Thus each arrow of A or B has at least one old endpoint.

Suppose an A arrow has an outside endpoint. By interchanging the two sides and naming the old indices it has the form e=0→N, where column N is new. Every B arrow disjoint from e must meet both remaining C diagonals and therefore is 1→2 or 2→1. At least one occurs.

* If both occur, the third B arrow meets e and uses only old index 0 or new endpoints; both rows and columns 1 and 2 are occupied in B. An A arrow disjoint from one of the swapped arrows must meet the old diagonal 0. Except for e, it cannot start in row 0 and hence must end in column 0. An A arrow meeting both swapped arrows is 1→1 or 2→2. Of the two A arrows other than e at most one can end in 0, so at least one is such a loop. This loop and the third B arrow are disjoint and together meet at most two C diagonals.
* If just one occurs, relabel 1 and 2 so it is 1→2. The two remaining B arrows meet e in different ways: they are 0→b and c→N, with b≠N, c≠0. Each has an old endpoint, so c is old. Row 1 is already occupied in B, giving c=2. Every A arrow avoiding 2→N must meet both diagonals 0 and 1 and so is 0→1 or 1→0. Row 0 is already occupied by e, and at most one remaining A arrow can start in row 2. Therefore the two others are 1→0 and 2→b′, where b′≠0,N. If b≠0, the disjoint pair 1→0 in A and 0→b in B forces b=2, which repeats B's column 2. Hence b=0. The disjoint pair 2→b′ in A and 0→0 in B forces b′=1. But then 2→1 in A and 1→2 in B are disjoint and both miss the diagonal 0.

Both cases contradict the supposed obstruction. All three colors thus act as permutations of the same three indices.

## The three permutations

If two permutations agree, use their common matching as the diagonal. An agreement of the third permutation with that diagonal extends to a rainbow triple by using the two other diagonal entries. Conversely if the third permutation is a derangement, any two chosen diagonal entries force its remaining selected entry to be the third diagonal, which is unavailable.

Assume then that all three are distinct. If a pair shares an edge, use that common entry as 3→3. Permute the other two row and column labels so the pair is identity and the transposition (12). The third permutation cannot fix 3 or it would be one of those two. It sends one of rows 1,2 to a column 1 or 2. Choose that internal entry. On the other internal row one of identity and (12) supplies the other internal column. Use the remaining color at 3→3. These three arrows give the required selection.

If no two share an entry, normalize one permutation to the identity. The other two are the two possible derangements, the shifts i↦i+1 and i↦i+2 on the residues modulo 3. At row i use the color with shift i. The columns 2i are distinct.

For three distinct donor sites in an interval of H integers, two common edges would give two reserve primes larger than √H dividing the same nonzero difference of absolute value <H. Thus even two common edges are impossible, and three cannot occur. This gives the (3,3,3) reassignment criterion from the matching theorem using the hypotheses of PR #485. No probabilistic model or global optimality assumption is used in the matching classification.
