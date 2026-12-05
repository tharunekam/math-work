# Zero-codegree cycles and an excluded order

**Proposition.** A finite simple undirected 8-regular graph on 59 vertices contains a four-cycle.

## The leave graph and its components

Suppose G is simple, k-regular, and has no four-cycle. Its vertices are numbered only to write matrices. Write A for its adjacency matrix. Join two distinct vertices in the leave when they have no common neighbor, and let P denote the adjacency matrix of this leave. Every pair of distinct vertices of G has at most one common neighbor. The diagonal entries of A² are k. Consequently

    A² + P = (k−1)I + J.

Every vertex has k(k−1) distinct other endpoints of nonreturning walks of length two. Hence the leave degree is n−1−k(k−1). The identity and the equal row and column sums of A give AP=PA. At k=8,n=59 the leave has degree two, so its connected components are ordinary cycles of lengths a_i≥3 adding to 59.

For a component C_j, the column vector v=A1_{C_j} records the numbers of G-neighbors in C_j. Since P1_{C_j}=2·1_{C_j}, commutation gives Pv=2v. At a maximum on any cycle both cycle neighbors must share the maximum. This propagates all the way around that cycle. Thus v is constant on each C_i. Write b_ij for this constant. Summing neighbors and counting incidences between two classes gives

    Σ_j b_ij = 8,             a_i b_ij = a_j b_ji.

Also 0≤b_ij≤a_j, and b_ii≤a_i−1 because G is loopless. Applying A² to the indicator of C_i and evaluating on C_i gives the diagonal moment

    Σ_j b_ij b_ji = 5+a_i.

## Constraints within and between cycles

For two leave cycles of lengths a,b, write B for the corresponding block of A, extended periodically to integer coordinates, including when the two cycles coincide. Let S shift its row index and T its column index by one. Since AP=PA, the operators U=S+S⁻¹ and V=T+T⁻¹ satisfy UB=VB. The operators commute, so f(U)B=f(V)B for every integer polynomial f. Take f_0=2, f_1=X, and f_{m+1}=X f_m−f_{m−1}. Induction gives f_m(U)=S^m+S^(−m), with the same formula for T.

For m=a the row shift is the identity, hence B(i,j+a)+B(i,j−a)=2B(i,j). A zero or one is the mean of two zero-one entries only when they both agree with it. Thus every row is periodic in the column index with period a. Interchanging roles shows that B(i+b,j)=B(i,j). If a does not divide b, two distinct rows of this block are identical. Such rows can have at most one 1, because two shared 1s give a four-cycle. Therefore

    a does not divide b   implies   b_ij ≤ 1,
    b does not divide a   implies   b_ji ≤ 1.

For a diagonal block of odd length a, put h_d(i)=B(i,i+d). The wave equation gives

    h_{d+1}(i−1)+h_{d−1}(i+1) = h_{d−1}(i)+h_{d+1}(i).

The diagonal h_0 is identically zero. A constant h_{d−1} therefore implies a constant h_{d+1}. All even-indexed diagonals are constant, and on an odd cycle those indices exhaust all residues. Its G-subgraph is a circulant. A simple undirected circulant with three or more steps contains a four-cycle: choose distinct nonzero steps x,y with x+y nonzero, giving 0,x,x+y,y. Such a pair exists among three steps because for fixed x only one step equals −x. Finally an odd-order regular graph has even degree by the handshake identity. Together these facts give b_ii in {0,2} for an odd a_i.

## Two leave cycles at any degree

Suppose the zero-codegree leave at order n=k²−k+3 consists of two cycles. The order is odd. Label the shorter length a and the longer b; equality would give an even order. Write the quotient rows as (u,x) and (y,v). The nondivisor restriction gives y≤1. If y=0, the large diagonal moment v²=b+k−3 with v=k forces b=n, contrary to a>0. Thus y=1, v=k−1 and ax=b. The large diagonal moment x+(k−1)²=b+k−3 and the order give a=2k−x−1. Since n=a(1+x) is odd, a is odd, and the small odd cycle gives k−x=u in {0,2}. Therefore k²−n=(k−x−1)²=1. Comparing with k²−n=k−3 yields k=4. The two candidate length pairs are (3,12) and (5,10).

CycleCharts.lean reindexes a weighted class sum in a genuine cyclic chart and derives equitability. ChartBounds.lean converts the block constraints to integer row bounds. GraphTwoCycles.degree_four uses QuotientMoments.lean and proves k=4 for a graph whose actual leave has two supplied cyclic charts, in either labeling and length order. The definition of a chart asks for the vertices, cyclic period, actual leave neighbors, and coverage of the labeled class. No quotient-equation premise occurs in this theorem.

The remaining k=4 alternative is also impossible. There is exactly one even cycle. The vector w alternating +1,−1 on that cycle and zero elsewhere spans the leave matrix's −2 eigenspace. Indeed a cyclic −2 eigenfunction becomes harmonic after changing alternating signs; on an odd cycle the sign reversal after one turn forces it to vanish. The adjacency matrix A commutes with the leave, so Aw=λw. Evaluating at a +1 coordinate shows λ is an integer. Applying the matrix identity to w gives A²w=(k+1)w, since the sum of w is zero. Hence λ²=5, impossible for an integer. LeaveAction.lean and Antiharmonic.lean establish the matrix action and the periodic alternating lemma. UniqueEven.square proves the integer-square condition for any charted leave with one even cycle. NoTwoCycles.impossible then proves that the whole actual zero-codegree leave never consists of two supplied disjoint cyclic charts. Its only hypotheses are the graph, regularity, its vertex labels and the two charts. The code derives the order n=k²−k+3 from the actual leave degree. Turning a separate connected-component-count representation into charts is an additional representation theorem.

The separate finite checker check_two_cycles.py reconstructs every possible cubic larger diagonal block from its first two rows using the cycle wave recurrence, checking looplessness, symmetry, binary entries and cyclic closure. In the small-to-large block every row repeats after a columns. Each of the b=ra large vertices has a single small neighbor, and each small vertex has r large neighbors, so the assignment on the a residues is a permutation. The small odd diagonal is empty for a=3 or uses one of the two reflected step pairs for a=5. The checker considers 312 candidates at lengths (3,12) and 5,760 at lengths (5,10). None has the required codegree matrix.

## Exhaustion of the integer constraints

For each partition of 59 into parts of size at least 3, test one row for each distinct part a. For column part b and proposed x=b_ij, the balance equation determines y=b_ji=ax/b and requires it to be integral. Retain only the allowed bounds, divisibility implications and the odd diagonal condition above. A row is possible only if its choices have Σx=8 and Σxy=a+5. Row-by-row testing is a relaxation: any genuine graph satisfies each of these tests even though the checker does not impose consistency between rows. A rejected individual row excludes that partition.

The bitset recurrence starts with dp[0]=1 and zero elsewhere. Bit m at dp[d] signifies that degree d and moment m can be attained on the processed columns. Each option (x,y) moves this bit to (d+x,m+xy); nonnegative entries allow all degrees above 8 and moments above a+5 to be discarded. The final check inspects bit a+5 at dp[8]. The independent depth-first implementation instead subtracts x and xy from two residual targets.

Both JavaScript programs were run separately using exact integer operations. Both enumerate all 29,269 partitions and leave zero survivors. The bitset version considers the distinct lengths largest first, rejecting 29,044 partitions at the first length, 182 at the second, 41 at the third, and 2 at the fourth. The Python checker separately reproduced the same partition count, the four rejection counts, and zero survivors after the workspace reconnected. No classification of configurations, spectral multiplicity restriction or off-diagonal quotient moment is required.

### Kernel-verified finite exclusion

Active59.lean extracts the positive entries in the largest quotient row. Each consumes at least one of its eight degree units. The generator enforces the residual degree, moment, length bound and total available order, giving 101 distinct possible positive supports over all maximum part sizes. Fill59.lean fills the unused zero-contribution columns in descending order. There are 225 distinct full partitions compatible with a largest-row support. For each one a finite witness names a failing row. Packed59.lean verifies that every legal row choice sets the corresponding bit in the packed degree/moment sum. All cover and rejection checks use ordinary Lean kernel reduction. Partition59.all_slices proves the original testLargest predicate for all 57 maxima, and Partition59.no_partition derives the exclusion of all valid partitions.

## Effect in the registered square bands

The unrestricted excluded order 59 is below the first band at degree 8, which begins at 81. It does not establish any of the missing orders required by the registered Erdős 552(ii) statement.

There is a separate restriction on possible leaves within the actual bands. At odd prime order p, suppose the leave is a circulant with step set S=−S contained in the nonzero residues, and Σ_{s∈S}s² is nonzero modulo p. Its nontrivial Fourier eigenvalues are λ_u=Σ_{s∈S}ζ^(us). If λ_u=λ_v for nonzero u,v, the difference of the two indicator polynomials has degree at most p−1 and constant term zero. It is divisible over the rationals by 1+X+⋯+X^(p−1), so it is zero. Thus uS=vS; the second moment gives u²=v². The constant eigenvalue is simple because S is nonempty and the order is prime. The ordinary cycle adjacency acts by a scalar on each remaining Fourier eigenspace {u,−u}. As A commutes with the leave it preserves these eigenspaces, hence commutes with the ordinary cycle. The odd diagonal argument above now forces G to be a circulant and its degree at most two.

In particular, no proper nonempty power of the cycle can be the leave at prime order p>3 when the degree is at least three. For S={±1,…,±r}, 2r≤p−3, its second moment equals r(r+1)(2r+1)/3 modulo p, which is nonzero. For example n=101,k=8 lies in the c=0 band [81,121), and the leave degree is 44. The cycle power C_101^22 is excluded, although the previously verified prime-shell graph at p=11 proves the order 101 itself is supported.

The Fourier argument also excludes every circulant leave at certain orders. Take any nonzero symmetric mask S of even size e in the multiplicative group of the prime field. Its image in the quotient by the pair {1,−1} has e/2 elements. The stabilizer of that image acts freely by multiplication. Its order therefore divides both e/2 and (p−1)/2. If those two integers are coprime, equality of nonconstant Fourier eigenvalues implies the frequencies coincide up to sign. The preceding commutation and diagonal argument then gives k≤2. This criterion uses the stabilizer directly and requires no second-moment calculation.

At n=103 and k=8 the leave degree is 46, and gcd(23,51)=1. No circulant of this degree can be the leave, in any numbering. The registered c=0 band includes 103, and the prime-11 construction supplies an 8-regular graph at that order. At n=101 the quotient group has order 50 and the mask has size 22. Any nontrivial stabilizer has order two, and the cyclic quotient has just one subgroup of that size. Its action partitions the 50 directions into 25 pairs. Consequently at most binomial(25,11)=4,457,400 of the binomial(50,22)=88,749,815,264,600 labeled masks escape the stabilizer test. Stabilizer103.lean additionally proves that every integer weight of total 23 on a 51-cycle has trivial translation stabilizer. The Fourier bridge in both conclusions remains a paper argument. Neither conclusion rules out an order in a target square band.

A separate finite argument at order 101 works modulo three. In the group algebra of shifts of the cyclic group, cubing a sum of shifts modulo three triples all its displacements. The fifty dilations of the radius-22 mask by powers of three give fifty symmetric masks. The solver in spectrum_101.py finds a linear combination equal to the mask of the two displacements ±1. Mask101.lean checks its value at every residue, and TernaryShifts.lean checks the cubing and commutation transfer. If A commutes with the radius-22 cycle power then it commutes with the one-step cycle modulo three. Every entry of this integer commutator lies between −2 and 2, hence the commutator vanishes over the integers. MaskCertificate.lean checks the full sum and cancellation in 50 stages. Recover101.lean transfers the resulting mask identity to binary periodic tables. Power101.lean obtains the input commutation from the actual graph leave, and Graph101.degree_eight kernel-checks the resulting exclusion for the 8-regular case. The closed mask equality itself uses no axioms. The final graph theorem uses propext, Classical.choice and Quot.sound.


## Prior public results on the fixed Ramsey value

For n=59, minimum degree at least eight would imply exact regularity: a vertex with nine neighbors would have at least 9·7 distinct nonreturning two-step endpoints, more than the 58 other vertices. The order-59 exclusion therefore yields R(C₄,K₁,₅₁)≤59. Prior public work by the author of zach7036/c4-star-ramsey had already claimed that same upper bound and the matching lower bound. Its upper proof uses the leave matrix, cyclotomic eigenvalues and norm-square tests. Quantavane reports another independent solver-based upper verification and a Lean-checked lower witness. John Tripodo's November 2026 preprint proves a stronger statement for a square incidence matrix that need not be symmetric. Its public 100-module Lean project states `Symconf59.no_unrestricted_incidence59` and permits only the standard axioms in its audit. The paper uses the same Gram identity, the same 29,269 cycle partitions, and moment and period restrictions. Three cycle profiles survive that weaker matrix hypothesis, and the proof handles them by cross moments and an arithmetic obstruction modulo 353. The graph-specific specialization here uses the zero diagonal and the symmetry of the graph adjacency matrix to reject every profile at the row stage. The proofs concern a fixed parameter in the registered asymptotic problem.

[Tripodo, There is no symmetric configuration 59₈](https://hexagonmath.org/2611.00901v1)  
[Pinned prior formal proof](https://github.com/jjtripodo-lgtm/symconf59-checker/blob/71db581317719397e01fa182cdce91358a444b0b/lean/Symconf59/Unrestricted59.lean)  
[R_C4_K1_51.md](https://github.com/zach7036/c4-star-ramsey/blob/main/R_C4_K1_51.md)  
[Quantavane's independent verification](https://quantavane.com/achievements/theorems/erdos-problem-552-r-c4-k1-39-46-and-r-c4-k1-51-59-proved-independently/)  
[Boza, Exact Values and Bounds for Ramsey Numbers of C₄ Versus a Star Graph](https://arxiv.org/abs/2409.12770)

## Verification scope

The order-59 obstruction has a paper proof and three independently executed exhaustive programs. Lean 4.33.1 verified the Chebyshev wave recurrence, row and column period transfer, odd diagonal translation, and degree at most two for a loopless quadrilateral-free graph of odd order satisfying the wave equation. LeaveMatrix.lean derives the matrix identity and commutation directly from the graph. OneCycle.lean then shows that if its actual zero-codegree leave is an ordinary cycle in the supplied labeling, the regular degree is at most two. CycleBlocks.lean proves the wave equation for any pair of actual leave cycles, equitable cyclic row sums, and the non-divisor block restriction. OddBlock.lean proves that any internal neighbor on an odd leave cycle has precisely one distinct reflected partner and determines both internal neighbors. Rows59.lean verifies that the row-search predicate accepts exactly its mathematical row choices, covers every sorted partition, and reduces their universal exclusion to its finite split certificate. The complete numerical enumeration was checked in Python and two independent JavaScript programs. The pinned Lean interpreter also evaluated every one of the 57 largest-part tests to true. The kernel checks ChartQuotient59, ListQuotient59 and Charted59.all_rows, which take faithful cyclic charts of the actual leave and construct exactly the row choices used by the search. The complete finite partition exclusion is kernel-checked by pruned support and row-witness reflection. Charted59.impossible combines both implications; a fresh import and ten-declaration audit passed with the standard axioms. The separate Mathlib bridge constructing the charts remains outside this theorem. MomentModel59.lean gives an explicit quotient satisfying the full matrix moments that fails the inter-cycle period test. No priority, official acceptance or solution of Erdős 552(ii) is asserted.

