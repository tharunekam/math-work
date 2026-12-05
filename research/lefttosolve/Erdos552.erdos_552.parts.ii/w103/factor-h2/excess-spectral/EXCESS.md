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

## Exhaustion of the integer constraints

For each partition of 59 into parts of size at least 3, test one row for each distinct part a. For column part b and proposed x=b_ij, the balance equation determines y=b_ji=ax/b and requires it to be integral. Retain only the allowed bounds, divisibility implications and the odd diagonal condition above. A row is possible only if its choices have Σx=8 and Σxy=a+5. Row-by-row testing is a relaxation: any genuine graph satisfies each of these tests even though the checker does not impose consistency between rows. A rejected individual row excludes that partition.

The bitset recurrence starts with dp[0]=1 and zero elsewhere. Bit m at dp[d] signifies that degree d and moment m can be attained on the processed columns. Each option (x,y) moves this bit to (d+x,m+xy); nonnegative entries allow all degrees above 8 and moments above a+5 to be discarded. The final check inspects bit a+5 at dp[8]. The independent depth-first implementation instead subtracts x and xy from two residual targets.

Both JavaScript programs were run separately using exact integer operations. Both enumerate all 29,269 partitions and leave zero survivors. The bitset version considers the distinct lengths largest first, rejecting 29,044 partitions at the first length, 182 at the second, 41 at the third, and 2 at the fourth. The Python checker separately reproduced the same partition count, the four rejection counts, and zero survivors after the workspace reconnected. No classification of configurations, spectral multiplicity restriction or off-diagonal quotient moment is required.

## Effect in the registered square bands

The unrestricted excluded order 59 is below the first band at degree 8, which begins at 81. It does not establish any of the missing orders required by the registered Erdős 552(ii) statement.

There is a separate restriction on possible leaves within the actual bands. At odd prime order p, suppose the leave is a circulant with step set S=−S contained in the nonzero residues, and Σ_{s∈S}s² is nonzero modulo p. Its nontrivial Fourier eigenvalues are λ_u=Σ_{s∈S}ζ^(us). If λ_u=λ_v for nonzero u,v, the difference of the two indicator polynomials has degree at most p−1 and constant term zero. It is divisible over the rationals by 1+X+⋯+X^(p−1), so it is zero. Thus uS=vS; the second moment gives u²=v². The constant eigenvalue is simple because S is nonempty and the order is prime. The ordinary cycle adjacency acts by a scalar on each remaining Fourier eigenspace {u,−u}. As A commutes with the leave it preserves these eigenspaces, hence commutes with the ordinary cycle. The odd diagonal argument above now forces G to be a circulant and its degree at most two.

In particular, no proper nonempty power of the cycle can be the leave at prime order p>3 when the degree is at least three. For S={±1,…,±r}, 2r≤p−3, its second moment equals r(r+1)(2r+1)/3 modulo p, which is nonzero. For example n=101,k=8 lies in the c=0 band [81,121), and the leave degree is 44. The cycle power C_101^22 is excluded, although the previously verified prime-shell graph at p=11 proves the order 101 itself is supported.

## Verification scope

This is a paper derivation with two independently executed exhaustive programs. Lean 4.33.1 verified the Chebyshev wave recurrence, row and column period transfer, odd diagonal translation, and degree at most two for a loopless quadrilateral-free graph of odd order satisfying the wave equation. Rows59.lean verifies that the row-search predicate accepts exactly its mathematical row choices, covers every sorted partition, and reduces their universal exclusion to its finite split certificate. The complete numerical enumeration was checked in Python and two independent JavaScript programs. The graph-to-quotient bridge and the end-to-end graph nonexistence statement have paper proofs. The complete finite split computation has not yet been reduced by the Lean kernel. No priority, official acceptance or solution of Erdős 552(ii) is asserted.

