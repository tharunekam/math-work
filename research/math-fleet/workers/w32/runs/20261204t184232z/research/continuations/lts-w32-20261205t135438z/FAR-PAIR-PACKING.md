# Growing majority alphabets: far-pair packing without macroscopic blocks

Generation 13; research-only. Balanced root remains open.

## Actual far-pair obstruction

Partition each balanced Gaussian mask into assigned ideal tags, each point assigned exactly once. Assume all ideals are products of the same oriented, distinct Gaussian split primes. Let A_s and B_t be origin-centered clusters with |A_s|,|B_t| <= m and radii at most C sqrt(m N(I_s)), C sqrt(m N(J_t)), respectively. For a selected set E of ordered occupied tag pairs let P_st=max(N(I_s)/N(G_st),N(J_t)/N(G_st)), where G_st=I_s+J_t. Assume P_st >= P0 >= 1 on E, and let H=|E|. Assume at least eta n^2 actual ordered cross pairs lie in these blocks. This permits every block to have o(n) points.

For any vector v in a block, solutions a-b=v differ by a vector in I_s intersect J_t. In the smaller-diameter cluster they form a translate of that ideal. Since the ideal is a rotated square lattice of spacing sqrt(N(I_s intersect J_t)), the number of solutions is bounded by (1+4C sqrt(m/P_st))^2 <= 2+32 C^2 m/P0. Indeed N(I_s intersect J_t)=N(G_st) times the two residual norms, while the smaller cluster radius squared is at most C^2 m N(G_st) times the smaller residual norm. Counting separated points by disjoint open disks of half the spacing proves the packing bound. The origin condition is not required for this representation cap if radii are measured about individual centers.

Sum this cap over the H selected blocks. Every nonzero vector is realized by at most H(2+32 C^2 m/P0) selected ordered pairs. If X bounds squared cross norms and R_X=max_{1<=u<=X} r_2(u), each actual squared norm is realized by at most H(2+32 C^2 m/P0) R_X selected ordered pairs. Therefore the **actual complete cross palette** satisfies
    |D(A,B)| >= eta n^2 / [H(2+32 C^2 m/P0) R_X].
No count of a scalar divisor envelope is substituted for the actual palette. One can replace H by the maximum over nonzero actual vectors of the number of selected tag pairs with v in G_st, since only those contribute.

In particular if X<=n^C1 with fixed C1, H=n^{o(1)}, eta bounded below, m<=n, and P0>=n^delta for fixed delta>0, the standard divisor bound r_2(u)<=4 tau(u)=n^{o(1)} uniformly gives |D|>=n^{1+min(delta,1)-o(1)}. This excludes that far-pair regime even when no individual block is macroscopic. The uniform bound on tau follows by separating primes <= 2^{2/epsilon} from larger primes; on large primes (a+1)<=2^a<=p^{epsilon a/2}, and the finite small-prime factors are absorbed into O_epsilon(u^{epsilon/2}).

For equal quotas on *all* h=(k+1)/2 tags from k odd, any fixed S has a random uniform T with E|S\\T|=h(k-h)/k=(k^2-1)/(4k), and Var<=h/4: the indicators of i not in T have negative pairwise covariance (sampling without replacement). Chebyshev gives Pr(|S\\T|<k/8)=O(1/k), uniformly in S. Thus for k tending to infinity, a 1-O(1/k) fraction of actual cross pairs belongs to E defined by |S\\T|>=k/8, with P0>=p_min^{k/8}. If k=o(log n), H<=4^k=n^{o(1)}. Combined with polynomial X and p_min^{k/8}>=n^delta this gives the preceding superlinear lower bound. It does NOT cover arbitrary uneven tag distributions, small residual products, superpolynomial coordinate height, or masks without controlled local radii. These are necessary conditions for this construction only.

## Exact finite test

The attached script uses all strict-majority tags (10,35,126,462 tags), each with q=1 or 2 points, on two explicit prime sequences. Each tag's left coefficient is 1+i or its negative; its right coefficient is 1 or its negative. Gaussian unique factorization and the fact that all selected primes are odd show distinct tags cannot share a point within a color; the opposite parity of the coefficient norms separates the colors. The script also explicitly checks uniqueness. This is a sparse physical mask, not a full CRT period. Every mixed pair is counted. Actual complete norm histograms are compared against a separately expressed expanded-dot-product calculation, with exact BigInt arithmetic; every tag intersection divisor is checked. This tests an explicit growing-tag family, not all possible coefficients or translations. It is an arithmetic reproduction by this worker, not independent human review.

## Review

The inequality is valid for an arbitrary selection of tag blocks and uses the full palette only as a superset of the selected actual palette. The same vector may occur in many blocks; the factor H must not be omitted. The divisor-bound corollary requires polynomial norm height, which the finite tests need not satisfy in a growing limit. The Chebyshev argument uses equal tag quotas on both sides; it cannot be asserted merely from absence of a macroscopic block. This is a self-review, not a new kernel verification or root solution.
