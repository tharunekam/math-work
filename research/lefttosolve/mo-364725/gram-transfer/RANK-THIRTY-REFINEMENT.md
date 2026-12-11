# Rank-30 cut refinement: top clique total unimodularity and sparse star blocks

Independent support extending RANK-TWENTY-NINE.md at 5dfec140f4fe34ac915eff9bcc5620923a1e5afd. Retain integral im D = ker A, N=A_U D_U, all cut identities and small-minor/Gram bounds there. Three of the six surviving rank-30 arithmetic configurations are excluded; the rank-30 theorem itself is not established. No principal lease, stock Lean acceptance, or integral unit-basis claim.

## 1. Top clique is an incidence matrix, not just a degree-three bound

Let B be a nonsingular n-square restriction of N, with lower face size q and upper face size q+2. Suppose k>=3 chosen upper labels form a top clique within a fixed (q+3)-set T. Extend the definition of the transfer on these columns to all virtual upper faces T-i, using the same actual middle rows U and ordinary oriented boundary signs (no assertion that the virtual faces belong to the complex). For any selected lower row r not contained in T the entries are zero. For r contained in T, exactly three virtual upper faces can contain r. Their entries are in {0,+1,-1}: two intermediate terms, if both present in U, cancel by the ambient boundary-square identity. Multiply each virtual upper column by its boundary sign in the formal boundary of T. The sum of the three entries in each row is zero, because D_U applied to the full virtual boundary of T is zero, coordinatewise by the same boundary-square identity. Thus each row has at most two nonzero entries, and when two occur they are opposite. The selected top clique submatrix inherits this property after the column sign change. Every square subminor is 0 or +/-1: induct by expanding a row of weight at most one, or, if all rows have two opposite entries, the all-ones vector is a nonzero kernel vector. This works at every order and with missing physical faces.

Hence the k-column Laplace expansion bounds det(B)^2 by binom(n,k)^2 g(n-k), where g(t)=(t+1)^(t+1)/4^t. Also each full B row has support at most n-k+2, improving the rank-29 top cap by one. Use the smaller of the Laplace and corresponding capped Gram bounds for this case.

## 2. Star clique has two sparse off-diagonal blocks

In a maximum star clique, all k upper faces have form F+x with |F|=q+1. Let s be the number of selected lower rows contained in F with at least one nonzero in the clique. The earlier opposite-part unit projection gives s<=m=max(b,c). Place these rows first and the clique columns first. Every remaining row has at most one entry in the k clique columns (an inactive row in F has zero; any other row is contained in at most one F+x). Every outside upper label fails to contain F by maximality of the clique. Its intersection with F has size <=q, so it contains at most one of the s selected lower rows. Thus in the s-by-(n-k) upper-right block each column has at most one nonzero, and in the (n-s)-by-k lower-left block each row has at most one nonzero.

Let j=n-k, and write Q(t,h) for the balanced sum of squares of h nonnegative integers with sum t as in the preceding proof. If B has T0 total nonzeros, the first s row degrees sum to x between max(0,T0-(n-s)(j+1)) and min(T0,sk+j), with j replaced by zero when s=0. Minimize Q(x,s)+Q(T0-x,n-s) on this integer interval. Its unconstrained minimum contains floor(T0*s/n) or the next integer by balancing all n degrees; clamp these choices to the interval. For s=0 or n just use Q(T0,n). The resulting squared row-degree sum is a valid lower bound. The preceding nonedge-count and Gram moment calculation now applies verbatim. Call the squared determinant bound M(n,k,s).

There is a sharper complementary bound directly by determinant permutations. Classify a permutation term by the outside columns assigned to first-group rows, and by last-group rows assigned to clique columns. If t assignments stay in the upper-left block, these two sets have sizes s-t and k-t. Both selected sets determine the off-diagonal assignments uniquely (the support caps just proved); if they collide, there is no term. After deleting those assignments, the remaining terms factor as signed determinants of diagonal submatrices of orders t and j-s+t. Their absolute product is at most sqrt(g(t)g(j-s+t)) by the old Gram theorem. There are at most binom(j,s-t) binom(n-s,k-t) choices of sets. Sum over t from max(0,k-(n-s),s-j) to min(s,k). Squaring the sum gives L(n,k,s), an upper bound for det(B)^2. For exact arithmetic take each square root upward to (floor(10^6 sqrt(g))+1)/10^6. The separate star bound is max over 0<=s<=min(m,n) of min(M,L), also intersected with the previous relaxed star Gram bound. Retain the previous nonclique bound and maximize over possible clique numbers and the two types. Every argument is for literal transfer entries, not arbitrary restrictions.

## 3. Exact replay

Run python3 check_rank30.py next to the unchanged check_rank29.py and check_rank28.py. It recomputes the previous six surviving rank-30 tuples and obtains (tuple; strict upper bound on squared determinant; necessary lower bound; excluded):

    (28,26,24,10,13,14,15) 5902990111541150194 8423789045905096704 True
    (28,27,25,11,13,14,15) 76338894755417174957 75814101413145870336 False
    (30,21,21,6,14,15,14) 3157482953063235 5135673858195456 True
    (30,22,22,7,14,15,14) 38480293492436583 46221064723759104 True
    (30,23,23,8,14,15,14) 457500262359812767 415989582513831936 False
    (30,24,24,9,14,15,14) 5902990111541150194 3743906242624487424 False

Exit 0; checker SHA256 01ee4a85d05feab626857cccc74c4be59703d11ad60361cee16bd326fae6e6de. The three nonexcluded cases are necessary arithmetic configurations, not constructions. The supporting common-basis theorem remains through rank 29. The historical integral rank-fifteen and grade-specific rank-sixteen results and the rank-twelve arbitrary-restriction counterexample retain their distinct scopes. No stock Lean execution or registered proof is asserted.
