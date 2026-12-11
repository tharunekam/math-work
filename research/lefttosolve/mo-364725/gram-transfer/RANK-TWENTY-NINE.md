# Exact physical common binary/ternary bases through rank twenty-nine

Independent supporting extension of RANK-TWENTY-EIGHT.md at 0fc235e8bff6aa922f44e0f2c0042a88282b8b85. Retain im D = ker A integrally, N = A_U D_U, the preceding physical rank recurrence, transfer two-minor property and Gram eigenvalue bound. This is mathematical research, not a principal lease, registered proof, stock Lean acceptance or integral unit basis.

## 1. Johnson codegrees

Consider the induced Johnson adjacency graph of n distinct upper labels (size q+2), of clique number k. Adjacent labels F=T+x and G=T+y have two classes of common neighbors: labels containing T and labels T-i+x+y. Each class together with F,G is a clique, so each class has size at most k-2. Thus adjacent vertices have codegree at most 2(k-2). Nonadjacent labels at Johnson distance two have at most four common neighbors (remove one of the two vertices of F\G, insert one of the two vertices of G\F); larger distance has no common neighbor. Count unordered pairs of edges with a common endpoint in two ways: with E graph edges, sum_i binom(d_i,2) <= 2(k-2) E + 4 (binom(n,2)-E). Given sum_i d_i=2E, the left side is minimized by degrees differing by at most one, by discrete convexity. Exhaust all integer E to get a lower bound on nonedges. Take the maximum of this and the old recursive nonedge bound. For triangle-free graphs use k=2; this bound also holds when there are no edges.

## 2. Clique-sensitive support moment

For a fixed maximum clique of k>=3 upper columns, use its star/top classification from RANK-TWENTY-SEVEN.md. In a star, the number of active lower rows contained in its common middle F is at most m=max(b,c), by the opposite-part unit projection proved there. Every other row is nonzero on at most one of those k columns, so has at most n-k+1 nonzeros in the full square. In a top, every row meets at most three clique columns, so all rows have at most n-k+3 nonzeros. Neither conclusion restricts the ambient ground cardinality.

Define Q(t,s) as the minimum sum of squares of s nonnegative integers with sum t: writing t=sd+r gives (s-r)d^2+r(d+1)^2. For a total of T nonzero entries, if m rows are unrestricted and n-m rows capped by C, the minimum row squared-degree sum R2 is Q(T,n) for T<=nC and (n-m)C^2+Q(T-(n-m)C,m) otherwise. This follows by moving a unit from a larger to a smaller degree whenever the smaller degree is below its cap and the gap is >=2. If T>mn+(n-m)C, discard as impossible. Using exactly m unrestricted rows is a relaxation of at most m. For a star use C=n-k+1, and for a top m=0,C=n-k+3.

Use the column Gram B^t B. Its diagonal squares sum to at least Q(T,n). Its M=n(n-1) ordered off-diagonal absolute values are overlap counts by the unit-two-minor property; their sum is at least P=R2-T. At least K=2h of them are <=1, from h Johnson nonedges. If P<=M, their squared sum is at least Q(P,M), by integer convexity and monotonicity. If P>M and K<M the bound is K+Q(P-K,M-K): for fixed total P the minimum with the cap is achieved by filling all K capped positions to one and balancing the others, by the same unit transfers. If P>M and K=M the configuration is impossible. These lower bounds are valid even when the actual sum exceeds P, by monotonicity. Thus S=Q(T,n)+off is a valid lower bound for tr(G^2); discard S>T^2. Apply the earlier eigenvalue product bound using a lower rational truncation of sqrt((n-1)(nS-T^2)) to six decimals, then maximize over integer T. Separately compute the star and top bounds and take their maximum, then minimum with the preceding Laplace bound. Maximize over clique sizes. The no-triangle case uses unrestricted rows. All calculations are integer or exact rational.

## 3. Exact cut enumeration

The new bound excludes all three residual tuples at rank 29 from the previous checker. Tuple order (u,v,w,a,z,b,c):

    (28,23,22,8,13,14,14): upper < 65343890621283037; required >= 103997395628457984
    (28,24,23,9,13,14,14): upper < 763127661700889431; required >= 935976560656121856
    (29,21,21,7,13,15,13): upper < 5254776289031448; required >= 11555266180939776

Run python3 check_rank29.py alongside the unchanged check_rank28.py from the parent. Exit 0, with every cut through rank 29 excluded. The new checker SHA256 is ead33a86ba2be5b40a3592f317de18db24735b62ba033fbb55291419206744a2; dependency SHA256 2d0e4ecd317c7829c18dc5a7d4e8c4b82d3c587d252221b1f8da8f1814649052. Rank 30 now has six necessary surviving tuples rather than twenty: (28,26,24,10,13,14,15), (28,27,25,11,13,14,15), (30,21,21,6,14,15,14), (30,22,22,7,14,15,14), (30,23,23,8,14,15,14), (30,24,24,9,14,15,14). These are not constructed counterexamples.

The exact cut identities and finite matroid intersection give an actual simultaneous binary and ternary column basis for rank L<=29. No unit integral basis is asserted. The rank-twelve arbitrary restriction counterexample (84333f09e8ed2edbd323e69c974ea834efdc4138, strict run 47540822662) and rank-fifteen and grade-specific rank-sixteen integral theorems retain their distinct scopes. The initial marked lattice proof eff3fa89e0637cbcaf576640b0dc51ddb7d6cc5e is preserved. No stock Lean verification has been performed on this new theorem; the full original remains open.
