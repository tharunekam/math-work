# One ordinary subsequence from a nearly linear collision budget

Fix finitely many support sizes 2≤k≤d in a hypergraph on the positive ranks. For each k suppose every (k−1)-tuple lies in at most Δ_k k-edges. Suppose the number of edges on the first n sites is at most n^(κ+o(1)) for some fixed κ≥1. Then there is **one** independent set I satisfying

```
|I∩[1,n]| ≥ n^(1/κ−o(1))   for all large n.
```

In particular, n^(1+o(1)) primitive additive collisions allow a B_h subsequence retaining n^(1−o(1)) ranks. If the original row is bounded by Dn^h, that ordinary B_h subsequence has values b_n≤n^(h+o(1)). Constants depend on the row and the fixed order. Positive lower relative density of a B_h subset under merely n^(1+o(1)) collision growth is excluded in general by HighGirthNearLinearGapCounterexample.md. The proof below gives a single infinite thinning and works for ordered finite prefixes without any bounded *vertex* degree assumption.

Write E(n)≤n^κ L(n) with 1≤L(n)=n^o(1). Let s=1−1/κ. Choose a nonnegative, increasing, concave function H with H(0)=0 and H(t)=o(t), majorizing 10(log L(⌈e^t⌉)+(d+5)log(t+2)) for t≥1. For existence, call the displayed expression F(t), use g(v)=sup_{u≥max(1,v)}F(u)/u, and integrate g from 0 to t. This majorizes t g(t)≥F(t) for t≥1. The decreasing bounded g tends to zero, so its integral is concave and sublinear.

Sample rank i independently with probability p_i=i^(−s)exp(−H(log i)). Put n=2^m and consider edges with maximum rank in (n/2,n]. Their largest site has sampling probability ≤C p_n: H has bounded slope. Denote by P the product of the indices of all *other* sites of an edge. The number of positive ordered r-tuples with product ≤x is at most C_r x(1+log x)^(r−1), by induction and the harmonic sum. Each (k−1)-tuple extends in at most Δ_k ways. Hence edges with P≤√n contribute O(p_n √n (1+log n)^d)=o(n p_n/(log n)^4) to the expected fully sampled count in the shell.

For P>√n, concavity with H(0)=0 gives H(log i)≥(log i/log n)H(log n), whence the product of the exp(−H) factors on the other sites is ≤exp(−H(log n)/2). We retain their ordinary power weight P^(−s). For any family of at most M tuples of bounded arity and bounded multiplicity, we have
```
Σ P^(−s) ≤ C M^(1−s)(1+log M)^d.
```
Indeed the contribution from P>M is ≤M^(1−s), and on P≤M this follows by dyadic summation of the tuple counting bound, since s<1. When the prefix has several support sizes, add their finitely many estimates. Apply it at M=⌈n^κ L(n)⌉. The resulting expected fully selected large-product count is at most
```
C p_n exp(−H(log n)/2) n^(κ(1−s)) L(n)^(1−s) (1+log n)^d
  = O(n p_n/(1+log n)^4),
```
using κ(1−s)=1 and our choice of H.

Delete the maximum rank of every fully selected edge. An edge with unselected sites never needs a deletion. The number of these deletions in each dyadic shell is at most n p_n/log n eventually almost surely, by Markov and Borel–Cantelli. Independent sampling on the shell has mean at least n p_n/2 and Chernoff bounds give at least n p_n/4 sampled sites there eventually almost surely. The corresponding failure probabilities are summable since n p_n=n^(1−s−o(1)). Therefore each full late dyadic shell retains ≥n p_n/8 sites, already enough for all intervening prefixes using the preceding shell. The resulting single subset contains no hyperedge.

For an integer row, primitive collisions after cancelling common terms leave distinct sites with nonzero integral coefficients having bounded absolute value and summing to zero. Given the other k−1 sites, the remaining one is determined by the finitely many choices of coefficient vector. Thus the required top codegree is bounded solely in terms of h; size-one supports cannot occur. Invert the lower count for the chosen ranks and apply the original value bound to get the claimed b_n estimate. More generally any incoming index exponent h becomes at most κh with subpower error.
