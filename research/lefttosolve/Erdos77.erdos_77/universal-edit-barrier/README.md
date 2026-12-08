# A simultaneous edit obstruction over every field

Write m=n(n−1)/2. For every n≥1,024, a uniformly random graph on n labelled vertices has the two following properties simultaneously except with probability at most 2^(1−m/64)+2^(1−m/48).

1. Every n-by-n matrix of rank at most n/1,024 disagrees with the adjacency of the graph on more than m/3 unordered pairs.
2. Every n-by-n matrix of rank at most n/256 disagrees on more than m/4 unordered pairs.

These quantifiers range over every field, every choice of diagonal, and matrices without a symmetry requirement. A pair is erroneous if either of its two directed entries disagrees. The stronger property already holds when only the entry above the diagonal is tested.

## Counting supports in variable characteristic

For each i<j, use the polynomial f_ij=Σ_h x_ih y_hj, with h from 1 through r. The m polynomials in t=2nr integer-coefficient variables have degree two and coefficient norm one. After evaluation in any field, the support {ij:f_ij≠0} records the upper-triangular support of the product. Every rank at most r matrix admits this factorization. Any error-free upper-triangular entry has support exactly equal to its graph-adjacency bit. Bounding the number of supports therefore suffices even if a nonzero value different from 1 creates an additional disagreement.

Nelson's all-fields zero-pattern theorem bounds the number of such supports by K whenever

    K > binom(2m+t,t) [log₂(3K)+2m log₂(e m)].

Its definition of realizability explicitly permits a different field for every support. This is essential to the common quantifier here. Nelson extends the fixed-field zero-pattern argument of Rónyai, Babai and Ganapathy. [Peter Nelson, *Almost all matroids are non-representable*, Theorem 2.1](https://arxiv.org/abs/1605.04288).

When r≤n/1,024 and n≥1,024, t/m≤1/255. The bound (e(2m+t)/t)^t is increasing in t>0, so binom(2m+t,t)≤(511e)^(m/255)<2^(11m/255). The r=0 support is the empty set and can also be handled directly. Put K=2^ceil(m/16). The bracket in Nelson's inequality is at most 4m², using log₂ m≤m/2 for m≥4. For m≥4096, 4m² < 2^(m/64). This holds at 4096; when m grows by one, 2^(1/64) exceeds (1+1/m)², which follows already from 4097^128<2·4096^128. Since 11/255+1/64<1/16, the hypothesis for K holds.

At rank r≤n/256 we have t/m≤1/63 and (127e)^(m/63)<2^(m/7). Set K=2^ceil(m/6). The same bracket bound applies, and 1/7+1/64<1/6.

## Hamming balls and the graph experiment

The number of binary vectors within distance floor(m/3) of a fixed vector is at most 2^(m/3)(3/2)^m. Multiply each term in the restricted binomial sum by 2^(m/3−j)≥1, then complete the binomial expansion. Its base-two logarithm is less than (59/64)m, by the integer inequality 3^192<2^305. Multiplication by the number of supports gives an exceptional probability at most 2^(1−m/64). For radius floor(m/4), the analogous factor is 3^(m/4)(4/3)^m. Its logarithm is at most (13/16)m since 3^12>2^19. The second exceptional probability is at most 2^(1−m/48).

More generally if r=o(n), Nelson's bound gives exp(o(m)) supports. For each fixed η>0 the (1/2−η)m Hamming balls have size 2^[(1−c_η)m] with c_η>0. The shortest error distance from any rank at most r matrix is therefore at least (1/2−o(1))m with probability tending to one. An all-zero matrix gives at most (1/2+o(1))m errors with probability tending to one, so this error fraction is asymptotically exact.

## Ramsey graphs at the first-moment scale

Take n to be the largest odd integer ≤k·2^((k−1)/2)/e. The probability of a monochromatic k-set tends to zero by Erdős's first moment. The probability that a fixed (n−1)/2 by (n+1)/2 cross-adjacency has an integral right inverse tends to a positive constant by Nguyen and Wood. Both properties can therefore hold along with the two edit bounds. In any induced extension the original pairs and the integral right inverse are preserved. There exists a vertex-maximal k-avoider carrying all the certificates on this designated n-vertex induced subgraph. The error denominators above count the original pairs, not new vertices of the extension. See the [integral witness and maximality proof](https://github.com/tharunekam/math-work/blob/c965978ad6870cc3cf9a2b74a9391fe4014e019c/research/lefttosolve/Erdos77.erdos_77/isotropic-rank-recursion/maximal-rank-barrier.md). [Nguyen and Wood](https://arxiv.org/abs/1806.00596).

These random graph estimates impose no rank hypothesis on the actual maximum-order critical graphs. They show why a rank upper bound inferred solely from first-moment-scale order or one-vertex nonextendability cannot settle the Ramsey limit.

## Verification scope

`RamseyEditBudget.lean` formalizes the two integer Hamming-ball entropy bounds and their finite union bounds. `RamseyIntegralBlock.lean` transfers an integral right inverse to an arbitrary-field lower rank bound on any matrix containing the given block. The all-field support-count theorem, integral-surjectivity limit and the probability argument are attributed paper inputs. The workflow also checks the eight exact arithmetic guards and all 64,513 consecutive graph orders from 1,024 through 65,536.

Every induced subset and every rectangular cut with both sides at least max(1024, 1+ceil(128 log₂(2n))) obeys analogous bounds simultaneously. A deterministic constant biclique shows that a logarithmic minimum side is necessary in order of magnitude. Exact scope and proof are in [Hereditary cut rigidity](hereditary-cuts.md). `RamseyEditFootprints.lean` counts actual finite edit masks and bounds the size of their union over all named supports. The independent finite checker exercises 4,448 rectangle masks, 534 Hamming spheres, 4,096 dyadic cutoffs and 191 majority-sampling ratios.
