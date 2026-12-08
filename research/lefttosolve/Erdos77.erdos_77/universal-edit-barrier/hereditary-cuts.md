# Hereditary cut rigidity from logarithmic order upward

Let a uniformly random labelled graph have (n) vertices and put

    S = max(1024, 1 + ceil(128 log₂(2n))).

Except with probability at most 2^(3−S)+2^(3−2S), the following assertions hold simultaneously.

* On every induced set of size s≥S, the adjacency has more than one third of its unordered pairs wrong against every fit of rank ≤s/1024. At rank ≤s/256 the lower bound is one quarter.
* For every two disjoint sets X,Y with s=min(|X|,|Y|)≥S, every |X| by |Y| matrix over every field of rank ≤s/512 disagrees with the adjacency on more than |X|·|Y|/3 entries. At rank ≤s/128 the lower bound is |X|·|Y|/4.

The field, matrix and rank factorization can be chosen separately for every set or cut. In particular, errors from a collection of pairwise disjoint Cartesian blocks add even if each block uses its own coefficient field.

## Proof

For fixed X,Y of the same size s, their s² incident bits are independent unbiased bits. The factorization has t=2sr variables and m=s² tests. At r≤s/512 one has t/m≤1/256<1/255. At r≤s/128 one has t/m≤1/64<1/63. Apply the two support counts and Hamming budgets in the accompanying paper. The two exceptional probabilities sum to at most 2^(2−s²/64). There are at most n^(2s) possible ordered cuts of this size. Since s≥128 log₂(2n), the chance of a bad cut of size s is at most 2^(2−2s). Summing over s≥S gives less than 2^(3−2S).

For an induced s-set, the parameter m is s(s−1)/2. Its two exceptional probabilities sum to at most 2^(2−s(s−1)/128). There are at most n^s such sets. Since s−1≥128 log₂(2n), the size-s failure probability is at most 2^(2−s). Its sum over s≥S is at most 2^(3−S).

For |X|=s≤|Y|, restrict the proposed rectangular matrix to a uniformly random s-subset of Y. Its rank cannot increase, and the expected error *fraction* equals the full rectangular error fraction by uniform inclusion probability s/|Y|. Every one of those restrictions exceeds the asserted threshold, so their average exceeds it. Transposition handles the reverse inequality. This step uses no independence between restricted matrices.

Intersect these events of probability 1−o(1) with the classical Erdős first-moment avoidance event and Nguyen–Wood's fixed cross-block integral-surjectivity event of positive limiting probability, as in the main note. For n the largest odd integer ≤k·2^((k−1)/2)/e, every induced set and disjoint cut from size (64+o(1))k upward has the displayed obstructions. Any extension retains the designated original restrictions. These assertions do not determine the maximum possible order R(k,k)−1.

## Why a logarithmic threshold is necessary

For s≥2, every graph on n≥2s²+s·2^(s+2) vertices contains two disjoint sets of size s across which the adjacency is constant. To see this, fix 2s² vertices as the prospective rows. Each remaining vertex has a majority bit on at least s² of these rows; choose one majority bit in case of a tie. At least (n−2s²)/2 columns choose the same bit. A uniformly random s-set of the rows is constant of that bit for each such column with probability at least

    binom(s²,s)/binom(2s²,s)
      ≥ 2^(−s) · ∏_{j=0}^{s−1}(1−j/s²)
      ≥ 2^(−s) · (1−(s−1)/(2s))
      ≥ 2^(−s−1).

The product bound follows by induction from (1−a)(1−b)≥1−a−b on [0,1]. The expected number of agreeing columns is at least s, so an appropriate s-set of rows admits s columns with this common bit. The resulting matrix has rank at most one over every field. Consequently a hereditary positive relative error against linear rank cannot begin at sizes o(log n). The constants in the two thresholds come from different counting arguments; no optimal constant is asserted.
