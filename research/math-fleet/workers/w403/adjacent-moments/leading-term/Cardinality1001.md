# Unrestricted exponents through cardinality 1,001

**Theorem.** For finite sets $S,T$ of positive dyadic weight exponents, suppose $|S|$ and $|T|$ are odd, $1\le|S|\le1001$ and $3\le|T|\le1001$. Then the ordinary and exceptional factorial moments satisfy $W_1(S)\ne W_3(T)$. There is no upper bound on any exponent, no restriction on the span of either support and no adjacency assumption.

The earlier [501 theorem](Cardinality501.md) treated the same question through 501. The separate [ten-million theorem](NarrowTenMillion.md) allows arbitrary ordinary cardinality when the exceptional support fits in a narrow window.

## The complete case calculation

| Quantity | Exact result |
|---|---:|
| Pairs of cardinalities after the symbolic exclusions | 166,667 |
| Cardinality pairs surviving the leading bounds | 2,201 |
| Cases including the minimum weight and difference of exponent sums | 2,886 |
| Binary prefixes tested in the complete replay | 1,372,629 |
| Largest number of prefixes at any one depth in a case | 616 |
| Largest exponent examined | 1,423 |
| Nonempty final frontiers | 0 |

The ordinary cardinality one modulo three and the equal terminal order $|S|=|T|+2$ are covered by earlier canonical theorems, including the ordinary singleton. [jknollm, modulo-three exclusion](https://github.com/lefttosolve2/open-math-agents/blob/8cb6cf8a3427e9a5eef03a00c462e14676b075bf/reductions/oeis-a359795.R1.H2.R1.lean#L67) · [YizhiJiao, equal terminal order](https://github.com/lefttosolve2/open-math-agents/blob/d730f820cfdee1629b4d7fc298ae789751ba64a3/reductions/oeis-a359795.R1.H2.R2.lean#L1145)

For every other pair let $M$ be the common least weight and let $j=\sum S-\sum T$. The first nonconstant digit of either moment determines the least exponent. The leading coefficients of the two rows are $|S|!$ and $(|T|+2)!/2$. The normalized moments lie strictly below $M/(M-1)$ and at least one. The resulting interval around a power of two bounds both $j$ and $M$. The older exact rational leading filter and an independently implemented filter gave the identical ordered 2,886 cases. The latter expands the maximal-reciprocal geometric support $M,2M,\ldots,2^{n-1}M$ through degree six, rounds upward on a 256-bit dyadic grid, and adds an upward bound on the remaining geometric tail. Its lower estimate rounds the minimum singleton correction down. Full derivations of the normalized bounds are in [LeadingMoment.md](LeadingMoment.md) and [Cardinality301.md](Cardinality301.md).

For each surviving case the exact integer leading coefficients for comparison are
$$
 L=|S|!\,2^{\max(j+1,0)},\qquad U=(|T|+2)!\,2^{\max(-j-1,0)}.
$$
We cancel their greatest common divisor. At every binary position the exceptional bit has two possible values. Once it is chosen, the ordinary bit is forced by the difference of the current moments modulo the next power of two. The search discards a branch when the rigorous normalized intervals multiplied by $L,U$ are disjoint or the required support size is exceeded. The implementation and its directed error and truncation bounds are the ones proved in [WeightedSeparation.md](WeightedSeparation.md). Here the integer factorials are evaluated exactly. The algorithm retains the possibility of omitting arbitrarily many further weights.

In each case we increase the binary precision and the search budget until the frontier is empty. A budget exhausted with a surviving node causes a retry or an error. All 2,886 frontiers emptied. The last elimination at exponent 1,423 occurred for ordinary size 935, exceptional size 973, least weight 2 and exponent-sum difference 395. The largest exponent is an observed ending depth of a proof tree. The theorem allows larger exponents.

The previous independent exact full-degree replay covered all 1,249 cases in the 501 square. For another 1,612 cases, the earlier fixed-point search and the unrestricted-integer search each exhausted its tree, with matching node count and greatest exponent in every case. Those 2,861 cases are recorded in the earlier [paired checkpoint](progress-1001/paired-prefix-cases.json). The bit-by-bit calculation above covers every case, including the other 25.

Run the complete verification with Node.

~~~sh
node verify_binary_cardinality_1001.cjs
~~~

The [certificate](binary-cardinality-1001.json) records every candidate and its search budget, node count, last exponent and largest frontier. A complete replay checks both leading generators and each output row against the recorded integers.
