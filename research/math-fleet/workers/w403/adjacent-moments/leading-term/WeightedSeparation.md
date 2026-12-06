# A minimum-exponent bound of 27 for unrestricted shapes

**Theorem.** Let $S,T$ be two finite sets of positive exponents, with odd cardinalities $c,n$, respectively. If $1\le c\le13{,}333{,}335$, $3\le n\le13{,}333{,}333$, and every exceptional exponent is at least 27, then $W_1(S)\ne W_3(T)$. There is no upper bound on any exponent and no restriction on gaps. Under equality the least exponents must coincide, as proved in [NarrowTenMillion.md](NarrowTenMillion.md).

## A sharper tolerance depending on the smaller order

Put $p=\min(c,n+2)$ and $q=\max(c,n+2)$. The cases $c=1$ and $c=n+2$ follow from the prior canonical results cited in [NarrowTenMillion.md](NarrowTenMillion.md). In the remaining cases $3\le p<q$. For a row of terminal factorial order $v$ and minimum weight $M=2^R$, write $A_v$ for the moment divided by its leading term. With $X$ the sum of the reciprocal weights, $X<2/M$. The ratio between consecutive terms in the normalized elementary-symmetric expansion is at most $X/[j(v-j+1)]\le X/v$. The minimum weight supplies a degree-one term $1/(vM)$. This proves

$$
1+\frac1{vM}\ \le A_v < \frac{vM}{vM-2}.
$$

In particular, equality requires dyadic translates of the factorials of orders $p,q$ with larger-to-smaller ratio below $1+2/(pM-2)$. This tolerance shrinks with $p$. [Earlier reciprocal bounds](../mask-distribution/SparseCardinalities.md)

The exact grid in the preceding paper encloses each odd factorial within two units in a common dyadic period. Its global separation after subtracting those two units is 16,748, and every denominator in the comparison is at most $2^{62}+2$. At $R\ge27$ the global separation suffices for all smaller orders above 4,103,145. For each of the 2,051,572 smaller odd orders in the remaining range, we locate its grid key in the full sorted array and use the smaller distance to its two neighbors, including the circular join. Only the orders 15, 6,525, 14,537, 26,175 and 1,261,399 require another comparison. Their respective sufficient exponents from this test are 28, 28, 31, 33 and 28.

For each of those five orders, we examine every grid key in its tolerance at $R=27$, retain only larger factorial orders, and test the full interval $[K(1+1/(vM)),(K+2)vM/(vM-2)]$ separately at each remaining exponent. None of these five neighborhoods crosses the circular join. The exhaustive list is

| Smaller order | Larger order | Remaining minimum exponents |
|---:|---:|:---|
| 15 | 8,884,395 | none |
| 6,525 | 5,320,003 | none |
| 14,537 | 2,912,461 | 29 |
| 26,175 | 1,261,399 | 32 |

Both surviving larger orders are one modulo three. By jknollm's ordinary-cardinality exclusion, the ordinary support must have the smaller order. The last two cases therefore have cardinalities $(14{,}537,2{,}912{,}459)$ and $(26{,}175,1{,}261{,}397)$ respectively. [Canonical modulo-three theorem](https://github.com/lefttosolve2/open-math-agents/blob/8cb6cf8a3427e9a5eef03a00c462e14676b075bf/reductions/oeis-a359795.R1.H2.R1.lean#L67)

## The two prefix exclusions

Assume the exceptional bit at exponent $h+1$ is $t$. Given the two prefixes through $h$, the possible ordinary bit is uniquely $t$ or $1-t$, as dictated by bit $h+1$ of the difference of their moments. Inserting a mark changes its moment by $2^{h+1}$ times an odd number, since the row starts at 1 or 3. Both values of $t$ are tested. A hypothetical solution therefore has a surviving prefix at every depth.

Each prefix has the normalized lower bound $P$ obtained by sending all unassigned weights to infinity. Its normalized upper bound is
$$
 P+\frac4{2^{h+2}-1}\sum_{j=0}^{k}
 \frac{e_j(2^{-a_1},\ldots,2^{-a_k})}{v(v-1)\cdots(v-j)}.
$$
Here $k$ is the number of assigned marks and $v$ is the terminal factorial order. This formula is used only when the row has room for another mark, so all divisors are positive. For a full row the upper bound equals $P$. The positive-series tail proof is in [Cardinality301.md](Cardinality301.md).

For reproducibility the implementation keeps $2^B$ times each normalized prefix coefficient rounded downward. With $J=\min(\text{capacity},\lceil(B+3)/(R+\lfloor\log_2v\rfloor-1)\rceil)$, the omitted tail is below one scaled unit by the geometric ratio proved above. Each inserted mark introduces at most $J$ rounding units. Later insertions amplify their sum by at most $\prod(1+2^{-a})<3$. The implementation adds $3(H+1)(J+1)+2$ scaled units for a search through height $H$. The same allowance covers the slope sum since its extra divisors $v-j$ are at least one. All final upper divisions round outward.

The low binary digits of the moments are stored exactly modulo $2^{H+2}$. A product of $j$ distinct available weights has valuation at least $jR+j(j-1)/2$, so all degrees past the precision cutoff vanish. Finally, the four factorials are independently enclosed at 2,048 fraction bits by multiplying exact blocks of consecutive integers and rounding their endpoints outward. The common-scaling convention agrees with the 61-bit keys for these four interior intervals.

| Ordinary size | Exceptional size | Minimum exponent | Prefixes tested | Largest frontier | Last exponent tested | Surviving prefixes |
|---:|---:|---:|---:|---:|---:|---:|
| 14,537 | 2,912,459 | 29 | 8,425 | 12 | 1,861 | 0 |
| 26,175 | 1,261,397 | 32 | 149 | 4 | 103 | 0 |

The first tree was also repeated at 6,100 fraction bits, using 6,400-bit factorials, with identical counts at every stage. An implementation evaluating full untruncated prefix polynomials with rational cross-products independently matched the first tree through exponent 345 and the whole second tree. Exhausting the two frontiers proves the theorem. Earlier canonical and research contributions to the leading estimates, low-prefix method and equal-order case are credited in the linked papers.

Run the complete replay with Node.

~~~sh
node verify_weighted_separation.cjs
~~~

The [machine-readable certificate](weighted-separation-27.json) includes the grid neighborhoods, all candidate pairs and the number of surviving prefixes at every depth.
