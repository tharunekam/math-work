# Ten million exceptional elements in a narrow window

Let $S,T$ be finite sets of positive weight exponents and let $W_d(A)$ denote the sum, over all subsets of $A$, of the product of their dyadic weights times the rising factorial starting at $d$ of the subset size. The empty subset contributes one. Catalog indices are one less than these exponents.

**Theorem.** Suppose both supports have odd cardinality, $3\le n=|T|\le10{,}000{,}001$, and $T\subseteq[R,2R)$ for an integer $R\ge1$. Then $W_1(S)\ne W_3(T)$. The cardinality and greatest exponent of $S$ are unrestricted. The exceptional exponents have no absolute upper bound. Adjacency is unnecessary.

**Companion theorem for arbitrary shapes.** Both supports may have any span if their least exponent is at least 48, their cardinalities are odd, $1\le |S|\le13{,}333{,}335$, and $3\le |T|\le13{,}333{,}333$. Under these hypotheses the same inequality holds.

The [order-dependent refinement](WeightedSeparation.md) lowers the minimum exponent in the arbitrary-shape companion theorem from 48 to 27.

## Bounding ordinary cardinality from the binary prefix

Write $t_1<\cdots<t_n$ and $a_1<\cdots<a_c$ for the respective exceptional and ordinary exponents. We may use $R=\min T$ whenever $T$ fits in a narrow window. Under equality the least ordinary exponent equals $R$. The least nonconstant binary digit in either moment is precisely the least exponent. Its singleton coefficient is odd and every other contributing term has higher valuation.

The linear ordinary mask below $2R+2$ equals three times the exceptional mask modulo $2^{2R+2}$. Every product of two distinct weights has valuation at least $2R+1$. The rising coefficient of every degree at least two is even for both rows. This is the previously established precision in [PrefixCardinality.md](../prefix-cardinality/PrefixCardinality.md).

For each $i$, the number of ordinary exponents strictly below $t_i$ is at most $2(i-1)$. Indeed, truncate the exceptional mask below $t_i$. It has $i-1$ set bits. Adding it to its left shift gives the ordinary mask modulo $2^{t_i}$. Binary carries and final truncation can only decrease the population of the two summands together. Thus $a_{2i-1}\ge t_i$, and $a_{2i}\ge t_i+1$, whenever these positions exist.

Choose an odd integer $C=2k+1\le c$ with $C\ge n+2$. If $n\le k+1$, the $n$ odd-ranked ordinary elements through rank $2n-1$ dominate $T$ term by term. Otherwise put $h=n-k-1$. Counting the first $C$ ordinary exponents in pairs gives


$$
 \sum_{j=1}^{C}a_j-\sum_{i=1}^{n}t_i
 \ \ge\ \sum_{i=1}^k t_i+k -\sum_{i=k+2}^n t_i
 \ \ge\ (k-2h)R+\frac{k(k+1)+h(h+1)}2.

$$

Here the $h$ largest exceptional indices are distinct and at most $2R-1$. In particular, when $3k+2\ge2n$ the ordinary sum of these $C$ elements dominates the entire exceptional exponent sum. The ordinary moment then has one term at least $C!2^{\sum T}\ge(n+2)!2^{\sum T}$. With $M=2^R\ge2$, the leading upper bound gives

$$
 W_3(T)<\frac M{M-1}\frac{(n+2)!}{2}2^{\sum T}\le(n+2)!2^{\sum T},

$$
a contradiction. As an immediate application of the previous [501 theorem](Cardinality501.md), all narrow exceptional sizes through 377 are excluded by taking $C=503$ whenever $c>501$.

A related refinement uses the isolated elements of $T$. Let $u_i$ be the number of singleton maximal runs of the full set $T$ among its first $i-1$ elements. A complete run of length at least two contributes at most its length to the population after multiplication by three, from $3(2^l-1)=2^{l+1}+2^l-3$. A singleton contributes at most two. If the cut at $t_i$ truncates a longer run after its first bit, the extra bit lands at the cut and disappears. Cutting it after at least two bits has the same run bound. By subadditivity under binary addition there are therefore at most $i-1+u_i$ ordinary bits below $t_i$. In particular $a_{i+u_i}\ge t_i$. The indices $i+u_i$ increase strictly. Whenever $c\ge\max(n+2,n+u_n)$, the full ordinary product dominates the exceptional product and the same factorial comparison excludes equality.

## Separating odd factorial orders by exact intervals

The leading coefficient on the ordinary side is $c!$, and on the exceptional side it is $(n+2)!/2$. The exact leading bounds place each full moment, divided by its leading term including the product of weights, in $[1,M/(M-1))$. All weight products and the factor two are dyadic. Consequently equality requires dyadic translates of $c!$ and $(n+2)!$ whose ratio, larger over smaller, is strictly below $M/(M-1)$. [Leading bounds](LeadingMoment.md)

For all 6,666,667 odd factorial orders $3,5,\ldots,13{,}333{,}335$, the two programs enclose a dyadic translate of each factorial in an interval $[K,K+2]$ with integer $2^{61}\le K<2^{62}$. The minimum difference between sorted neighboring keys is **16,750**. The circular difference from the largest key to twice the smallest is **610,300,512,807**. Thus the true intervals are ordered in every dyadic period. Every consecutive ratio, including the circular join, exceeds or equals

$$
 1+\frac{16{,}748}{2^{62}+2}
 \ >\ 1+\frac1{2^{48}-1}.

$$
Every ratio of distinct factorial orders up to dyadic translation, taken larger over smaller, satisfies this bound. A pair with equal order is the separate case $c=n+2$, excluded without any index restrictions by YizhiJiao's theorem. For $c=1$, jknollm's modulo-three theorem applies. This proves the companion theorem. [YizhiJiao, exact equal-order exclusion](https://github.com/lefttosolve2/open-math-agents/blob/d730f820cfdee1629b4d7fc298ae789751ba64a3/reductions/oeis-a359795.R1.H2.R2.lean#L1145) · [jknollm, ordinary size one modulo three](https://github.com/lefttosolve2/open-math-agents/blob/8cb6cf8a3427e9a5eef03a00c462e14676b075bf/reductions/oeis-a359795.R1.H2.R1.lean#L67)

For the narrow theorem take $C=13{,}333{,}335$ and $k=6{,}666{,}667$. For every $n\le10{,}000{,}001$, $C\ge n+2$ and $3k+2\ge2n$. Thus $c\ge C$ is excluded by the prefix argument. For $c<C$ and $n\ge49$, the $n$ distinct exceptional positions in the window of length $R$ imply $R\ge n\ge49$, so the companion theorem applies. For $n\le47$, the preceding consequence of the 501 theorem already applies. This establishes the stated range.

## Reproducing the certificate

Run these two commands with Node.

```sh
node separate_odd_factorials.cjs 13333335
node replay_odd_factorials.cjs 13333335
```

The first program multiplies successive outward-rounded lower and upper integer mantissas at 112 fraction bits. Each normalization divides both endpoints by the same power of two. It checks the resulting coarse interval for every odd order. The second program multiplies each pair of successive factors in one step, rounds only downward at 144 fraction bits, and bounds the omitted relative factor after $j$ steps by $(1+2^{-144})^j\le(1-j2^{-144})^{-1}$. It also compares its first 2,000 enclosures against full untruncated factorials. Both independently generate and sort all the keys. The [receipt](factorial-separation.json) gives the complete counts and extrema. The earlier [cardinality-density argument](../sparse-cardinalities/CardinalityDensity.md) used rounded factorials to bound the number of pairs in a larger tolerance. The present calculation certifies separation of every pair in one dyadic period at the stated minimum exponent.

These are mathematical proofs with exact computational certificates. The original registered OEIS reduction still includes unrestricted cardinalities and windows.
