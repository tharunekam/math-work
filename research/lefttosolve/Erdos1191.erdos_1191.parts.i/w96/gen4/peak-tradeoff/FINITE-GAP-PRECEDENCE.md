# Finite gap estimates and the scope of the dyadic theorem

**Precedence check, 5 December 2026.** The maximum adjacent gap in a dense integer ruler of bounded difference multiplicity is already bounded with the coefficient and additive constant below. Patrizio Cintioli, Theorem 1.5 and §10, gives an explicit proof and credits I. O. Bado, Corollary 1.3, for the earlier result. Cintioli’s Corollary 1.7 establishes both parts of Carter, O’Bryant and Tao’s Conjecture 4.1, including the uniformity in the positional estimate. The calculation here records why this finite estimate does not supply a new problem solution. [Cintioli, arXiv:2612.00687v2](https://arxiv.org/html/2612.00687v2) · [Carter, O’Bryant and Tao, arXiv:2610.36207v1, §4–5](https://arxiv.org/pdf/2610.36207v1)

## A finite counting proof

Let $A=\{a_1<\cdots<a_k\}\subset\mathbb Z$, $k\ge2$. Assume every nonzero integer has at most $\gamma\ge1$ representations as an ordered difference in $A$. Suppose $A$ is covered by $r\ge1$ integer intervals whose cardinalities sum to $N$. For $h\ge1$ let $m_x$ count representations of $x=a+t$ with $a\in A$ and $0\le t<h$. We have $\sum_x m_x=hk$. The support lies in the union of the original intervals each extended by $h-1$ positions. Its cardinality is at most $N+r(h-1)$. Writing $R_A(d)$ for the number of ordered representations of $d$, we obtain

$$
\sum_x m_x^2=hk+2\sum_{d=1}^{h-1}(h-d)R_A(d)
\le hk+\gamma h(h-1).
$$

Cauchy–Schwarz gives the exact estimate

$$
N\ge\frac{hk^2}{k+\gamma(h-1)}-r(h-1).
$$

If $k\ge\gamma$, the deficit of the first term from $k^2/\gamma$ is
$k^2(k-\gamma)/[\gamma(k+\gamma(h-1))]\le k^3/(\gamma^2h)$. When $k<\gamma$ that deficit is negative. Set $h=\lceil k^{3/2}/(\gamma\sqrt r)\rceil$. Since $h-1<k^{3/2}/(\gamma\sqrt r)\le h$, this yields

$$
N>\frac{k^2-2\sqrt r\,k^{3/2}}{\gamma}.
$$

The same counting proof applies to progressions of a common nonzero step $D$ by shifting by $D\{0,\ldots,h-1\}$ and counting differences $Dd$.

Let $G=\max_{i<k}(a_{i+1}-a_i)$, attained at $i$, and put $D_A=a_k-a_1$. Taking $[a_1,a_i]\cap\mathbb Z$ and $[a_{i+1},a_k]\cap\mathbb Z$ gives $r=2$ and $N=D_A-G+2$, including both pairs of endpoints. Therefore, for every real $b$ satisfying $D_A\le(k^2-bk^{3/2})/\gamma$,

$$
G\le(2\sqrt2-b)\frac{k^{3/2}}{\gamma}+2 .
$$

This implies the second estimate in Carter, O’Bryant and Tao’s Conjecture 4.1 for every strong WT triple: Theorem 5.5 of their paper gives $\beta(\alpha+\upsilon)\ge2$. The finite estimate uses no WT witness. Bado’s paper also covers sums of several largest gaps according to Cintioli. The independent arithmetic read-through checked the ceiling choice, the case $k<\gamma$, and the two endpoint contributions.

## Prior sources

- Javier Cilleruelo, *Sidon sets in* $\mathbb N^d$, JCTA 117 (2010), 857–871. Carter, O’Bryant and Tao discuss the flaw in its Theorem 2 and the largest-gap conclusion of its Corollary 6. The preliminary UAM text has a different, weaker Corollary 2.6 and already expands two intervals by a common window. [Published paper](https://doi.org/10.1016/j.jcta.2009.12.003) · [Preliminary text](https://matematicas.uam.es/~franciscojavier.cilleruelo/Preprints/Sidon%20in%20Nd.pdf)
- Robin Riblet, *Sidon sets in a union of intervals*, Theorem 3.1 and (3.1)–(3.4), uses the same finite-window second moment for ordinary Sidon sets. Its proof already gives the input needed for the leading constant in the two-interval case. [arXiv:2202.01296](https://arxiv.org/pdf/2202.01296)
- I. O. Bado, *Gap-tail inequalities and sharp positional stability for dense Golomb rulers*, 2026 preprint, Corollary 1.3. Bibliographic details and the attribution above are taken from Cintioli. A separate publicly indexed primary copy of Bado’s manuscript was not located in this check. [Cintioli’s reference and discussion](https://arxiv.org/html/2612.00687v2)
- Carter, O’Bryant and Tao’s two-block estimates (13) and (18) in §4 also precede the local peak analysis. Cintioli’s proof of Theorem 1.5, §10, uses the same two-interval count and ceiling as above. [October paper](https://arxiv.org/html/2610.36207v1) · [December paper](https://arxiv.org/html/2612.00687v2)

## Relation to the infinite-density question

The gap result, and Bado’s several-gap version as described by Cintioli, restrict empty intervals inside one ruler of prescribed total cardinality and diameter. The W96 dyadic theorem instead uses a dense prefix at $H=2^j$ and upper-bounds the weighted populations of many later disjoint shells, all using the same budget of short differences. It does not assume that the full horizon has near-optimal cardinality or constrain an empty interval. The dyadic argument also needs a discrete inequality controlling the accumulated population by shell increments. The individual finite gap estimate above supplies neither that inequality nor the dyadic thin-index quantifier. The eventual explicit dyadic subcase and its complementary range are recorded in [EXPLICIT-DYADIC-PEAK.md](EXPLICIT-DYADIC-PEAK.md). The related translated-progression result, which links a local upper density to a global normalized lower density, is in [LOCAL-PEAK-TRADEOFF.md](LOCAL-PEAK-TRADEOFF.md). The open infinite Sidon problem still requires an argument for the remaining range or a construction.
