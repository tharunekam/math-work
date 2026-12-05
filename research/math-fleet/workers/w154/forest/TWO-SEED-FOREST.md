# Two-seed component products for the repeated prime 53

Let $n=2^a53^e\prod_{p\in P}p$ be unitary perfect, where $P$ consists of simple odd primes other than 53. Suppose $4096\mid e>0$, $a\equiv2\pmod4$, $13\nmid a$, and every member of $C=\{3,5,7,13,127,211,421\}$ lies in $P$. Then the two parts of the odd divisor graph satisfy a power-of-53 constraint which already gives the following lower bounds.

| Hypotheses in addition to the common core | Lower bound on $a$ |
|---|---:|
| $3\nmid a$ | 482 |
| $3\mid a$ | 11,178 |
| $3\nmid a$ and one of the four canonical larger cores occurs | 3,598 |
| $3\mid a$ and one of the three canonical prime regimes occurs | 14,310 |
| $3\mid a$ and 3391, 8191, 13567, 16381, 131071 all occur | 107,778 |

In the last case $e\ge20,480$ as well. These are necessary conditions. A minimizing allocation in the computation need not come from a solution.

## Exact identities

Unitary perfection gives

$$
(2^a+1)(53^e+1)\prod_{p\in P}(p+1)=2^{a+1}53^e\prod_{p\in P}p.
$$

Since $2^{26}\equiv-1\pmod{53}$ and $2^4\not\equiv1\pmod{53}$, the order of 2 modulo 53 is 52. Thus $13\nmid a$ implies $53\nmid2^a+1$. Every simple $q\in P$ is supplied exactly once by either one of the odd seeds $U=2^a+1, V=(53^e+1)/2$, or a form $p+1$ with $p\in P$. Indeed $v_2(53^e+1)=1$, and each $q\in P$ has exponent one on the right side. If $q\mid p+1$, then $q\le(p+1)/2<p$. Following the unique supplier of each $q$ therefore terminates at exactly one seed. Write $P_U,P_V$ for the resulting partition. The two ends of each simple divisibility edge belong to the same part. The product of the roots of the two parts is $U,V$, respectively.

Let $K_i=\sum_{p\in P_i}v_2(p+1)$, $T_i=\sum_{p\in P_i}v_{53}(p+1)$, and $W(S)=\prod_{p\in S}(p+1)/p$. The total valuations give $K_U+K_V=a$ and $T_U+T_V=e$. Inside either part, the simple non-root factors cancel in the product of $(p+1)/p$. Every remaining denominator is a root prime, and every remaining numerator is a power of 2 or 53. Thus

$$
W(P_U)=\frac{2^{K_U}53^{T_U}}{2^a+1}
      =\frac{X}{1+2^{-a}},\qquad
W(P_V)=\frac{2^{K_V}53^{T_V}}{(53^e+1)/2}
      =\frac{2}{X(1+53^{-e})},\qquad X=\frac{53^{T_U}}{2^{K_V}}.
$$

These formulas give $1<X<2$, including when a part is empty. In particular $T_U\ge1$ and $K_V=\lfloor\log_2(53^{T_U})\rfloor$. For any known set $F\subseteq P$, color its components according to their seed. Writing $A=F\cap P_U$ and $B=F\cap P_V$ gives the strict rational interval

$$
             W(A)< X < 2/W(B).
$$

The component of 5 always has color $U$, since $a\equiv2\pmod4$. If $3\mid a$, then $a\equiv6\pmod{12}$ and $2^6\equiv-1\pmod{13}$, so the component of 13 also has color $U$. No requirement is imposed on the colors of the remaining components. Any further restriction on them could strengthen the result.

## Finite checks

The common core has four components, $\{3,5\},\{7,13\},\{127\},\{211,421\}$. There are four allowed colorings when $3\mid a$ and eight when $3\nmid a$. For each $t\ge1$, put $x=53^t$ and $k=\operatorname{bitlength}(x)-1$. The script tests each rational interval using exact integer inequalities. It requires $t\ge\sum_{p\in A}v_{53}(p+1)$, $k\ge\sum_{p\in B}v_2(p+1)$ and $a\ge k+\sum_{p\in A}v_2(p+1)$, and rounds the last lower bound up to the next allowed residue class. Once $k+\min_A\sum_{p\in A}v_2(p+1)$ reaches the smallest possible bound encountered, all later $t$ are exhausted by monotonicity. Fixed-point integer floors speed up interval comparisons. Equality of floors triggers an exact cross-multiplication.

For the common core and $3\mid a$, the first admissible $t$ is 1948, with $k=11157$. The minimizing first color is $\{3,5,7,13,127\}$. For $3\nmid a$, the corresponding values are $t=82,k=469$ and first color $\{3,5,127\}$. With all five extra primes in the last row of the headline table, the first admissible $t$ is 18807. Since $e\ge T_U=t$ and $4096\mid e$, this gives $e\ge20480$.

The individual larger-core bounds are given below. Entries list the required primes beyond the common core. When a regime offers several possible additional primes, the minimum applicable bound applies to their disjunction.

| Additional primes | $3\nmid a$ | $3\mid a$ |
|---|---:|---:|
| 3301, 8191, 16381, 26407 | 7,630 | impossible because 13 is already supplied by $U$ |
| 3391, 6781, 13567, 53887 | 3,598 | 14,298 |
| 3391, 8191, 13567, 16381 | 7,822 | 18,510 |
| 3391, 8191, 13567, 27127 | 3,598 | 14,298 |

| Canonical three-regime refinement, $3\mid a$ | $a\ge$ |
|---|---:|
| 3391, 6781, 13567, 53887, 107773 | 21,630 |
| 3391, 6781, 13567, 53887, 131071 | 14,310 |
| 3391, 8191, 13567, 16381, 131071 | 107,778 |
| 3391, 8191, 13567, 16381, 430783 | 18,522 |
| 3391, 8191, 13567, 16381, 524287 | 18,510 |
| 3391, 8191, 13567, 27127, 53887 | 18,330 |

Run `python3 verify_forest.py` to reproduce `receipts.json`. Run `python3 ../independent_replay.py` from this directory for an independent traversal of the divisor components and full unscaled integer cross-products. The companion prime-profile note identifies the canonical sources of all larger input sets. The two-seed identities use the standard unitary divisor balance and unique divisibility of simple primes. A source audit of all 110 reductions under the pinned `...H2.R1.H2` neighborhood found the previous prime-profile results, and did not locate these two-seed bounds. That audit is local to the indicated subtree.


## Related work and the seven-prime theorem

Steven Khimba’s December 4 submission constructs the simple primes reached from the binary seed and proves a general transfer identity and dyadic interval. The identity $K_U+\lceil\log_2(53^{T_U})\rceil=a+1$ in this regional case specializes that earlier result. The present calculation uses both component products, the seven forced primes and their possible allocations to bound $a$ numerically. [Earlier general construction](https://github.com/lefttosolve2/open-math-agents/pull/193821) · [Earlier transfer and interval proofs](https://github.com/steven-khimba/open-math-agents/blob/65518ded608bdc7f192dff3f1065672f1c3c91d1/research/erdos1052/erdos1052-common-multiple-transfer.lean#L342)

The end theorem `UnitarySevenPrimeBounds.core_lower_bounds` starts from an actual unitary perfect number, uniqueness of 53 as repeated odd prime, divisibility by the seven listed primes, $a\equiv2\pmod4$ and $13\nmid a$. Those assumptions suffice for the 482 and 11,178 bounds. The remaining numerical rows still have separate arithmetic certificates. [End theorem](../forest-bridge/UnitarySevenPrimeBounds.lean)
