# A finite obstruction for occupied exponent bands and arbitrary distant marks

This result applies to the actual finite sums in the registered adjacent-support problem. Let $S,T$ be sets of positive exponents; the canonical indices are $s=\{e-1:e\in S\}$ and $t=\{e-1:e\in T\}$. Write $W_1(S)$ and $W_3(T)$ for their ordinary and exceptional factorial subset sums, with weight $2^e$ at exponent $e$.

Choose $r\in\{1,2,3,4\}$, let $L=4,6,9,36$ respectively, and choose integers $E\ge0$ and $u\ge1$. Let $V$ be any nonempty set of at most $r$ positive integers in $[u,Lu]$ with least element $u$. Every class in $V$ is occupied by at least one of the two sides. Suppose every exponent in $S\cup T$ lies in
$$
[1,E]\ \cup\ \bigcup_{v\in V}[vH,vH+E]\ \cup\ [(Lu+1)H,\infty).
$$
The last interval can contain arbitrarily many exponents in arbitrary positions. The fixed block can contain different subsets on the two sides.

**Then $W_1(S)\ne W_3(T)$ whenever $H$ reaches the following explicit threshold.** Form the fixed pool $C=\{2^1,\ldots,2^E\}$ and a multiset $D$ of $r$ copies of $(2^0,\ldots,2^E)$. Here $W_d(C)$ uses the displayed numbers as weights. Write $e_j(D)$ for an elementary symmetric sum of these weights and $(3)_j$ for the rising factorial. Set
$$
 B=\sum_{j=0}^{\min(L,|D|)} (3)_j e_j(D) W_{3+j}(C),\qquad H_0=1+\lfloor\log_2 B\rfloor .
$$
It is enough that $H\ge H_0$. If neither side uses the fixed block, take $C$ empty to obtain the smaller threshold. In particular $H>E$, because the term of order one includes $3\cdot2^E$.

## Proof

Discard every exponent at least $(Lu+1)H$ and replace each remaining moving weight $2^{vH+i}$ by $2^i X^v$. Keep the fixed weights unchanged. Let $P,Q$ be the resulting moment polynomials, of orders 1 and 3 respectively. Each discarded subset term is divisible by $2^{(Lu+1)H}$. A putative finite equality hence gives
$$
P(2^H)\equiv Q(2^H)\pmod{2^{(Lu+1)H}}.
$$

Any subset contributing to a polynomial grade $g\le Lu$ selects at most $L$ moving marks, since each has velocity at least $u$. For a fixed moving selection of size $j$ its contribution, after summing all fixed subsets, is its product times $(d)_j W_{d+j}(C_{\rm actual})$. All weights are positive, $d\le3$, and each side's moving offsets occur in the displayed repeated pool. The coefficient of each polynomial in every tested grade is therefore a nonnegative integer at most $B<2^H$. Reduction modulo $2^H$ and successive division by $2^H$ now give $[X^g]P=[X^g]Q$ for every $0\le g\le Lu$.

Those coefficient rows contradict the existing discrepancy results for one through four classes. For one class the cutoff is $4u$; for two it is $6u$; for three it is $9u$. For four, equality through $36u$ would first force the fourth class by $9u$, then the four-class discrepancy by four times the maximum speed. The preceding arguments need only the finite tested rows. [One-class result](FourthCoefficientObstruction.md) · [Two classes](ThirdVelocityBySix.md) · [Three classes](FourthVelocityByNine.md) · [Four-class discrepancy](FiveSmallSpeeds.md)

For $E=8$ the sufficient spacings are as follows.

| Maximum occupied moving bands | Tested velocity grades | With fixed exponents allowed | With empty fixed blocks |
|---:|---:|---:|---:|
| 1 | $4u$ | 100 | 37 |
| 2 | $6u$ | 126 | 61 |
| 3 | $9u$ | 162 | 95 |
| 4 | $36u$ | 372 | 292 |

For example, take $E=8$, $u=2$, $V=\{2,5,13\}$ and $H=162$. The fixed exponents can be any subsets of $[1,8]$, the occupied moving bands are $[324,332]$, $[810,818]$, $[2106,2114]$, and both sides can contain arbitrary exponents starting at $3078$. Every choice occupying those three bands satisfies the claimed inequality. Odd cardinality and an adjacent pair can be imposed directly in choosing the subsets.

The signed reduction's first child imposes odd cardinalities, an adjacent pair in $t$, a width exclusion, and the canonical prefix-budget conditions. Its second child imposes the narrow width, at least five exceptional marks, a specified adjacent pattern with a missing index, and the same prefix budget. The finite inequality here applies to every instance of either child whose combined exponent support satisfies the band hypotheses. It also applies without those additional child hypotheses. Other support configurations remain unresolved. [Signed reduction 52181](https://www.lefttosolve.com/r/52181)

Run `node verify-finite-bands.cjs` for the [exact threshold table and test receipt](finite-band-check.json). The verifier compares 15,872 polynomial-grade bounds and 560 independent direct finite-moment congruences, including unstructured marks above the cutoff.
