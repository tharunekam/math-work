# Explicit terminal-exponent bounds at growing arities

Let $k$ be the number of distinct prime factors of a fixed point of the original OEIS A067599 encoding. Write $q$ for the largest prime and $e$ for its exponent. The following bounds improve the previously archived $e\le k-2$ for the indicated arities.

| Minimum $k$ | Upper bound on $e$ |
|---:|---:|
| 20 | $k-3$ |
| 42 | $\lfloor 3k/4\rfloor$ |
| 62 | $\lfloor 2k/3\rfloor$ |
| 312 | $\lfloor k/2\rfloor$ |

Let $D(x)=10^{\operatorname{digits}(x)}$. For $k\ge20$ the largest prime exceeds 11, so $10q^{a-1}/D(a)$ is nondecreasing in $a$. If $e>k/2$, put $s=\lfloor k/2\rfloor$. The decimal code budget in the [independent replay](theorem.md) gives $q^s<0.015D(s+1)100^k$. This rules out $q\ge20000$. Indeed $20000^s=2^s100^{2s}\ge 2^s100^k/100$. For every $s\ge10$ one has $2^s>15(s+1)$ by induction from $2^{10}>165$. Finally $D(s+1)\le10(s+1)$. Violating any of the four bounds in its stated range implies $e>k/2$. All possible terminal primes in a violation therefore occur among the 2,262 primes below 20,000.

For each $k,q$ and proposed upper bound $h$, order the primes strictly smaller than $q$ by decreasing $D(p)/p$, and take the first $k-2$ of them. Denote this set by $T$. In the exact budget, bounding the first-prime factor by $3/2$ and taking these largest possible interior ratios gives a necessary inequality for $e\ge h+1$:

$$
2 q^{h+1}\prod_{p\in T}p
<
3\cdot10^k D(q)\,\frac{D(h+1)}{10}\prod_{p\in T}D(p).
$$

The first reader tests this inequality for every $k,q$ with $20\le k\le \pi(q)$. It bounds $1000\log_{10}p$ between the two consecutive integers obtained from the exact decimal length of $p^{1000}$. Every undecided comparison is resolved by multiplying the original integers. It checks 2,516,646 pairs for each of the four laws. In the first three fractional laws, the highest arities surviving this necessary comparison before their stated cutoffs are 311, 61 and 41, respectively. The gap-three comparison excludes every possible pair at arity at least 20. Earlier surviving pairs are possibilities under an upper bound and do not assert an actual fixed point.

The second reader uses no logarithms or rounded comparisons. For a fixed terminal prime, work separately in each residue class of $k$ modulo the denominator of the law and split wherever $D(h+1)$ changes. Within one segment, if $k$ increases by $b$ and $h$ increases by $a$, the ratio of right side to left side changes by $10^b/q^a$ times the next $b$ ratios $D(p)/p$. Those ratios are nonincreasing, so the sequence of successive multipliers is nonincreasing. The maximum on a segment can therefore be located by exact cross-multiplication and binary search. The final comparison at each segment maximum is an exact integer comparison. This independent test resolves 4,430 maxima for the half bound, 15,228 for two thirds, 21,114 for three quarters, and 5,665 for gap three.

Run the adjacent ordered-terminal-bounds.mjs with Node. Both algorithms must reproduce the archived counts. The previous general inequalities and low-arity exclusions are recorded in [the earlier terminal-span analysis](../structure/terminal-span.md). A Lean formalization of these explicit cutoffs is outstanding.
