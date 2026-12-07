# The first prime cutoff where a worst interval requires seven rows

The universal prime matching widths at cutoffs 83, 89 and 97 are **183, 183 and 201 integer slots**, respectively. Thus the [exact table](../PrimeWidths.md) and its [first extension](README.md) now cover every cutoff through 97, including composite cutoffs by constancy between primes. At cutoff 97 no set of six or fewer prime rows can witness failure at width 200. A seven-row set does. Every preceding prime cutoff has a witness of at most six rows at one slot below its universal width.

## The 200-slot obstruction

Use the 200 consecutive integers starting at **17,273,669,444,822**, with offsets numbered from zero. The seven rows have the following complete neighbor sets.

|Prime|Relative offsets|
|---:|---|
|67|66, 133|
|71|60, 131|
|73|60, 133|
|79|52, 131|
|83|66, 149|
|89|60, 149|
|97|52, 149|

There are six available positions for seven rows. The phase pattern repeats modulo the product of the rows, 19,657,257,924,641. To construct it, place three left vertices at 0, 8, 14 and three right vertices at 79, 81, 97. Use the seven edges with the displayed prime differences. For each edge from $l$ to $r$, choose $x\equiv-l\bmod(r-l)$ by CRT. In the resulting interval $x+t$, the immediate unused predecessor of this pair is at $2l-r$ and its successor is at $2r-l$. Taking $-52\le t\le147$ excludes all of them.

## Why six rows cannot suffice

Here is a prime specialization of the worker's [six-row geometry](../../short-obstructions/six-row-extremum.md). For $n\ge7$ and $W\ge2n$, a Hall-deficient family of at most six primes at most $n$ exists in some $W$ slots **if and only if** there are three pairs $p_i,p_i+\delta$ of six distinct primes at most $n$, with a common positive gap $\delta$ and $3\min p_i>W$.

Suppose that $s\le6$ rows have at most $s-1$ occupied positions. The prime 2 would occupy at least $\lfloor W/2\rfloor\ge7$ positions, so all selected primes are odd. For each prime draw the edges between consecutive hits of that row. Each row supplies at least one edge because $W\ge2n$. Edges are distinct, since the distance between endpoints determines the prime. Parity makes the graph bipartite. A bipartite graph on at most $s-1$ vertices has at most $\lfloor(s-1)^2/4\rfloor$ edges. This excludes $s\le5$. For $s=6$ equality forces a complete bipartite graph with parts of sizes two and three, and exactly one edge per row. In particular every selected prime $p$ has exactly two hits and $W<3p$.

Let $u<v$ be the two vertices on the smaller side. No vertex $w$ on the other side lies between them. If $u<w<v$, the lengths $d=w-u$ and $e=v-w$ are different primes. If $d<e$, the next hit of the $d$-row at $w+d$ lies between $w$ and $v$. If $e<d$, the preceding hit of the $e$-row at $w-e$ lies between $u$ and $w$. Both violate the two-hit conclusion. Therefore the two prime distances from every $w$ differ by $v-u$. The six distinct labels split into three disjoint equal-gap pairs. Conversely the [equal-gap construction](README.md) yields a failed interval of $3\min p_i-1$ slots, and restricting to a shorter interval preserves the deficiency.

At $n=97$ and $W=200$ this leaves only 67, 71, 73, 79, 83, 89, 97. The only gap appearing in at least three pairs is 6, and its three pairs are $(67,73),(73,79),(83,89)$. The repeated 73 prevents them from being disjoint. Hence no six-row witness exists at width 200. The same exclusion applies already at width 194.

## Classifying minimal seven-row obstructions with two hits per row

Suppose seven distinct odd row moduli each have exactly two hits in the interval. Associate to each modulus its edge between those hits. Edges are simple and distinct, since their lengths are the row moduli, and the parity of the slots gives a bipartition. The family is minimally deficient if and only if this graph is $K_{3,3}$ with two disjoint edges removed, after omitting unused vertices.

In fact, a minimal obstruction has exactly six occupied slots: at most five would permit at most six distinct edges in a bipartite graph. A bipartition of six occupied slots supporting seven edges has types $2+4$ or $3+3$. A $2+4$ graph with seven edges contains a complete $2+3$ graph and hence a deficient six-row subfamily. In a $3+3$ graph exactly two of the nine possible edges are absent. If they meet, the other two vertices in their common part are adjacent to all three vertices in the opposite part, again giving a six-row obstruction. If the missing edges are disjoint, each part has just one full-degree vertex; no complete $2+3$ subgraph exists. Five or fewer edges cannot be deficient by the bipartite edge bound proved above. This proves the converse as well.

The seven rows at 97 have exactly this shape. The companion file `seven-row-omissions.json` gives all seven distinct six-row matchings in the displayed 200-slot interval, one for each possible omitted prime. The offsets are zero-based. Divisibility, range, and pairwise distinctness have been checked for all 42 retained assignments.

## Universal upper bounds and earlier cutoffs

The union-mask dynamic program checked **every** prime row selection and phase assignment at width 183 for cutoff 89 and at width 201 for cutoff 97. It expanded 463,855 and 571,090 states, with peak frontiers of 45,237 and 58,374 masks respectively. As described in [the original finite proof](../PrimeWidths.md), for the same mask and remaining rows the highest row count dominates all smaller counts. Every actual translate induces one of the phase choices considered.

For the lower bound at 83 use the three disjoint gap-12 pairs with smaller primes 61, 67, 71. They give width at least $3\cdot61=183$. Monotonicity sandwiches both cutoffs 83 and 89 between this lower bound and the verified upper bound at 89. Through 53 the two-prime witnesses attain the exact thresholds. The equal-gap construction attains the thresholds at 59, 67, 79, 83 and 89. Two rows suffice at 61, 71 and 73.

Run the following in this directory to reconstruct the CRT witness, exhaust the candidate pairs and repeat the universal dynamic programs.

```sh
python3 check_seven.py > /tmp/prime97-replay.json
cmp /tmp/prime97-replay.json seven-row-receipt.json
```

The upper verification here uses exhaustive finite computation. The minimum-witness theorem uses the graph argument above.

The independent row-family depth-first search also returned success at both upper endpoints. At 89 it inspected 122,925 families and 4,303,167 phase states. At 97 it inspected 203,843 families and 6,833,025 phase states. Reproduce these checks with `node phase_search_extended.js --check-width 89 183` and `node phase_search_extended.js --check-width 97 201`. The pinned kernel separately accepted `SevenAt97.lean`, which directly rules out distinct offsets at the displayed 200-slot interval. Its command and full axiom output are in `seven-at-97-kernel.json`.
