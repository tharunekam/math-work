# Positive inputs through one trillion

For each primitive triple let $1+ax=d s^2$ with $d$ squarefree. A prime dividing $d$ divides $(a-b)(a-c)$ and is coprime to $a$. This follows because the prime must also divide another factor of the square product. Thus the divisors of the squarefree difference support give all possible $d$. For each one, the bound $x\le X$ implies $s\le\lfloor\sqrt{(aX+1)/d}\rfloor$. The search exhausts this interval for $s$ and checks the exact integral square root of every modular survivor.

After removing the known 381-curve, 95-curve and newly completed whole-curve lists, 547 distinct curves remained from the dense and sparse incidence projections. At $X=10^{12}$, the search covered 13,624 square classes and 3,394,110,613 square-part positions. It found 543 curves with three positive inputs and four with four in this range. Three of the fourth inputs lay beyond the earlier scan. [Projection verifier](trillion-input-projection.mjs) [Per-curve results](trillion-strong-results.json)

The dense 256-height and sparse 703-height receipts contributed 122 distinct candidate coefficients absent from the earlier reservoir of 662. Forming every triple that uses at least one of these 122 makes this coefficient set disjoint from the previous transposed census. The search tested 10,114 heights from $1,\ldots,10000$ and the source coefficients. For each height, 64 odd primes were chosen that divided none of its linear factors. An XOR lookup on the Legendre signs gave 183,724 exact square-product incidences. Merging primitive presentations, then checking all models with at least two inherited inputs through 262,144 and at their integral regular mark, found 1,820 curves with two recorded inputs, 112 with three, 13 with four and two with five. Both five-input triples were previously known. [Transposition source](transposed-new-incidences.mjs) [Exact results](transposed-new-results.json)

Four newly isolated marked models admit complete unrestricted positive-input sets.

| Coefficients | Every positive input | Surviving Pell classes |
| --- | --- | --- |
| 1, 91, 40314 | 4, 5, 442, 102917759 | 16 |
| 1, 4891, 22010 | 7, 194, 528, 769196 | 8 |
| 2, 7, 14835 | 3, 264, 1059, 213149304 | 4 |
| 1, 21, 703 | 1, 8, 23464, 103040 | 4 |

[Unrestricted curve data](four-large-mark-curves.json) [Reproduce these curves](verify-large-mark-curves.mjs)
