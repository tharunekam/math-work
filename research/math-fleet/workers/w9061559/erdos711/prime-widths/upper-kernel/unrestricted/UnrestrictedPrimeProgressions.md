# A sharp unrestricted progression threshold for the primes through 59

Let $p$ range over the 17 primes at most 59. For each $p$, independently choose an arithmetic progression of integers with positive difference $p$ and at least $\lfloor H/p\rfloor$ terms. The progressions may lie anywhere in $\mathbb Z$.

**Finite theorem.** At $H=111$, every such family has representatives, one from each progression, that are pairwise distinct. At $H=110$ there is a family without distinct representatives. Consequently 111 is the least integer parameter guaranteeing a matching in this unrestricted model. The upper bound uses the exact finite computation below.

## Reduction to connected finite sets

Put $b_p=\lfloor111/p\rfloor$. Retaining any $b_p$ consecutive terms in each input progression suffices for the upper bound. By Hall's marriage theorem a counterexample would give $k$ distinct rows whose union $U$ has at most $k-1$ positions. Choose a deficient subfamily of minimum cardinality. Its row-intersection graph is connected. Otherwise its components have pairwise disjoint unions, and summing the component cardinalities would give a smaller deficient subfamily.

All $b_p$ are positive, and $b_{59}=1$ is the sole singleton length. Hence $k\ge2$ and at least one row is a nonsingleton. In a connected deficient family the singleton, if present, lies on some other row. Omitting the singleton does not disconnect the family of nonsingleton rows. Indeed, all rows that intersect this singleton also intersect each other at its unique point.

Let $p_1<\cdots<p_{17}$ be the prime list. The smallest prime of a $k$-row family is at most $p_{18-k}$, since only $k-1$ primes exceed this bound. In any deficient family each selected row also satisfies $b_p\le k-1$. Its smallest prime is a nonsingleton for $k\ge2$. The verifier therefore starts a search from the set $\{0,p,\ldots,(b_p-1)p\}$ for every nonsingleton prime satisfying both bounds.

## Exact search

For each $k$, the search stores a finite set $V$ of at most $k-1$ positions. It identifies sets that differ by a translation or reflection by subtracting the least position and choosing the lexicographically smaller orientation. Reflection preserves occurrence of a progression of positive difference $p$ by reversing its order.

For every state, the verifier tests all 17 labels independently. For every candidate start in $V$, it checks all $b_p$ positions in that progression. A state supporting at least $k$ distinct labels supplies a directly checkable violation. In particular, 59 is counted at every nonempty state. No singleton ever needs to enlarge the state.

To extend $V$, choose any prime $q$ with $2\le b_q\le k-1$, any current position $v\in V$, and any $0\le j<b_q$. Adjoin the whole progression of length $b_q$ starting at $v-jq$. This enumerates every translate of that row that meets $V$. Discard an extension whose union exceeds $k-1$. An extension adding no point has already had all its possible support tested. The seed does not restrict the labels permitted later, and the same label may be used in more than one tentative extension. A reported violation must still pass an independent check that its $k$ final labels are distinct.

To see completeness, translate the smallest actual row of a minimum deficient family onto its seed. Starting from that row, order the nonsingleton rows along a spanning tree of their intersection graph. Each next row meets the union built so far, so the extension rule includes exactly its translate. If the row is already contained, omitting that extension leaves the same union and preserves all later intersections. All these intermediate unions lie inside $U$ and pass the size bound. The final state supports all $k$ labels, including any singleton. Canonicalization preserves the extension and support rules, so processing each normalized state once is sufficient.

The search terminates. Every retained extension adds at least one new point. The depth is bounded by $k-1$, and each step has finitely many choices. Joining consecutive terms of each adjoined progression gives a connected graph on the positions with every edge of length at most 59. A simple path between the smallest and largest positions therefore has length at most $59(|V|-1)$. The verifier does not impose a common 111-position window.

## Lower witness and replay

At $H=110$, the following six independently translated rows occupy only the five positions $0,31,43,47,84$.

| Prime | Retained terms |
|---:|---|
| 37 | 47, 84 |
| 41 | 43, 84 |
| 43 | 0, 43 |
| 47 | 0, 47 |
| 53 | 31, 84 |
| 59 | 0 |

Every listed row has exactly $\lfloor110/p\rfloor$ terms. The remaining eleven rows may be chosen arbitrarily. This same counterexample satisfies the weaker length requirements at every smaller parameter. Monotonicity gives the upper result at every larger parameter.

Run the dependency-free verifier with Node.js, then compare the complete output to the saved receipt.

~~~sh
node unrestricted_min_ap_59.js > result.json
cmp result.json unrestricted-min-ap-59.json
~~~

For $H=111$ the receipt lists every cardinality from 0 through 17, the eligible seed primes, the number of distinct normalized states and the number of extensions before duplicate elimination. It also supplies the six-row negative control at 110. This is an executable exhaustive proof of a finite statement. The Lean kernel checks for the original interval specialization have their own receipts.
