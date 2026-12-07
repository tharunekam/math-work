# All ordinary factor subsets in a bounded finite-43 history

This calculation uses the 46-step arithmetic relation in `RegisteredEndpoint.lean`. For a ceiling of 10,000,000, the maximum history length is 35. The first ceiling attaining it is 6,267,367. The result allows an edge to consume any subset of the current ordinary support.

A selected prime (p>43) determines its recipe uniquely by factoring (p+1). Remove the powers of 2 and 3. A square ordinary factor rules out the recipe because the registered ordinary support is a finite set. Each remaining factor is an earlier prime or an initial token at 13, 19, 31 or 43. The exponent of 3 is a cost, with a total budget of two.

A history can only consume an ordinary token once. Recursively expanding a prime's recipe therefore produces a tree whose children must use disjoint origins. An origin is an initial token or an added prime with no ordinary predecessor. Two different final trees are compatible precisely when their origin sets are disjoint and their joint 3-cost is at most two. Any shared internal label has an origin below it. Conversely disjoint trees can be replayed together in order of increasing prime. Unused initial tokens remain in the final support.

The dense sieve lists every prime and determines its complete predecessor tree, including mergers that consume multiple ordinary factors. The final dynamic program maximizes the sum of tree sizes over disjoint origin masks with the integer 3-budget. For a fixed mask and cost, a smaller tree gives no improvement. The program records the first ceiling at each new maximum and independently executes the maximizing word from the original initial support using exact integer arithmetic.

The maximum of 35 counts arithmetic steps. Some maximizing words cross the terminal inequality. The bound applies to stricter histories satisfying a price row, a cutoff or nonterminality at each prefix, since those are additional restrictions. Complete ordinary histories reaching zero fuel therefore have to include a prime larger than ten million.

Run `node all-subsets.cjs 10000000` to reproduce the full output, which includes all 35 concrete transitions, their scale, twice the support price and the terminal test at each step.

## Exact first prime for 46 steps

At ceiling 4,115,825,760 the maximum is 45. Increasing the ceiling by one makes the maximum 46. Thirty-six histories attain the new maximum, and nine of those stay strictly nonterminal at every prefix. This calculation includes edges that merge several ordinary factors.

The prime generator starts with the initial tokens and each zero-parent recipe. When a new prime becomes available, it is the largest ordinary predecessor in any newly enabled nonempty subset. Enumerating compatible subsets of earlier predecessors up to the product ceiling and trying each eligible power of two and three emits the children in this range. The children are strictly greater than every ordinary predecessor. Unique factorization gives at most one recipe per prime. Exact trial division tests the primality of each proposed child.

A second calculation selects the least remaining origin and either leaves it unused or assigns it to one terminal tree. Length ties are compared by the exact Euler product. A backtracking enumeration runs without coalescing any tree options and replays each maximizing word from the original registered state. The ratio D/(2K) grows by the factor (p+1)/p at each step.

There are 56,409 added prime labels at the sharp threshold. A separate verifier reconstructs the sets of all ancestors, checks every input prime by division, and enumerates 165,760 static subsets of the fixed catalogue. These give 697,396 candidates. The verifier supplies a proper divisor for every one of the 640,987 omitted candidates. The induction justifying completeness is on the numerical prime label.

Run `node sharp-full-depth.cjs 4115825761` and `node verify-closed.cjs 4115825761`. The ordered recipe table has SHA-256 `bdc8e4d06b4558de4c3457c9683a2f310805c270070768dd30ef3663c5c30355`. The receipt includes all maximizing prime words, the exact minimum Euler products on either side and a complete forward reconstruction of a minimizing path. Price and cutoff constraints belong to the original registered witness relation; the finite classification here concerns the arithmetic history relation.

All 36 extremal histories have the prefix 47, 61, 127, 151, 383. After this prefix the state is exactly the registered prime-383 witness at level 41, with no threes left, scale 2^46, and ordinary factors {13,43,47,61,127,151,383}. Every 41-step continuation from this state concatenates with the prefix. Thus the same least prime ceiling, 36 maximizing suffixes and nine fully nonterminal suffixes also hold for this registered child.

For the four registered level-41 children at 383, 191, 257 and 281, the maximum additional arithmetic depths at this ceiling are respectively 41, 34, 34 and 32. The numbers of maximizing words are 36, 12, 16 and 36. Each child uses its own exact ordinary support and scale and zero remaining threes. The calculation re-expands each recipe from that child and supplies an explicit maximizing word. All new labels must belong to the previously saturated global universe, since the initial five steps connect these states to the full finite-43 root. Reproduce this check with `node registered-four-children.cjs`.

The small reference enumerator visits every concrete arithmetic history from the original token set, in ascending prime order. It uses no origin mask or tree decomposition. At seven finite caps its maximum lengths and counts agree with the forest solver; at 10,000 it visits all 364,516 histories and finds four words of maximum length 17. Run `node enumerate-small.cjs` for these checks.
