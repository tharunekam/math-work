# All ordinary factor subsets in a bounded finite-43 history

This calculation uses the 46-step arithmetic relation in `RegisteredEndpoint.lean`. For a ceiling of 10,000,000, the maximum history length is 35. The first ceiling attaining it is 6,267,367. The result allows an edge to consume any subset of the current ordinary support.

A selected prime (p>43) determines its recipe uniquely by factoring (p+1). Remove the powers of 2 and 3. A square ordinary factor rules out the recipe because the registered ordinary support is a finite set. Each remaining factor is an earlier prime or an initial token at 13, 19, 31 or 43. The exponent of 3 is a cost, with a total budget of two.

A history can only consume an ordinary token once. Recursively expanding a prime's recipe therefore produces a tree whose children must use disjoint origins. An origin is an initial token or an added prime with no ordinary predecessor. Two different final trees are compatible precisely when their origin sets are disjoint and their joint 3-cost is at most two. Any shared internal label has an origin below it. Conversely disjoint trees can be replayed together in order of increasing prime. Unused initial tokens remain in the final support.

The dense sieve lists every prime and determines its complete predecessor tree, including mergers that consume multiple ordinary factors. The final dynamic program maximizes the sum of tree sizes over disjoint origin masks with the integer 3-budget. For a fixed mask and cost, a smaller tree gives no improvement. The program records the first ceiling at each new maximum and independently executes the maximizing word from the original initial support using exact integer arithmetic.

The maximum of 35 counts arithmetic steps. Some maximizing words cross the terminal inequality. The bound applies to stricter histories satisfying a price row, a cutoff or nonterminality at each prefix, since those are additional restrictions. Complete ordinary histories reaching zero fuel therefore have to include a prime larger than ten million.

Run `node all-subsets.cjs 10000000` to reproduce the full output, which includes all 35 concrete transitions, their scale, twice the support price and the terminal test at each step.
