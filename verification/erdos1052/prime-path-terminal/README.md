# Prime paths for every exponent at least two

For a positive integer L put X = 2^L. Start at 2X−1, allow every even edge multiplier m ≥ 2, and send each vertex v to mv−1. The Euler product W is the product of (v+1)/v over all visited vertices, including the endpoints. A list with one vertex has no edges.

The complete list of prime paths satisfying W = (X+1)X^(q−1)/(X^q+1) for an integer q ≥ 2 is as follows.

| L | q | Multipliers | Vertices | W |
|---:|---:|---|---|---:|
| 1 | 3 | empty | 3 | 4/3 |
| 1 | 4 | 6 | 3, 17 | 24/17 |
| 1 | 5 | 4 | 3, 11 | 16/11 |
| 1 | 7 | 4, 4 | 3, 11, 43 | 64/43 |
| 1 | 8 | 4, 4, 6 | 3, 11, 43, 257 | 384/257 |
| 2 | 3 | 2 | 7, 13 | 16/13 |

[All parameter pairs](../../../lemmas/PrimePathEvenClassification.lean) · [Uniqueness](../../../lemmas/PrimePathAllExponentUniqueness.lean) · [Two even vertex lists](../../../lemmas/PrimePathEvenWords.lean) · [Earlier four odd witnesses](../../../lemmas/PrimePathClassification.lean)

## Why the endpoint determines the product

Write v for the endpoint, T for the product of the edge multipliers and p for the start. Each next vertex satisfies next+1 = m times the preceding vertex. Cancellation leaves W = (p+1)T/v, also for an empty multiplier list. In the present problem exact equality is equivalent to

```
v (X+1) X^(q−2) = 2 T (X^q+1).
```

For odd q ≥ 3, A = (X^q+1)/(X+1) is an odd integer greater than one. The equality forces A to divide v since A is coprime to every power of two. If v is prime then v=A and 2T=X^(q−2). Every edge multiplier is consequently a power of two. For a successor w, the odd part of (w+1) recovers its predecessor. The Lean proof uses the existing unary recovery theorem to show that the entire ordered word is forced. It permits any length and arbitrary even multipliers in the input. Different `Step` records may encode the same multiplier.

The candidate has an explicit construction. Start with L−1 edges of factor two. For each further increment of q by two, append one edge of factor 2X followed by L−1 edges of factor two. Each block sends an endpoint v to X²v−X+1 and multiplies T by X². This candidate always satisfies the rational identity. A prime realization exists exactly when all vertices on the candidate are prime. For example, X=2 and q=11 produces 3, 11, 43, 171, 683. Its terminal vertex is prime and its interior contains 171=3²·19. [Construction](../../../lemmas/PrimePathCanonicalWord.lean) · [Necessary and sufficient primality test](../../../lemmas/PrimePathCanonicalCriterion.lean)

For even q, X^q+1 is coprime to X and to X+1. Indeed, X ≡ −1 modulo X+1, so X^q+1 ≡ 2 modulo the odd number X+1. Thus X^q+1 divides v. A prime terminal vertex forces v=X^q+1 and 2T=(X+1)X^(q−2). At q=2 the right side is odd, excluding every scale. [Even endpoint theorem](../../../lemmas/PrimePathEvenEndpoint.lean)

For q ≥ 3 the earlier forbidden-vertex bound eliminates every L ≥ 3. Its small-scale inequalities exclude q ≥ 9 at X=2 and q ≥ 5 at X=4. At X=2 and q=6 the endpoint would be 65. At X=4 and q=4 the endpoint would be 257 and T would be 40. The last multiplier would divide both 258 and 40, whose gcd is two, forcing the composite predecessor 129. In either even realization in the table, the last multiplier divides a gcd of six. Factor two would require the composite predecessor 9 or 129, so the last factor is six. The remaining prefix is uniquely determined. On the scale L=2^t q^j with t>0, the only realization for q ≥ 2 is (t,j,q)=(1,0,3).

## Verification and attribution

Use the stock 4.33.1 release, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, with `lean` and `leanchecker` on PATH. From the repository root, run these commands.

```sh
python3 verification/erdos1052/prime-path-terminal/replay.py /tmp/prime-path-terminal-kernel.json
python3 verification/erdos1052/prime-path-terminal/finite-replay.py
```

The first command calls the existing stock verification driver on the original module boundaries, treats warnings as errors, replays each new module and checks the axioms of every public theorem. The second enumerates every prime path ending at or below 32,767 for 14 starting scales, compares its exact product with 31 target ratios, and independently checks 272 odd candidate constructions. Its finite limits apply only to the independent computational test.

This extends [the earlier four-case odd classification](../prime-path-classification.md) and [its structural derivation and credits](../prime-path-terminal-uniqueness.md). W154 previously supplied the one-path cancellation and binary reconstruction in the component model. The earlier odd-classification replay also recorded the extra examples at q=4 and q=8. The new even result proves completeness and uniqueness for every even q ≥ 2. These are abstract prime-path theorems on the Erdős 1052 working branch. The registered uniform Cunningham-chain bound and the finiteness of unitary perfect numbers require further mathematical arguments.
