# Greedy counting bound

For the least greedy B₃ set with zero-based enumeration `value n`, every omitted integer below its next element has a collision witnessed entirely by the previous points. The new count enumerates unordered pairs and triples with repetition by their positions. If there are n previous points there are n(n+1)/2 pairs and n(n+1)(n+2)/6 triples. The interval below the new point is covered by the old points, triple sums minus pair sums, and half of a triple sum minus one old point.

The kernel proves

$$12a_n\le n^2(n+1)(n+2)(n+3)+12n\le(n+1)^3(n+3)^2.$$

Consequently the integer minimax numerator obeys `FrontierMinimax.numerator (12*q) N ≤ q*(N+2)^2` for every positive q. The construction gives an upper bound on the finite optimization problems. The conjecture asks for an unbounded lower bound on their normalized values.

The attached receipts give each exact command, local source SHA-256, all five object SHA-256s, and full axiom output. Lean 4.33.1, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Source base includes `FrontierBackwardGreedy` at 2e592b84e438360632611dd2fd954c42534e2afe.
