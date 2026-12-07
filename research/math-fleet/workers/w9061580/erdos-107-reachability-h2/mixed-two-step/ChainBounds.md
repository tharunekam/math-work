# Independence of the two forbidden-chain hypotheses

Use the increasing labels 0 through 14. For either chain bound, there is a sign assignment satisfying every other hypothesis of the H2 reachability statement, including the fixed central packet, a negative five-chain and both endpoint separations, in which no negative five-chain terminus can reach a positive four-chain terminus. All three edge families may be used arbitrarily many times.

## Allow a positive five-chain

Give a triple `(i,j,k)` a negative sign exactly when `k ≤ 4` or it is `(6,8,9)` or `(7,8,9)`. The only negative five-chain is `(0,1,2,3,4)`. Its terminal pair `(3,4)` has no outgoing edge in any family. All triples ending at that pair are negative, so it cannot end a positive four-chain.

## Allow a negative six-chain

Give a triple `(i,j,k)` a positive sign exactly when `k ≤ 3` or it is `(6,7,8)` or `(6,7,9)`. The only positive four-chain is `(0,1,2,3)`. Its terminal pair `(2,3)` has no incoming edge in any family and cannot end a five-chain.

| Relaxed bound | Positive 4 | Negative 5 | Positive 5 | Negative 6 | Seed pairs | Goal pairs | Reachable seed–goal pairs |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Positive 5 | 1,237 | 1 | 2,381 | 0 | 1 | 45 | 0 |
| Negative 6 | 1 | 2,651 | 0 | 3,913 | 45 | 1 | 0 |

Run `node chain-bound-examples.mjs` to regenerate both 455-bit tables, check the central signs, every four-label packet, all chains and both endpoint separations, and take the full transitive closure of the three edge relations. The two endpoint-separation counterexamples are in [EndpointSeparations.md](EndpointSeparations.md). These four independent counterexamples pertain to the 15-label statement with its original central packet.
