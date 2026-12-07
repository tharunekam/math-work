# Three distinct positive sizes on every Vega support with at most thirteen occupied sites

Let a finite graph map into the sixteen-site Vega graph of index three. If at most thirteen of the fibers are occupied and their positive sizes take at most three values, the graph has a set of floor(n/2) vertices spanning at most n²/50 edges. Equivalently, on each such occupied support every real weighting with at most three distinct positive values has a genuine half of unordered energy at most 1/50. Empty fibers outside the occupied support are unrestricted.

The unrestricted-weight classification already covers 65,428 of the 65,536 labeled supports, including every support with at most eleven sites. Among the 108 residual labeled supports, 57 have twelve or thirteen sites. These 57 reduce by literal graph isomorphism to the following fourteen induced graphs. An isomorphism preserves every fiber size and transports the complete half vector without combining coordinates.

| Site mask | Occupied sites | Labeled copies in the residual census | Three-class partitions up to automorphisms | Supplementary certificates |
|---:|---:|---:|---:|---:|
| 22015 | 12 | 2 | 43,474 | 0 |
| 22526 | 12 | 4 | 43,766 | 22 |
| 22527 | 13 | 4 | 261,625 | 4 |
| 24542 | 12 | 6 | 43,474 | 85 |
| 24543 | 13 | 8 | 261,625 | 639 |
| 30207 | 13 | 2 | 131,356 | 7 |
| 30711 | 13 | 4 | 261,625 | 8 |
| 32731 | 13 | 6 | 131,356 | 188 |
| 54783 | 13 | 2 | 131,356 | 0 |
| 55294 | 13 | 4 | 132,345 | 0 |
| 56286 | 12 | 3 | 22,602 | 0 |
| 56287 | 13 | 4 | 135,484 | 3 |
| 57310 | 13 | 6 | 131,356 | 0 |
| 60923 | 13 | 2 | 135,484 | 0 |

The proof enumerates 2,962,354 unordered partitions of the representative site lists into three nonempty classes and checks 1,866,928 physical automorphism orbits. Equal class capacities include the cases with one or two positive values. On each three-dimensional cone the nonnegative classes obey the maximal independent-set inequalities up to the independence ratio 2/5. The complementary range follows from the weighted independent-set bound. The direct verifier reconstructs every ray and half, including children of polygon pulls and bisections. Its independent Burnside census checks the total per smallest class size.

For finite graphs the real half first gives a feasible fractional selector in the complete fiber blow-up. Pull it back through the homomorphism. Equal-and-opposite transfers between two fractional vertices give a concave edge-cost function on a closed interval. Choose an endpoint of no greater cost, iterate, and round down the last fractional vertex.

Run the following command from this directory to reproduce the fourteen independent verifications.

```sh
node verify-supported-three-size.mjs 22015 22526 22527 24542 24543 30207 30711 32731 54783 55294 56286 56287 57310 60923
```

The full sixteen-site three-value theorem permits three nonempty capacity classes over all sixteen sites. The present result additionally permits arbitrary empty sites outside a twelve- or thirteen-site support with three positive values on the occupied sites. The [earlier unrestricted census](../bispo-domains/Additional-Bispo-domains.md) covers all the other support types used in the argument.
