# Extremal ordinary cores admit full-star extensions at orders thirteen through seventeen

Every representative of every maximum-size ordinary tetrahedron-free family on 13, 14, 15, 16 and 17 old vertices admits a two-colouring of its pairs without a monochromatic ordinary triple. Consequently each extremal ordinary core at these ranks extends to an extremal marked full star. The same colouring existence test also succeeds for the complete next-to-maximum E274/15 family.

| Old order | Old edges | Ordinary isomorphism types | New order | Marked codegree | New edges |
|---|---|---|---|---|---|
| 13 | 174 | 138 | 15 | 13 | 265 |
| 14 | 220 | 286 | 16 | 14 | 325 |
| 15 | 274 | 280 | 17 | 15 | 394 |
| 15 | 275 | 8 | 17 | 15 | 395 |
| 16 | 335 | 958 | 18 | 16 | 471 |
| 17 | 405 | 2028 | 19 | 17 | 558 |

Each row of `colours-E.txt` corresponds in order to the ordinary catalogue of E triples. Bits of each colouring index the old pairs lexicographically. The ordinary words index old triples lexicographically. Compressed binary sources are packed little-endian within each byte, with 70 bytes per E335 row and 85 bytes per E405 row.

Using a local Git database containing the source objects, run `node verify.js /path/to/math-work`. The verifier reconstructs every lifted hypergraph with the distinguished pair at {0,1}, counts all edges and codegrees and directly checks every four-vertex set for an ordinary tetrahedron. For a reproducible search use `--regenerate` to recover all supplied colourings before checking them.

The sharp upper at each extremal tier is M(n)+choose(n,2)+n, where M(n) is the independently established ordinary maximum. Every old pair admits at most one root-edge in any safe full star. The marked counting/realization equivalence was checked on actual Mathlib 4.37.0-rc2 in W67 commit 4a241038627dfabe4b0d835c2e9e1045676ef089. Order 17 ordinary extremality and its 2028-case catalogue use the existing ordinary-seventeen and seventeen/extremal-arcs finite packets. These computations concern finite orders.
