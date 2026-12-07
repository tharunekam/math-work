# Four-component exclusions at projective populations 36 and 37

Three cases have an invariant large component A with three six-cycles. The through-71 proximity and reflection argument applies except when the right size of the 18-site source is 34 and b=1. Six isolated large sources can embed into the linked three-hexagon target. For each, test its local rotation and translations in its own neighborhood and all cross-embeddings into the triple. A remote rotation and translation require two embeddings with quotient trace ±1; two opposite translations require distinct embeddings with quotient trace ±2. None of the six passes either test in its allowed orientation. The other two rows, (18,35,0) and (19,36,1), have no such embedding.

In the four remaining cases A and B have distinct tags, and the last two components H,H′ are six-cycles. Normalize each individually invariant source and test common reflections in the range 3 through 4+2b. No fixed close pair of types A–B, A–H, B–H or H–H occurs. In particular if both hexagons are fixed, all components are isolated. A is too large for one hexagon and cannot fit in B with b exceptions. Its available marked neighborhood is then local to A with size below 2|A|.

Suppose the hexagons are exchanged. If A is not close to a hexagon, it is isolated. Its possible destinations outside its own neighborhood are a linked pair of hexagons, the single B, or B accompanied by both exchanged hexagons. No pair of hexagons or single B can absorb A. For the B–H–H′ cluster, enumerate the first near hexagon at B and reflect it to obtain its partner. Only four placements allow an approximate embedding of A, all in the first row below. Each allows the quotient-trace condition for opposite translations. None allows the simultaneous rotation/translation condition, including local alternatives.

If A is close to a hexagon, it is close to both. Test its marks into its own neighborhood plus the two nearby hexagons. No placement retains both marks. An isolated B also cannot receive A. If B is linked to the same cluster it has to be close to a hexagon, since a close A–B common reflection is excluded. Place B from the first exchanged neighbor, which suffices by symmetry, and require invariance under the same reflection as A. No disjoint placement remains.

| Projective population | A sites / right size | B sites / right size | b | Close A–B tests | Reflected pairs at A | Reflected pairs at B | Residual |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 36 | 16 / 30 | 8 / 16 | 1 | 1,560 | 214 | 65 | 0 |
| 36 | 16 / 31 | 8 / 16 | 0 | 448 | 62 | 18 | 0 |
| 37 | 17 / 32 | 8 / 16 | 1 | 1,660 | 230 | 65 | 0 |
| 37 | 24 / 44 | 1 / 4 | 1 | 972 | 302 | 29 | 0 |

Run `node verify-four-components-36-37.cjs` for the matrix screens and the complete counts. These are necessary-case exclusions for the original signed terminal comparison. Other component counts at these two populations require their own proofs.
