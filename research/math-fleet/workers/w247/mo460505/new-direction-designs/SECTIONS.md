# Neither new direction design has a thirteen-direction Steiner section

For either of the [two constructed designs](CONSTRUCTION.md), no thirteen directions induce a Steiner triple system by their exact intersections with the 143 six-blocks. Each design is therefore excluded as a point pencil of a (133,3,13) geometry. A plane avoiding a chosen physical point would project to just such a section. Each of its points has a distinct direction from the center, and projecting its 26 lines gives the required 26 three-point intersections.

| Direction design | Ordered pair orbits | Nodes for cyclic template | Nodes for noncyclic template | Embeddings |
|---|---:|---:|---:|---:|
| Alternating group of order 12 | 365 | 1,170,576 | 639,954 | 0 |
| Klein group of order 4 | 1,095 | 3,510,752 | 1,917,186 | 0 |

A Steiner triple system on thirteen points has one of two isomorphism types. The verifier builds the cyclic one by translating {0,1,4} and {0,2,7} modulo 13. A four-triple Pasch exchange gives the second, and their respective Pasch counts 13 and 8 distinguish them. For each template it tries every orbit of possible ordered images of its first two points. It then assigns the point with the fewest remaining images. After assigning two template points, their specified third point must lie on the same physical six-block. All other template points must lie outside that six-block. The procedure enforces injectivity. Every embedding satisfies these restrictions at each prefix, so the enumeration loses none. Both positive controls recover their planted thirteen-point sections in pairwise-balanced test inputs. See [the numerical receipt](section-receipt.json) and run `node sections.mjs`.
