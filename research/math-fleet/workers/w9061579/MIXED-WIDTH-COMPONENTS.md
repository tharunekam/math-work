# Complete classification of branching for decimal appends of up to twelve digits

Let S be the positive terms of A087597. For an integer H≥1, join A to B whenever both belong to S and B begins with the decimal representation of A followed by 1 through H further digits. Components are taken in the underlying undirected graph.

**Result for H=12.** Exactly five components have three or more vertices. Their sizes are 17, 14, 6, 3 and 3. Together they contain 43 vertices and 44 edges. Across the entire graph there are exactly nine directed paths with two edges. All other components consist of a single vertex or a single edge. This classification at H=12 does not require the complete list of width-11 or width-12 pairs at unbounded height.

| Maximum width H | Sizes of components with at least 3 vertices | Edges in these components | Directed two-edge paths |
| ---: | --- | ---: | ---: |
| 1 | 3, 3 | 4 | 2 |
| 2 | 4, 3 | 7 | 2 |
| 3 | 5, 3 | 8 | 4 |
| 4 | 7, 3 | 11 | 5 |
| 5 | 8, 3, 3 | 15 | 5 |
| 6 | 8, 7, 4 | 20 | 5 |
| 7 | 11, 9, 5, 3 | 28 | 5 |
| 8 | 12, 10, 5, 3 | 30 | 6 |
| 9 | 14, 10, 5, 3 | 33 | 6 |
| 10 | 16, 11, 5, 3 | 36 | 6 |
| 11 | 17, 11, 6, 3 | 38 | 8 |
| 12 | 17, 14, 6, 3, 3 | 44 | 9 |

## Why the finite census suffices

Put M=10^23. Every connected set of three distinct vertices contains a directed two-edge path, two edges with the same parent, or two edges with the same child. Such a set always meets [the preceding exhaustive census below M](even-widths/ARCHIVE-EXTENSIONS.md) when H≤12:

* If either edge has even width h, its parent is less than (49/32)10^h by the sharp even-interval criterion.
* If both widths are odd, they are at most 11. A directed two-edge path yields an even-width extension of at most 22 digits, whose parent is less than (49/32)10^22.
* Distinct parents of a common child have different widths. For two odd widths their difference is a positive even number at most 10. The longer parent extends the shorter one by this even number of digits.
* If a common parent has two children of the same width h, consecutive triangles in that interval have gap greater than the square root of twice its lower endpoint. This forces the parent to be less than 10^h/2. For two different odd widths u<v, [the square-gap comparison](DECIMAL-PREFIX-SPACING.md) instead bounds the parent by (10^v/8)(4+1/(2·10^u))² <2.051·10^11.

The archive contains 146 positive terms and zero. Positive parents inside the archive can have a child beyond it only if the interval [10^h A,10^h(A+1)) contains a triangular integer at least M. Enumerating the index endpoints with integer square roots gives **seven** such triangles for 1≤h≤12. One has width 11, and six have width 12. In each case the decimal difference lies strictly between successive triangular numbers. The [JSON receipt](mixed-widths.json) contains the seven parent and child values, child indices, difference values, lower output indices and both bracketing triangles. Thus there is no edge crossing the census boundary. No smaller parent outside the census can point into it. Every component of size at least three consequently lies wholly inside the finite archive.

We checked the 146 terms by evaluating both triangular identities from the original W125 indices. W125's consecutive numerical sweeps establish exhaustion of the archive. The checked membership file alone certifies its entries and their distinctness.

## The five components at H=12

* **17 vertices**, with least member 3. 3, 36, 333336, 3136260, 3373503, 3454506, 3927003, 30345945, 33345861, 33484836, 35124771, 385350441, 3224647278, 3359745378, 33318517011, 39063618828, 399808891791.
* **14 vertices**, with least member 1. 1, 10, 105, 171, 16836, 18336, 105111, 114003, 14319276, 1087061878, 11402689605, 1264725045100, 1567346633271, 1767398345565.
* **6 vertices**, with least member 6. 6, 66, 666, 6175855, 65648611, 66648736714878.
* **3 vertices**, with least member 55. 55, 55278, 557362578.
* **3 vertices**, with least member 78. 78, 7812187503, 78494316684805.

The archive also contains the isolated pairs 21→21803106 and 45→452388160 at H=12. Additional isolated pairs may occur outside the archive. Those pairs cannot extend or join any of the five listed components.

**Independent control for the widest odd composition.** A separate computation examined all 138 possible archived parents for two successive width-11 steps, using the even width-22 endpoint bound. Of 804,987 triangular first children, only 399808891791 (parent 3) and 66648736714878 (parent 666) qualify. Neither has a triangular width-11 child.

Run `node mixed-widths.js` in this directory. The source uses the [W125 index pairs](even-widths/w125-index-pairs.json). The lists of components, internal edges and the bracketing calculations concern ordinary integers. The canonical infinitude statement remains open.