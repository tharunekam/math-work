# Verified subregions of the five remaining physical price cones

The complete-domain scope remains 76 of 81 symmetry classes and 142 of 150 original physical price cones. Four of the five remaining domains have new, independently replayed proof trees below. Each packet starts at its complete original signed polytope, reconstructs the actual vertex and facet data, and lists every remaining open pyramid. The separate (668,2) tree in the earlier frontier remains available.

| Local price masks | Closed terminal regions | Open terminal regions | Exact coefficient comparisons | Negative mixed terms | Midpoint splits |
| --- | ---: | ---: | ---: | ---: | ---: |
| 668:0 | 48 | 9 | 379261 | 1243 | 34 |
| 668:34 | 49 | 16 | 1157383 | 364 | 0 |
| 668:2050 | 25 | 11 | 193780 | 604 | 0 |
| 1248:272 | 101 | 6 | 1191120 | 2263 | 4 |

Across these four roots the certificates include 223 completely covered parameter regions, 2,921,544 exact comparison identities and 42 named open regions. The 290-ray large facet on root (668,34) is fully covered by fourteen subpyramids. For this facet the search chose an apex with a strictly cheaper half, which avoids retaining a sharp five-cycle in the prefix of every descendant. In the (1248,272) table six regions remain. Run `node replay-price-faces.mjs remaining-668-0`, `node replay-price-faces.mjs remaining-668-34`, `node replay-price-faces.mjs remaining-668-2050`, and `node replay-price-faces.mjs remaining-1248-272`. These are partial whole-domain certificates.
