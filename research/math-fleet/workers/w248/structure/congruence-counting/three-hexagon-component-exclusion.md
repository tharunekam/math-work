# A fixed large component and three six-cycles

In the reflected component inventory at projective populations 34 and 35, each four-component row consists of a large component A and three six-cycles. Their right closed neighborhoods have cardinalities n,12,12,12. The possibilities (|A|,n,b) are (16,30,1), (16,31,0), and (17,32,1), where b is the total exterior allowance. In each case n+b<2|A| and |A|>12+b. The reflection fixes A and permutes the hexagons by an involution.

Join two components when their mutual Cayley distance is at most 4+2b. The proximity bound for the image of a connected source, from the marked component argument, confines its intersections with the right neighborhoods to one connected part of this proximity graph. Closed right neighborhoods of different source components are disjoint. Use the integral lift and entry-difference gcd test of the existing reflected chart, which includes every congruence placement for the levels under consideration.

If A is isolated, its marked image cannot be absorbed by one hexagon. For a connected pair of hexagons enumerate their relative translations at distances from 3 through 4+2b. None of the pairs absorbs A with b exceptions. If all three hexagons are connected, they cannot all be fixed individually, since the fixed-pair test rejects every close fixed pair. The unique fixed hexagon lies next to both members of the exchanged pair by reflection symmetry and connectivity. Normalize the fixed hexagon and reflect its near neighbor. None of these triples absorbs A either. The marked images must therefore stay local to A, which violates the established single-component bound.

If A has a close hexagon, the pair cannot both be fixed under the same reflection. Hence the reflection exchanges this near hexagon with another one and fixes the third. When the third hexagon is remote, its own neighborhood cannot absorb the large source. Test both marked types on A against the union of its own neighborhood and the two exchanged neighborhoods. No placement passes. Otherwise the fixed hexagon must be close to an exchanged one, as it cannot be close to A. Enumerate it starting from that neighbor, impose the common reflection and test the whole support.

| Large size | Right size | Allowance | Near hexagon pairs | Connected invariant triples | Near large–hexagon placements | Exchanged pairs by the large component | Possible fixed fourth |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 16 | 30 | 1 | 108 | 162 | 432 | 214 | 0 |
| 16 | 31 | 0 | 30 | 45 | 124 | 62 | 0 |
| 17 | 32 | 1 | 108 | 162 | 460 | 230 | 0 |

Every fixed-pair, near-fixed, both-mark and pair/triple-embedding count used above is zero. The largest trace is 98 and the largest tested image entry is 113. Run `node reflected-four-components.cjs` in this directory to regenerate the exact three rows.
