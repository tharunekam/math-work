# Resolving the two admissible four-anchor shapes

The edge order on the four anchor sites is 01,02,03,12,13,23. A four-hue anchor has word 012323 and a five-hue anchor has word 012324. Either pattern alone admits collinear realizations. Inside a planar five-distance set with at least seven sites, every such anchor is noncollinear.

For the four-hue pattern, scale a collinear realization so the four abscissas are respectively 0,4,3,2. The equalities d03=d13 and d12=d23 force the two midpoints. The squared palette contains 1,4,9,16 and at most one other number q. For a new point (x,y), at most two axial anchors can be at the same distance from that point. At least two of its squared distances therefore lie among the four fixed values. Subtract these two equations to get x rational and then y² rational. Testing the four anchor equations leaves exactly these possibilities.

| x | y² | Required fifth squared length |
| --- | --- | --- |
| 1 | 0 | Any |
| −1 | 0 | 25 |
| 5 | 0 | 25 |
| 6 | 0 | 36 |
| 7/2 | 15/4 | 6 |

At q=25 the two nonfree axial sites have squared distance 36. At q=6 the two different signs above 7/2 would have squared distance 15. At q=36 there is just one nonfree site. Thus in every case at most two external sites are compatible with the same palette. The Lean argument enumerates all 625 four-distance signatures by the two affine equations for q, then proves the two-site bound for any finite set of candidates.

For word 012324, scale and orient the four abscissas to 0,2,t,1. The squared palette is exactly 1,4,t²,(t−1)²,(t−2)², all positive and distinct. Write a,b,d,e for the squared distances of a candidate to the centers at 0,1,2,t. For x its first coordinate and y its second coordinate, the two consistency polynomials and its squared height are

    F = a + d − 2b − 2 = 0
    G = e − a + t(a−b+1) − t² = 0
    H = 4a − (a−b+1)² = 4y².

Each of the 625 signatures substitutes one of the five known polynomials at each of a,b,d,e. The degrees of F and G are at most two and three. The exact gcd computation yields no signature for an arbitrary parameter. Every surviving irreducible factor either forces a zero or repeated palette value, or divides H. Only t=−3, −1/2, 2/3, 4/3, 5/2, 5 can support any additional site. Every such site has y=0, so the whole configuration is collinear. A finite collinear set with five distances has size at most six.

The independent JavaScript classifier eliminates coordinates using primitive polynomial remainders over the rationals. The Lean generator separately performs rational extended Euclid, emits explicit Bézout combinations for all 625 five-hue signatures and checks each product factor in the real field. Its argument does not require a primality-oracle assertion for the factors: the stock checker verifies their product and the explicit divisibility needed to contradict the palette or force zero height. The four-hue generator uses 368 affine determinations of q, 256 direct contradictions and one parameter-independent signature for the abscissa 1. The group has endpoints `CollinearFiveAnchor.no_vertical_extension`, `CollinearFourAnchor.coordinate_cases` and `CollinearFourAnchor.at_most_two_external`, under `Erdos132.TwelveSingleton`.

Consequently the four anchor distances distinguish any two sites in the ambient plane. A normalized four-coordinate hue signature can therefore be used to sort the six common exterior sites consistently across the two deletions. The separate existence assertion that a given low-distance physical core contains one of these anchor shapes continues to belong to the catalogue cover.
