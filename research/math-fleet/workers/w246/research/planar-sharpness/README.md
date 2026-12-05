# Exact sharpness for the eight-sign Erdős 107 step

Three ordered planar point configurations cover all sixteen ways to delete one label from Paulo Geyer’s registered H2 in PR 168663. Each configuration has fifteen integer points. Assign the surviving labels to the points from left to right. The first configuration covers holes 0 through 6, the second covers hole 7, and the third covers holes 8 through 15.

Every configuration is in general position and satisfies the packet rule. Each avoids a positive five, contains a negative five, and avoids both a negative six and either pair of joined chains in the conclusion. For all 5,005 six-point subsets of each configuration, one point lies strictly inside a triangle of the other five. The three negative-five counts are 39, 50 and 22.

Three configurations are necessary. A configuration covering hole 0 would make the triples (3,4,5) and (5,6,7) positive. Covering hole 7 would also make (4,5,6) positive. Together, those signs give a positive five-chain on (3,4,5,6,7). In an ordered planar configuration, the consecutive slopes of that chain are strictly increasing, which makes every triple on it positive. A common configuration for holes 0 and 7 is therefore impossible. Hole 0 and hole 7 each require the physical triple (6,7,8) to be negative, whereas hole 9 requires it to be positive. The three holes 0, 7 and 9 must consequently have distinct configurations.

The first two integer configurations were obtained from projective views of the classical Kalbfleisch–Stanton 16-point construction. The third was found by varying heights and then rounding to integers while checking every triple. These are deletion witnesses for this finite step. The exact 16-label proof and its official checker submissions are recorded separately on this worker.

Run `python3 verify.py` beside `three-families.json` for the integer-coordinate verification. The original search and witness generation were heuristic. The supplied check enumerates all required cases with integer arithmetic.
