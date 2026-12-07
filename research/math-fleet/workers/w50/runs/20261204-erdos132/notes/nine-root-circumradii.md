# Two triangular nine-site cores

For catalogue 5521 the four squared lengths, in catalogue order and up to positive scaling, are [7,3,1,4]. For 5524 they are [3,7,4,1]. In each case the linear equations obtained by subtracting the squared-distance sums on opposite diagonals of a monochrome rhombus have rank three. In particular the selected rare short colour has normalized squared length 7 in both cores.

For any three anchors whose squared interpoint distances are A,B,C, the circumradius equation is R(2AB+2AC+2BC−A²−B²−C²)=ABC. Of the 84 triples at 5521, 72 violate this equation with R=7. Three have a circumcenter already in the root, since that site's three spokes have squared length 7. Two distinct circle centers cannot share three distinct sites, so no new site can be their center. For the remaining nine triples use the mixed Gram equation in finite/CircumcenterSpokes.lean to obtain the squared distance from their circumcenter to every root site. Each triangle then forces at least two positive squared distances outside the original four, contradicting a total palette of five. Thus an outside site has at most two spokes of squared length 7.

At 5524, 76 of 84 triples fail the same circumradius equation. Among the eight surviving triples, no set of four vertices has every one of its three-vertex subsets on the list. This rules out four spokes of squared length 7 without imposing any condition on the number of other distances.

The original nine-site multiplicities of squared length 7 are respectively 6 and 4. The two outside sites contribute at most 2+2 and 3+3 edges respectively. Their mutual edge adds at most one. Both totals are at most eleven whereas an eleven-site exceptional configuration would need the four short lengths to have frequency at least twelve.

The JSON records all circumradius residuals and every nonzero-denominator trilateration calculation. This route is independent of the enumeration of fifth-colour stars and uses only the two original nine-site rooted distance tables, the rhombus identity and planar Gram identities.
