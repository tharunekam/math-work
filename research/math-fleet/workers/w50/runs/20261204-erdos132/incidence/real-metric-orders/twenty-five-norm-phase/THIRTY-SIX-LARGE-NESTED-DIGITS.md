# All 36-extra triples with 24–28-site roots and middle size at most nine

The remaining fourteen root triples of this type have 39 sites and ordinary demand L=40. All their permitted nine-, ten-, and eleven-colour inside alternatives are excluded. Run `node thirty-six-nested-three-parent-quotas.mjs` and `node twenty-eight-one-deep-eleven-spectra.mjs`. In the table the counts are the global common-scale scalar partitions for K=9,10,11 respectively; a dash denotes a palette ruled out by the original root edge budget. Each nonempty entry has zero physical survivors.

|Root weights|K=9|K=10|K=11|
|---|---:|---:|---:|
|3,8,28|2369|2369|655|
|4,7,28|2909|2909|82|
|4,8,27|3306|3287|—|
|4,9,26|3580|426|—|
|5,6,28|3218|3218|7|
|5,7,27|3612|3489|—|
|5,8,26|4164|5|—|
|5,9,25|4487|—|—|
|6,6,27|3506|3382|—|
|6,7,26|3979|0|—|
|6,8,25|4477|—|—|
|6,9,24|620|—|—|
|7,7,25|4423|—|—|
|7,8,24|144|—|—|

At a least common inside scale, split all three parents there. If there is no deeper pair then every parent has all sites in distinct children. The size-22 distinct-digit nine-colour cutoff excludes the K=9 cases, and every K≥10 case in the table has a parent exceeding 25. If there is a deeper pair, the rare global diameter D must be in the deeper palette, as in the previous joint proofs. With k deep and c=K−k top colours, aggregate the exact inside-child masses across all three parents: paying the k−1 abundant deep colours and all c top colours uses the same common L=40. The numerical routine imports the fixed small physical palette rows.

Whenever c≤8, any repeated parent at that scale has at most fifteen children by the size-16 repeated-digit transfer. The only possible all-distinct parents of ≥17 sites in this table exceed g(8)=19 and therefore cannot be ordinary at this scale. The only case k≥2 where c>8 is K=11,k=2,c=9 at m=28. If its large parent had ≥16 children, it could have no more than three children containing the short of the two deep lengths: four congruent segments on sixteen occupied digits already require ten cross colours. On two available lengths a child has at most five sites; a five-site one is a regular pentagon, and a four-site child has at most five edges of the short length. Thus the large parent would contribute at most fifteen short edges. In these three triples the two small parents have at most 17 edges of any fixed length in total (the respective unit bounds at sizes 3,8 or 4,7 or 5,6). This cannot pay 40. This justifies the common at-most-fifteen-child grade for k≥2, including K=11.

At k=2, two four-site children supply disjoint D edges. Every child of at least three points then contains a short segment because a D triangle is incompatible with an outside D edge. Apply the usual four-, five- and six-mark support bounds. If the pentagonal ratio is ruled out by three D edges per four-site child then the four-site children are short-edge rhombi. Four rhombi in one parent already determine at least two distinct residue norms between them (four mutually equidistant planar points are impossible in characteristic five); each such bank requires six true colours. Thus this case is excluded up to c=11. The lower seven-colour bounds with two or three rhombi also apply. The general two-pin q² bound and the unrestricted 2q² two-center bound eliminate sparse low-cross budgets when the largest child is too large.

For K=10,k=1, a D triangle with no further D group leaves ≥24 child digits in the 26–28-site parent, but c=9 permits at most 21. Otherwise all repeated children are D-pairs. At 16–21 children the large parent has at least five marked pairs and four already force ten top colours on at least sixteen occupied children. At ≤15 children at least eleven D-pairs give a still larger lower bound. Hence k=1 is impossible at K=10.

For K=11,k=1 the large parent is always 28 sites; a D triangle alone would require 26 children and is impossible. Write e for its number of D-pairs. Then e≥3 because there are at most 25 child digits, and e≤7 since eight congruent marked pairs already force eleven cross colours. The remaining two small parents also split into singles and D-pairs at this scale. Their total D caps, including the large parent, are 9, 5, 3 for the three respective triples. The ten ordinary colours require forty occurrences each. If the total D count is D₀, the total remaining ordinary slack is cap−D₀. Thus a bank of mass W on *just the large parent* forces at least ceil((W−slack)/40) actual hues in that bank. The other parents' contributions cannot reduce this lower bound.

For e=3,4,5,6,7 the normalized inventory gives respectively 16,168,652,1569,3000 distinct labeled four-bank mass vectors across all weighted 28-site child layouts, including the four possible multiplicative orientations on norm classes. For each eligible assignment of D counts in the small parents, summing the four lower bounds already exceeds ten on every one of these vectors. Across the three root families there are 41, 10, 1 such allocations. No large-parent vector even needs the subsequent full-bank payment check. This supplies the last K=11 alternative.

Together with THIRTY-SIX-HEAVY-SHELLS.md, THIRTY-SIX-EIGHT-COLOUR-TWO-LARGE.md, THIRTY-SIX-NINE-COLOUR-THREE-PARENTS.md and the all-size singleton theorem, this accounts for every non-dense 36-extra case.