# Thirty-five extras, three roots and children of size 24–27

All twelve root triples below are excluded. For each small root the two-pin constraint rules out equilateral triangles, as in THIRTY-FOUR-LARGE-NESTED-DIGITS.md. A nine-site triangle-free distance graph supplies at most 14 edges. The root has 38 points and every ordinary hue has multiplicity at least 39. Each ordinary hue occurs at least Q times in the large root, after deducting the triangle-free unit incidence bounds for the other two roots. Every listed large root also contains the global diameter D. If D were absent in a nine-colour case then its size would exceed g(8)=19. In a ten-colour case its own diameter has at most 19 edges: its endpoints are convex, use at most nine distances, number at most 19 by Altman's bound, and have at most that many diameter edges. The actual ordinary demand is Q≥23.

Use `node nine-hue-inner-quotas.mjs m Q Dcap U K`, then `node nested-cross-palette-quotas.mjs output.json 7`. The scalar counts, the counts after physical and marked-triangle restrictions, and the profiles of support at most seven sent to the final cross-bank tests are recorded below. The two principal counters inside the small-support grade are shared with the 34-extra replay. The last column specifies every remaining ordered-size multiset, up to permutation.

|small roots and large root|K|Q|Dcap|U|scalar|after marked cuts|small-support rows|terminal sizes|
|---|---:|---:|---:|---:|---:|---:|---:|---|
|3,8,27|9|25|70|108|444|75|36|—|
|3,8,27|10|25|31|69|468|102|60|—|
|4,7,27|9|26|66|104|341|54|19|—|
|4,7,27|10|26|27|65|356|70|34|—|
|4,8,26|9|23|47|85|503|112|67|—|
|4,8,26|10|23|8|46|410|49|34|—|
|4,9,25|9|21|30|68|566|177|124|5,5,5,5,5|
|5,6,27|9|27|64|102|263|44|11|—|
|5,6,27|10|27|25|63|277|59|26|—|
|5,7,26|9|25|44|82|303|48|13|—|
|5,7,26|10|25|5|43|156|2|1|—|
|5,8,25|9|22|26|64|441|103|59|5,5,5,5,5|
|5,9,24|9|20|10|48|437|108|88|4,5,5,5,5|
|6,6,26|9|25|43|81|303|48|13|—|
|6,6,26|10|25|4|42|116|0|0|—|
|6,7,25|9|23|24|62|344|64|25|5,5,5,5,5|
|6,8,24|9|20|7|45|361|51|41|4,5,5,5,5|
|7,7,24|9|21|6|44|262|20|15|4,5,5,5,5|

For the ≥8-support cases with two or more deep hues, the residual cuts using four short segments with at most seven cross hues, five with at most eight, or six with at most nine leave zero other cases. See CONGRUENT-SEGMENTS-AND-OCCUPIED-SUPPORT.md and its five-mark extension. With K=10, m≥26 and just one deep hue, each nontrivial group is a diameter pair or a single diameter triangle disjoint from no other diameter edge. In the pair case s≤15 forces at least eleven doubled digits. For s≥16, four doubled digits and ≥16 occupied children already require ten top hues, and if there are ≤3 doubled digits then the transversal of ≥23 sites requires at least ten. In the triangle case s=m−2≥24 gives the same transversal contradiction. The K=9 high-support cases are excluded by the same nine-hue arguments as in THIRTY-FOUR-LARGE-NESTED-DIGITS.md.

Each terminal family uses three deep and six cross hues. The five digits with weight at least four require three true colours per norm, hence lie on an affine line, with two three-hue banks. A regular pentagon in any five-site child would face at least eight other sites in one bank, contrary to the ≤6 three-radius pins theorem. Thus every five-site child has D. The deep D budget is E−2Q, at most six for (4,5,5,5,5), at most eight for (5,5,5,5,5). Hence at least one five-site child contains just one D edge. Its four ordinary sites after deleting an endpoint force the two ordinary squared distances into the stable triangle ratio 3 or the pentagonal ratio. The latter is incompatible with the one-D five-set. At ratio three the two ordinary D-free anchors force the shared D square to be 4 after normalization. The five-point physical rows on (1,3,4) are (7,2,1), (6,3,1), (6,2,2), (4,4,2), because a disjoint D edge excludes an odd D cycle. For any such row, middle-hue mass is at most 3+(Dmass−1). At five children this totals at most 15+(8−5)=18<Q. With four five-site children, plus the four-site child's middle mass at most 3, it totals at most 12+(6−4)+3=17<Q.

This settles this restricted 35-extra family in ordinary mathematics and deterministic finite computation.