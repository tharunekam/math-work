# A seven-direction star can force eight in cyclic planes

Suppose all physical planes of a putative 133-point geometry are cyclic. Let e={a,b,c} and let L be a line contained in the Pasch color T_c(e). At c the exterior planes P=span(a,L) and Q=span(b,L) have a distinguished four-point matching. It sends a to b and ap to bp for each of the three points p of L. Each of those points of L is also a fixed common direction. This gives the [seven-direction witness](three-cap-seven.md).

In the following finite classification a pointed table consists of an ordered physical line L and one of its exterior points in a copy of the cyclic STS(13). There are 40 tables up to isomorphism respecting these four labels. Sixteen are blank, and eight have each one of the three possible Pasch marks on L. The [reciprocal law](skew-line-six-planes.md) requires the two exterior points a,b to have the same mark, allowing 448 ordered table pairs. Exactly seven common directions, when stated below, means that the initial four switched directions cannot be enlarged in an actual all-cyclic geometry. A table counted as allowing either size passes the indicated local tests at both sizes.

| Table pair | Impossible | Exactly seven | Seven or eight | Forced eight |
|---|---:|---:|---:|---:|
| Both marked, common line low in both sources | 0 | 12 | 0 | 0 |
| Both marked, one low and one high | 0 | 48 | 24 | 0 |
| Both marked, high in both | 0 | 84 | 24 | 0 |
| Both blank, low in both | 118 | 42 | 0 | 36 |
| Both blank, one low and one high | 36 | 20 | 0 | 0 |
| Both blank, high in both | 2 | 2 | 0 | 0 |
| **Total** | **156** | **208** | **48** | **36** |

Here “low” means the common line belongs to one local Pasch and “high” means three. In particular, every compulsory eighth direction arises in a pair of blank frames with low common line on both sides. Any admissible blank pair with a high common line in at least one source has exactly seven common directions.

## Closure of the matching

Adjoin to the fixed matching every further forced pair of points. The [shared-line secant rule](shared-line-perspectivities.md) requires a fully represented row line to have a fully represented column line with the corresponding labels, and conversely. If two distinct determined row lines meet at a new point u and their corresponding column lines meet at a new point v, the two distinct planes they determine with c both contain u,v,c. Thus the matching has to include u→v. Each addition may expose further secants. A fully switched physical line would give a rooted mitre, impossible in the all-cyclic case.

The [checker](seven-direction-star.cjs) applies these rules to each of the 448 ordered pairs. When the matching stops at four switched points, it tries each of the 36 choices for a fifth one and repeats closure. The earlier six-match theorem rules out six switched points in an all-cyclic geometry. Among the 48 pairs admitting a fifth point optionally, 24 have one such extension and 24 have two. The 36 compulsory pairs have a fifth pair already forced by the original four. The conditions count admissible marked local pairs and impose no assertion that they extend to 133 points.

## An explicit eight-direction calibration on all six source planes

The [receipt](seven-direction-star.json) gives six cyclic tables on 51 points for which the extra physical line {0,40,46} is compulsory. Use labels 0,1,2 for e, 3,4,5 for L, and 6+3i+j for the product of i with 3+j. The six table indices are 27,6,37,17,11,13 in the reproducible ordering of the checker. The first three tables are based on e and the last three on L. The first three external points all have color 0 on e. The newly forced line adds the eighth shared direction at 0 for the two planes on 1,L and 2,L.

With that line included, the checker closes all 20,825 triples under the known products. Closures with at least five points give 769 different sets: 703 of size five, 48 of size six, 12 of size seven and the six given thirteen-point planes. Every such closure embeds individually in an actual cyclic STS(13). These sets pairwise share at most three points; when they share three there is no known noncollinearity among the common points. Thus the example meets both the intrinsic embedding test and these multiple-hull intersection tests even after the compulsory new line has been imposed.
