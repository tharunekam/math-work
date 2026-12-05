# How the five internal difference classes of an 11-cycle can be assigned

Assume a Steiner triple system on 133 points with 13-point triangle hulls and an automorphism g of order eleven. It has a unique fixed point c and twelve orbits of length eleven. Each moved orbit is a cap and meets any plane in at most four points, by PRIME_ORBITS.md.

For two moved orbits A,B let m(A,B) count g-orbits of lines with two points from A and one from B. For every A,
```
sum over B distinct from A of m(A,B) = 5.
```
Indeed each of the five unordered cyclic difference classes of A gives eleven pairs and one orbit of third points. Their third points cannot be c, since its eleven translates would use two different root lines through the same orbit point. They cannot belong to A, since A is a cap.

For the unordered pair A,B, the only possibilities for (m(A,B),m(B,A)), up to exchange, are (0,0), (0,1), (0,2), (1,1), and (1,2). If A and B are paired by the lines through c, (1,2) is excluded as well. In particular every moved orbit sends its five within-orbit pair classes to at least three other orbits. A pair of orbits carrying three mixed classes must be outside the root matching and must split them two to one. These restrictions still allow the scalar row sums. For example, in a cyclic arrangement of twelve orbit labels one may assign one class from label i to each of i+1 through i+5 and pair i with i+6. This example only satisfies the numerical constraints.

## Exhaustion of the two-orbit incidence patterns

Identify each orbit with residues mod eleven, with g adding one in each. A template (a,d,t) consists of the eleven triples with endpoints m−d and m+d in color a and third point m+t in the opposite color. Its parameter d ranges from 1 through 5 and each color uses each d at most once. In the cross differences oriented from A to B, a template of color zero uses t−d and t+d. The opposite color uses their negatives. The template differences must be disjoint, so at most five templates occur. Independent choices of origins, an overall nonzero multiplier, and exchange of colors preserve the pattern. Any nonempty family can place one of its templates at (0,1,0). For each family, try the choice of anchor, multiplier and color exchange when computing its least representative. The exhaustive counts for one through five templates are respectively 1, 20, 179, 606, and 414.

For each family, take all its translated triples. These are exactly the lines entirely within the union of A and B. For mate orbits add c and its eleven lines, trying every possible relative shift. In that case a plane containing c has at most three members of A and of B. Indeed, the incident lines through c form a six-direction block. Two distinct translates of its block have at most one common direction and the eleven directions from A form one orbit. Counting their differences gives k(k−1)≤10. The translates are distinct because a six-set of directions cannot be invariant under the free eleven-cycle on directions.

Every noncollinear seed triple generates a plane. Adjoin the third member of a known line whenever two of its points are forced in that plane. Whenever two forced sections contain the same noncollinear triple, they belong to the same plane, so merge them and continue. For each section S, apply the cap bounds and also the following condition to all its subsets T with at least seven points. For k=|T| the number of lines in the candidate plane disjoint from T is 26−6k+binom(k,2)−n₃, where n₃ is the number of lines contained in T. This follows by counting all lines, incidences and pairs in the STS(13). The expression must be nonnegative. Taking T of size seven removes the last apparent pattern with multiplicities (1,3).

The numbers of representative families passing all these necessary checks for unrestricted pairs are 1 for (0,1), 7 for (0,2), 11 for (1,1), and 5 for (1,2). For a mate pair, allowing any relative shift of the root matching, the numbers are respectively 1, 3, 2, and 0. The empty family is unconstrained in both cases. No passing test asserts that a pattern extends to a geometry.

Reproduce the counts with `c++ -O2 -std=c++17 check_sections.cpp -o /tmp/c11-sections` and `python3 orbit_families.py | /tmp/c11-sections`.

## Plane-orbit moments

For any single moved orbit A there are 133 plane orbits (11 planes each). Write t for the number of plane orbits whose members meet A in four points. In order of intersection sizes 0 through 4, their exact numbers are
```
40+t,   58−4t,   20+6t,   15−4t,   t           (0≤t≤3).
```
Count points, pairs and triples of A over planes. Each point is on 143 planes, each pair is on 13 planes, and each triple of the cap is noncollinear and hence on precisely one plane. After dividing by eleven, the first three binomial moments are 143, 65 and 15.

Now take a pair of mate orbits and project to the eleven directions at c that they cover. The local direction design has blocks of size six, with exactly one block through any pair. At most one block orbit has three directions among this fixed orbit of eleven: three directions use three of the five available undirected difference classes. Write q∈{0,1} for its number and r=m(A,B)+m(B,A). The numbers of root block orbits meeting the eleven directions in j=0,1,2,3 points are 5−q, 3+3q, 5−3q, q. These follow by counting the 13 blocks at a direction and the 55 pairs of directions. Each mixed line projects to three directions in a single root block; hence r≤2q. Geometrically, c and the six endpoints over any three directions form seven points containing their three root lines, and a seven-set in an STS(13) has at most five internal lines.

For each of the 120 plane orbits missing c, write k for the number of its points in A∪B and e for its number of lines wholly in A∪B. Then
```
sum k=260,       sum binom(k,2)=240,       sum binom(k,3)=120−8q+12r,
sum e=12r,      sum e(k−3)=16r.
```
For the first two identities, each point belongs to 130 external planes, every pair in different directions belongs to 12 external planes, and each pair in the same direction belongs to none. For the third, there are 120 signed triple classes on three different directions. A signed triple generates a single external plane unless its three directions are in a root block. The 8q classes inside root blocks contribute zero there, except for the r line classes, which each lie in twelve external planes. Finally each mixed line is in twelve external planes. Pair it with each of the nineteen points in A∪B outside it. Exactly three of the nineteen are in its root plane, which contains all six endpoints over its uniquely determined triple of directions. Each of the other sixteen points gives a unique external plane through the line.

## No external plane takes eight directions from the pair

A plane missing c takes at most one point from each mate line. Its projected points among the eleven directions thus carry two signs. The separate cap bounds give k≤8. In fact k≤7, with k≤6 whenever r=0. If r=0 the whole section is a cap in an STS(13). A seven-point cap would require all its 21 pairs to be completed by the other six points, each of which can match at most three pairs. For k=8 this already leaves only r=1 or 2 and q=1.

Here is a short exhaustive check for the other cases. A three-direction intersection of a root block must have three distinct cyclic difference classes by uniqueness of the direction block through each pair. Up to changing the origin and generator its three labels are {0,1,3}. There are six nonmonochromatic signed triples over these directions. The mixed line templates consist of one of these, or two sharing at most one point. For each choice enumerate all signed sections of size eight with at most four points of either sign, no repeated direction, and intersections of size at most three with their translates. This leaves 300 signed sections up to translation before specifying the lines. Any three-point intersection with a translate must itself be a mixed line. The section must also be closed under mixed lines. If it contains all three directions of a translated root template, their signed points form one of its mixed lines: the external plane and that root plane have three common points, which must be collinear. Finally, if e lines are contained in the section, the remaining binom(k,2)−3e pairs use at most (13−k) floor(k/2) pairs with third point outside it. No section of size eight passes. Run `python3 projection_sections.py` to reproduce the exhaustion. Some signed sections of size seven pass these necessary conditions.
