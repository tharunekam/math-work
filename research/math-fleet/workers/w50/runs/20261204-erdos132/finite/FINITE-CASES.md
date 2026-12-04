# Multiplicities for 11, 12, 13 and 14 planar points

For each of these four cardinalities, at least two positive distances occur between at most as many unordered pairs as there are points. The proof below uses published planar classifications. Its scope is the first question of Erdős 132 at the four indicated cardinalities. The unrestricted assertion and the limiting assertion remain open here. This note makes no priority claim.

## Classification inputs

- Erdős and Fishburn, *Maximum planar sets that determine k distances*, Discrete Math. 160 (1996), Theorem 1: maximum sizes for exactly 1 to 5 distances are respectively 3, 5, 7, 9 and 12 (the 1-distance value is stated in their introduction). https://doi.org/10.1016/0012-365X(95)00153-N
- Xianglin Wei, *Classification of Eleven-Point Five-Distance Sets in the Plane*, Ars Combin. 102 (2011), pp. 505–515, Theorem 1 and Figure 1(a), p. 506. Every 11-point 5-distance set is similar to a regular 11-gon or to an 11-point subset of the 12-point triangular-lattice model drawn in that figure. Page 505 records the uniqueness of the 12-point model previously shown by Shinohara, *Uniqueness of maximum planar five-distance sets*, Theorem 1.2(b), https://doi.org/10.1016/j.disc.2007.08.028 . Wei's full text: https://combinatorialpress.com/article/ars/Volume%20102/volume-102-paper-45.pdf#page=2
- Ferenc Szöllősi and Patric R. J. Östergård, *Constructions of maximum few-distance sets in Euclidean spaces*, Electron. J. Combin. 27(1), 2020, Theorem 16. The 6-distance maximum is 13. Up to similarity its three models are the regular 13-gon, regular 12-gon plus center, and regular hexagram plus center. https://doi.org/10.37236/8565
- Hopf–Pannwitz's planar diameter theorem states that the diameter of an n-point set occurs at most n times. For the even cases below one can instead call the singleton length exceptional; its identity as the diameter is unnecessary.

## Counting and endpoint deletion

Write D for the number of realized lengths and n for the number of points. If at most one length occurs on at most n pairs, then

    n(n-1)/2 >= 1 + (D-1)(n+1).

This holds even if every length occurs more than n times. In particular D <= floor(n/2). For n=2m and D=m the right hand side equals n(n-1)/2. Thus the multiplicities are exactly one occurrence of an exceptional length and n+1 occurrences of each of the other m-1 lengths. Deleting either endpoint of the unique exceptional pair removes this length and at most n-1 pairs in total. All other lengths survive, and none has more than n+1 occurrences after deletion.

Two regular k-gons that share at least three vertices are identical as vertex sets. Three shared vertices determine their common circumcircle. Starting at any shared vertex, the vertices of an inscribed regular k-gon are exactly its orbit under rotation about that circle's center through 2π/k.

## The triangular models and counts

Use the unit triangular basis, in which squared length is Q(x,y)=x²+xy+y². Coordinates for Wei's 12-point model U are the integer points x,y>=0, x+y<=4, except (0,0), (4,0), (0,4). Reflecting vertically if needed, its rows have lengths 2,3,4,3, as in Wei's Figure 1(a). The 13-point regular hexagram H and center consist of the origin and the two six-point shells Q=1 and Q=3. The outer shell is rotated by 30 degrees and has radius √3; its two equilateral triangles intersect at the six inner-shell points. The exhaustive unordered-pair spectra are recorded below. An entry gives the number of unordered pairs, indexed by squared length.

| Model | Q=1 | Q=3 | Q=4 | Q=7 | Q=9 | Q=12 |
|---|---:|---:|---:|---:|---:|---:|
| U | 24 | 15 | 12 | 12 | 3 | 0 |
| U with one vertex deleted (3 choices) | 18 | 12 | 10 | 12 | 3 | 0 |
| U with one vertex deleted (3 choices) | 20 | 12 | 10 | 10 | 3 | 0 |
| U with one vertex deleted (6 choices) | 21 | 13 | 10 | 9 | 2 | 0 |
| H | 24 | 18 | 15 | 12 | 6 | 3 |

The companion script computes every entry by enumeration in the listed integer coordinates. A regular odd k-gon has (k-1)/2 lengths, each of multiplicity k. With circumradius one, the regular 12-gon has step-j chord multiplicities 12 for j=1,…,5 and 6 for j=6. The 12 new spokes have the same length as a step-two chord, because its central angle is 60 degrees; strict increase of chord length in the step excludes other collisions. Thus its six multiplicities after adding the center are 12,24,12,12,12,6.

## Four cardinalities

**Eleven.** A hypothetical counterexample has at most five lengths by counting and at least five by the four-distance maximum. Wei's classification applies. A regular 11-gon has five rare lengths. In any single-vertex deletion of U, the squared lengths 4 and 9 have respectively 10 and 2 or 3 pairs. Each is rare.

**Twelve.** Counting permits at most six lengths; the four-distance maximum rules out four or fewer. The unique five-distance model U has three rare lengths with multiplicities 12,12,3. With six lengths the exceptional-pair deletion leaves an 11-point five-distance set on each side, every multiplicity at most 13. None can be a single-vertex deletion of U, since such a deletion has at least 18 unit pairs. Both are therefore regular 11-gons. They share ten vertices, and so coincide, contradicting deletion of different endpoints.

**Thirteen.** Counting permits at most six lengths. The five-distance maximum forces exactly six. The regular 13-gon has six rare lengths. The regular 12-gon and center have five, and H has three, with multiplicities 12,6,3. Theorem 16 exhausts the cases.

**Fourteen.** Counting permits at most seven lengths. The six-distance maximum forces exactly seven. The exceptional-pair deletion leaves two 13-point six-distance sets with every multiplicity at most 15. Both nonregular models in Theorem 16 contain 24 equal pairs. Thus both deletions are regular 13-gons sharing twelve vertices, again impossible.

The classification hypotheses here are published mathematical results. This is a conventional proof using them and a reproducible certificate for the explicit multiplicities. The planar classification theorems and this proof are not asserted to have been checked by Lean. The first undecided cardinality in this analysis is 15. A possible 15-point counterexample would have exactly seven distances, since g(6)=13 and counting excludes eight or more.
