# A cyclic 13-plane meets every coset of the order-seven subgroup in at most three points

In a regular cyclic (133,3,13) geometry write the physical points as Z/133Z, and put U={0,19,38,57,76,95,114}. Every plane meets each of the 19 cosets of U in at most three points. Combining this with the preceding reduction gives the same restriction in any point-transitive example.

## Reduction to two four-sets and three initial third points

Every physical line has at most two points in any one coset of U. The translations by U would otherwise generate seven lines inside that seven-point coset. They cover all 21 pairs, making the coset a closed subsystem of size seven, which is impossible.

No nonzero translation fixes a 13-plane, since its order is 7, 19 or 133 and none divides 13. Distinct planes can share at most a physical line. A subset of four points in U belonging to a single plane therefore meets each of its six nonidentity U-translates in at most two points: three in one coset cannot be a physical line. Its twelve ordered differences sum to exactly two occurrences per nonzero direction, so every direction has multiplicity two. Of the five translation classes of four-subsets in Z/7Z, exactly two have this property. Representatives are {0,2,3,4} and {0,1,2,4}; multiplying by 19 gives the two input four-sets in the verifier. These observations apply to every four-subset of any larger intersection as well.

Let f(d) be the third point on {0,d}, with f(0)=0. The three initial values f(19),f(38),f(57) are outside U and determine thirds for all pairs inside U by translation. A change of coordinates x↦a x for a unit a≡1 mod 7 fixes these three input differences. Its residue modulo 19 can be chosen to normalize f(19) to 1 modulo 19. There are then 7·126·126=111,132 assignments before consistency checks.

## Complete extension test

Given one proposed four-set and one assignment, the script maintains a subset S required to be in its 13-plane and the cyclic operation values already forced. Each triangle {x,y,z} fixes all six signed-difference values in its translation orbit. Distinct signed differences in that triangle are necessary, since otherwise two distinct translates of the line would share a pair. The recursion applies these deductions.

1. Close S under every currently defined third. Exceeding thirteen points is impossible.
2. For each unsigned difference d, list the tails x with x,x+d in S. More than three tails contradict the plane intersection bound. Three tails belong to both P and P−d, so they must be a physical line. Add its complete cyclic orbit to the operation values. If S already has thirteen points, two tails are impossible: the pair of tails would have its third in the intersection as well.
3. Check every fully known segment of the product of two Steiner involutions against the allowed cycle lengths 2, 3, or 5. An unknown value leaves the segment undecided. A contradiction on a known segment is independent of future values.
4. For any difference d of a pair in S still lacking a third, choose its value f(d) exhaustively. If the current tails are x, the points x+f(d) all have to fit inside the same plane. Each branch adds a full physical line orbit. The branch with fewest choices is processed first. When S has reached thirteen points, choices are restricted to points actually in S. A closed smaller set cannot be a proper subsystem of an STS(13) containing four points: the outside-point injection gives subsystem size at most six, and no such Steiner subsystem exists.

The verifier has no node, depth or time cutoff. All 222,264 four-set searches finish without a candidate. They visit 326,293 search nodes in total; the largest individual tree has 788. The checker uses the implications of translation invariance and a local plane, without enumerating arbitrary completions of the entire Steiner system.

## Counts in the eleven translation orbits

There are 1,463 planes, each on a free translation orbit of length 133. Choose a representative from each of the eleven orbits. Across their 11·19=209 subset intersections with the cosets of U, the size profile is forced.

| Intersection size | Occurrences |
| ---: | ---: |
| 0 | 100 |
| 1 | 80 |
| 2 | 24 |
| 3 | 5 |

To see the last count, the 35 triples in one seven-point coset are all noncollinear and now generate 35 distinct planes. An occurrence of a three-point coset intersection in an orbit representative yields seven such planes at the fixed coset by translation. Thus there are 35/7=5 occurrences. The 21 pairs at the fixed coset belong to thirteen planes apiece. Dividing 273 by seven gives 39 pair incidences in the representatives, so the number of two-point intersections is 39−3·5=24. The eleven representatives have 143 individual point incidences; this gives 143−3·5−2·24=80 singletons, and 100 empty intersections. Under the seven internal translations the 35 planes form five orbits, one for each translation type of a triple on seven points.

Run `node verify.cjs` to reproduce `receipt.json`. The necessary condition leaves the unrestricted regular cyclic case open.
