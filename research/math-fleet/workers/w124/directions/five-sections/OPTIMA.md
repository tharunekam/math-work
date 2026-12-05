# Exact maxima across all local plane choices for six fixed direction packings

Keep the indicated direction packing, but allow every rooted 13-point block to choose any compatible Steiner triple system. The maximum possible number of external planes is now determined in each of six cases. The witnesses in the last column attain the upper bounds.

| Fixed direction packing | All admissible projected 13-sets | Maximum external planes |
| --- | ---: | ---: |
| 118 blocks, one designated projection | 1 | 2 |
| 122 blocks, two designated projections | 2 | 4 |
| 117 blocks, four designated projections | 4 | 8 |
| 78 blocks, five groups with shared secants around a pentagon | 5 | 5 |
| 91 blocks, five groups with shared secants around a quadrilateral | 5 | 6 |
| 104 blocks, five groups with shared secants around a triangle | 5 | 7 |

## Completeness of the projection search

Any external closed STS(13) contains at most one point on each root fibre, since a pair in one fibre forces the root. Every pair of its 13 directions must belong to a common six-block. The intersection with a root plane is a closed proper subsystem, of size 0, 1 or 3. Thus only 13-direction subsets meeting every block in 0, 1 or 3 places and covering all their internal pairs need consideration.

Two independently implemented exhaustive searches returned the identical sets. The first extends selected points, rejects uncovered pairs, and branches over the third member when a block already contains exactly two selected points. The second branches on Boolean membership of one point at a time. It uses forward propagation of the cardinality, pair conflicts and allowed counts on each block. For the eight-plane witness their tree sizes are 55,160 and 4,947. For the 122-block witness they are 84,615 and 8,387. Both compute the full set list and use no automorphism assumption. The original tables are in ../unrestricted, ../fourplanes and this directory. The exact counts for each algorithm and all projection lists are stored in projection-census.

## Two complementary secants restrict simultaneous multiplicities

By ../multiple/INTERSECTIONS.md one projection supports at most two signed planes. Suppose distinct projections X,Y induce complementary triples in each of two distinct direction blocks. If both projections have sections, denote their numbers by a,b. Across the two blocks one must place 2(a+b) local signed triples before identifying repeated prescriptions. Each block has just two available local lines on the union of the two complementary triple supports.

The two triples on X in those two blocks are distinct, since otherwise a direction pair would occur twice. Even if X has two sections, the two sections can prescribe the same row in at most one of the two blocks. Otherwise they would have the union of two distinct triples among their common signed points, while two distinct planes intersect in at most three points. Consequently at most a−1 prescriptions can be saved on the X side. The same bound holds for Y. Rows on opposite sides have different supports and can never coincide. We obtain 2(a+b)≤4+(a−1)+(b−1), hence a+b≤2. The case where one multiplicity vanishes follows immediately from the individual upper bound. Opposite signs were unnecessary for this upper bound.

For each cycle construction two neighboring projection groups share thirteen secants. Summing the preceding edge bound around a cycle of length k gives at most k signed sections above its vertices. Each of the 5−k isolated groups contributes at most two. The respective bounds are therefore 5, 6 and 7, all attained by the stored gluings. For the other three constructions the individual upper bound of two already proves optimality. These are complete optimization results on six frozen inputs. They concern the available gluings of those inputs, leaving the original 133-point existence question open.

To reproduce a sample census:

```sh
c++ -std=c++20 -O3 -Wall -Wextra -Werror all_projections.cpp -o all-projections
c++ -std=c++20 -O3 -Wall -Wextra -Werror boolean_census.cpp -o boolean-census
./all-projections < model-eight-planes/directions.txt
./boolean-census model-eight-planes/directions.txt
lean -DwarningAsError=true SharedSecants.lean
```
