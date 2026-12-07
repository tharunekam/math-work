# Four physical corners and their four generated planes

Choose four noncoplanar points numbered 0 through 3 in a putative 133-point geometry. Each set of three generates a 13-point face. Every two faces meet precisely in the Steiner line of their common corners. The four faces contain 38 distinct points and 98 distinct triples. The ten shared points are the corners and the six pairwise products, called side midpoints below. Each face contributes seven further points private to that face.

Call a corner triangle **strong** if its three side midpoints form a Steiner line. Among the faces of any four noncoplanar corners, exactly three strong triangles are impossible. To see this, take the three midpoint lines in three strong faces. They meet pairwise at distinct midpoints on the edges common to those faces. Two such lines cannot coincide, since their two host faces share only their original edge line. Their three intersections are therefore noncollinear and generate a plane containing all three lines and all six midpoints. Three of these midpoints belong to the fourth face. If they were noncollinear, that face would equal the new plane, although it omits the three midpoints of the edges from its opposite corner. Thus its midpoint triple is collinear as well.

## Which assignments fail the known-three-point closure test?

Choose any isomorphism class of each face marked by its three ordered, noncollinear corners. There are 40 cyclic and 260 noncyclic choices per face. The test starts from any three union points not contained in one prescribed face and repeatedly inserts the product of two current points whenever one of the four faces determines it. A resulting exterior hull cannot contain a noncollinear triple of a prescribed face. Otherwise it would generate that face, which omits a seed point. An exterior hull that satisfies the intersection requirement has at most 12 points, since it meets each of the four faces in at most a line.

| Number of strong faces | Ordered marked face assignments | Passing the test |
|---:|---:|---:|
| 0 | 4,569,760,000 | 4,569,760,000 |
| 1 | 2,812,160,000 | 2,812,160,000 |
| 2 | 648,960,000 | 648,960,000 |
| 3 | 66,560,000 | 0 |
| 4 | 2,560,000 | 2,560,000 |
| Total | 8,100,000,000 | 8,033,440,000 |

The converse in this table concerns closure of one seed triple using the four supplied multiplication tables. A passing quadruple can have further constraints from extension to 13-point hulls, identification of intersecting hulls, or the other 95 points of the ambient geometry.

## How the exhaustive count works

For each face retain its strong bit, the three physical side triples, and the multiset of seven matchings of boundary pairs, one for each private point. The matching of a private point lists every pair of boundary points whose product is that point. The six boundary points keep their actual corner and side labels. Starting with two unseeded boundary points, either a retained boundary line adds a further boundary point, or the product is private and cannot interact outside that face. If a third boundary point arrives after a private product, the three boundary points violate the face intersection condition. In a face with one private seed, any two boundary points must be partners in its matching. With only one boundary point, its matching partner is forced if present. If absent, the new product is private and adds no boundary point. Any further distinct boundary point then violates the face intersection condition.

Three private seeds in distinct faces have no known product. If two private seeds are in one face, their joining line has at most one boundary point. For a third seed outside the face, that boundary point can produce at most one new line in another face. These two lines cannot create a third interaction: points private to the original face cannot meet other prescribed faces, while the second line meets the original face only in the common point. This covers every exterior seed type omitted by the compressed search.

In total the matching data give eight boundary types and 4,096 ordered type assignments. Relabeling the corners reduces these to 218 orbits. For each orbit the program independently constructs a representative's full 38-point partial multiplication table and checks all exterior seed triples without compression. The multiplicities use all 300 marked triangles. The program imports the two local Steiner systems and the multiplication-table utility from the existing Pasch-cone checker.

Run `node tetrahedron-first-hulls.cjs` in this directory and compare the output with `tetrahedron-first-hulls.json`. The case with four strong faces permits an additional plane on all six side midpoints. The separate exterior-square investigation studies that five-plane configuration.

## The strong-triple system of the whole geometry

Every collection of four distinct physical points has 0, 1, 2 or 4 strong triples. The noncoplanar case follows from the midpoint-line argument above. In a cyclic local plane, among the four-point caps the counts with 0, 1, 2 strong triples are 208, 130 and 117. In a noncyclic local plane they are 261, 164 and 30. A coplanar four-set containing a physical line has at most one strong triple in either model. The checker verifies all these cases on the two full tables.

In particular for any exterior point x and plane P, put an edge ab on P when x,a,b is strong. Each physical line of P carries at most one edge, because the four points consisting of x and the line are coplanar. A weak noncollinear triple of P cannot be a triangle of the graph. A strong triple of P carries zero, one or three graph edges. More generally for any two physical points x,y, the graphs for x and y agree on pairs in the common set of z with strong triple x,y,z.
