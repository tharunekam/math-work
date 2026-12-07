# A residual direction design has no maximal arc of size 40

**Theorem.** Suppose every noncollinear triple in a Steiner triple system on 133 points generates a 13-point subdesign. At every point, the residual 2-(66,6,1) direction design contains no set of forty directions meeting each block in at most four directions. Equivalently it contains no 26-point configuration dual to an STS(13) whose thirteen lines are whole residual blocks. The theorem uses no automorphism assumption.

Denniston constructed an abstract 2-(66,6,1) design with such an arc. The obstruction here comes from the physical planes of the 133-point system. The [Pasch-neighborhood theorem](../disjoint-plane-midpoint-flags/pasch-neighborhood-caps.md) supplies a direct application. Under its six-direction intersection bound a physical line is on at most 38 Pasches. In the all-cyclic case the parity of the local contributions improves that bound to 37.

## From forty directions to thirteen rooted planes

Fix a physical point z. Its 66 three-point lines are the directions. Each plane through z contains six directions, and two directions determine one such plane. Thus the residual is a 2-(66,6,1) design with 143 blocks and thirteen blocks through each direction. In the physical system two distinct planes have intersection empty, a point, or a line, since any noncollinear triple generates its plane. There are thirteen planes through any physical line, by the thirteen residual blocks through its direction at either endpoint.

Suppose A is a set of forty directions with block intersections at most four. At any point of A the other 39 members fill the thirteen incident blocks with exactly three more members apiece. Consequently all blocks meet A in zero or four points. There are 130 four-secants and thirteen zero-secants. Write U for the other 26 directions. Through each point of U there are ten four-secants, accounting for all forty pairs with A, and three zero-secants. Each pair of zero-secants meets: the 26 points of U give 26·3=78 distinct pairs of intersecting zero-secants, which is all pairs among thirteen. The incidence dual of these thirteen blocks and U is an STS(13). Its vertices correspond to zero-secants, and its twenty-six triples correspond to core directions. All other residual blocks have just two directions in U.

Conversely thirteen whole blocks inducing the dual of an STS(13) give exactly this residual structure. For the other 130 blocks, the sums of their intersection sizes with U and of the corresponding pair counts are 260 and 130. The sum of the squared deviations of these sizes from two is zero. Their forty-point complement is therefore a (0,4)-arc.

## Which core directions occur on a physical plane?

Call the thirteen physical planes through z corresponding to the zero-secants the core planes. A physical plane Q avoiding z uses thirteen distinct directions, one for each of its points. Its core directions form a subset M of the 26 triples of the dual STS(13). The degree of every vertex in this collection of triples is 0, 1, or 3, because it counts the points where Q meets that core plane. In the degree-three case the three points are collinear in Q.

Conversely, a physical line in Q whose three directions belong to U spans a plane with z. That rooted plane contains three directions of U, so it is one of the core planes. Hence the triples of Q wholly inside its selected core points are precisely the three selected directions through a degree-three vertex of the dual STS(13). For each selected direction, its degree in this induced triple system equals the number of degree-three vertices on its dual triple.

There are two isomorphism types of STS(13). The explicit models are the cyclic development of {0,1,4} and {0,2,7} modulo 13, and the noncyclic model obtained by a Pasch trade. For each subset of each 13-point model record the histogram of point degrees in its induced triple system. A candidate M must give one of those histograms. The verifier uses this necessary condition and the vertex degrees 0,1,3. It enumerates the subsets of at most thirteen dual triples containing one fixed triple, numbered zero. This leaves **848** candidate subsets for the cyclic core and **868** for the noncyclic core. A numbering of an arbitrary core by the appropriate model always supplies the distinguished direction zero.

## The two-factor at a fixed physical point

Choose one of the two physical endpoints p, different from z, in direction zero. There are three core planes through the line zp, one for each vertex of triple zero. Inside each of these planes, the five lines through p other than zp partition the ten physical endpoints of its other five directions. A line joins endpoints of two different directions. Projecting the five lines gives a loopless multigraph of degree two on five labeled directions. It is either a five-cycle or a triangle and a doubled edge. There are twelve labeled five-cycles and ten choices of a doubled edge, hence **22** possibilities. Allow independent choices at the three core planes. This gives 10,648 triples of choices and includes every physical possibility.

For a fixed choice, retain a candidate M only when it passes the following test at all three planes. If its selected directions meet that plane in three directions, the two directions other than zero must form an edge of the chosen multigraph. A physical plane Q through p and avoiding z has that property, since the three common points form one of the five lines through p.

## Pair multiplicities force a prescribed integer vector

Index 300 coordinates by unordered pairs of the other 25 core directions. Give each permitted M its 0–1 vector, with a one exactly when both directions belong to M. Sum these vectors over all physical planes through p avoiding z, with multiplicity if several planes have the same M.

* If the two directions and direction zero do not all belong to one core plane, there are **four** planes counted at this coordinate. Choose one of the two physical endpoints in each of the two directions. Together with p the resulting triple is noncollinear. If it were collinear its line would span with z a rooted plane containing three core directions, hence a core plane. The unique generated plane avoids z for the same reason. The four endpoint choices give four different planes since a plane avoiding z uses each direction at most once.
* If the two directions belong to the same one of the three core planes through zp, there are **12m** planes, where m is their edge multiplicity in that plane’s chosen two-factor. Endpoint choices on a noncollinear triple with p generate the core plane itself. Each collinear choice is a line counted by m and lies in twelve planes avoiding z, as exactly one of its thirteen planes contains z. Different choices give disjoint sets of planes.

The prescribed vector must therefore lie in the linear span of the allowed 0–1 vectors over every prime field. Reduction modulo three removes the local multiplicities and gives value one at each nonconcurrent pair, zero at each concurrent pair. Reduction modulo five retains the exact two-factor multiplicity. These two tests exclude every choice.

| Dual core | Trace masks | Endpoint profiles | Profiles surviving modulo 3 | Profiles surviving both primes |
| --- | ---: | ---: | ---: | ---: |
| Cyclic STS(13) | 848 | 10,648 | 1 | 0 |
| Noncyclic STS(13) | 868 | 10,648 | 4 | 0 |

## Reproduce the certificates

Run `node verify.cjs` from this directory. This reads the two explicit designs, regenerates all trace masks and all 22 two-factors, and checks the stored scalar products. It uses no solver, matrix elimination or external packages. A certificate is a vector of 300 coefficients over the indicated prime field. It has scalar product zero with every permitted trace vector and scalar product one with the prescribed target. A modulo-three vector can certify several endpoint profiles because the target modulo three is independent of the two-factor multiplicities. The verifier checks coverage for all 10,648 profiles in each model. The cyclic and noncyclic models use 998 and 1,387 modulo-three certificates, followed by one and four modulo-five certificates respectively.

Run `node regenerate.cjs 0` or `node regenerate.cjs 1` for a separate complete elimination check on the specified core. The only profiles passing the modulo-three check are numbered 5051 in the cyclic case and 1294, 5227, 8554, 9039 in the noncyclic case. Indices have the form 484a+22b+c with zero-based two-factor numbers in the order generated by traces.cjs. Every stored coefficient is an exact residue. An independently implemented induced-hypergraph isomorphism check gave the same trace masks as the simpler degree-histogram filter.

This excludes a configuration from every point residual of the proposed 133-point geometry. Residuals without such a maximal arc remain candidates. For the two local STS(13) types see [Pavone, A visual representation of the Steiner triple systems of order 13](https://iris.unipa.it/handle/10447/609753). For bare designs with this extremal arc see R. H. F. Denniston, *A Steiner system with a maximal arc*, Ars Combinatoria **9** (1980), 247–248.
