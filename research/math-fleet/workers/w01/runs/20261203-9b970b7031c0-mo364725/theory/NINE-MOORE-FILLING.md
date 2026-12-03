# Simplicial realization of the eight relations on nine Moore disks

Take the actual triangulated two-complex K and the eight integer two-cycle relations from `DIRECT-DUAL-OBSTRUCTION.md`. Each old disk has the usual degree-d simplicial covering of a common circle on its boundary and its own private triangulated interior. Every rational two-dimensional spanning tree of K has first homology of order 2, 3, 4 or 6. This section examines what occurs when a sphere representing each relation is genuinely filled.

## Sphere maps with the specified coefficients

For a relation of the form x−y between degree-d disks, glue two domain disks along their entire boundary circle with opposing orientations. Each domain disk maps once onto its designated old sheet, with its boundary realizing the common degree-d cover. The source is a sphere.

For x+y−z with degrees p,q,p+q, take a planar bouquet of two loops, subdivided into complete p- and q-winding blocks over the common base circle. The two bounded faces have boundary words α and β; the remaining face has reversed boundary word αβ. Attach the three domain disks with those boundary words. To see the underlying surface explicitly, take the boundary of the last disk in two consecutive blocks and identify the two breakpoints. At their identified vertex the four sectors form a single cyclic link; elsewhere the interiors of the glued boundary arcs have the usual two-sided neighborhood. The face boundaries have opposite induced orientations. The connected closed orientable surface has one vertex, two edges and three faces before subdividing, hence Euler characteristic two and genus zero. Subdivide each disk along its winding blocks, using a private interior collar to preserve a nondegenerate map on every triangle, and further subdivide source and target compatibly if necessary. Each triangle in a designated old sheet is covered once, with the chosen sign. The three sums in the nine-disk construction use (p,q)=(2,2),(2,4),(3,3).

Attach a separate oriented three-ball by each sphere map. A simplicial mapping collar, or compatible PL triangulation of the mapping-cone construction relative to the old two-complex, retains the distinct boundary occurrences of the gluing. Merely forming the abstract cone from one new vertex over each target sheet union would incorrectly identify interior cone segments belonging to different boundary preimages. Topologically, the interior of each ball is a connected oriented three-manifold; in a compatible triangulation its interior ordinary dual graph is connected. At an interior point of each old triangle there is one normal half-ball for every occurrence of its sheet among these eight relations. These local multiplicities are unchanged by compatible subdivision.

## Ordinary incidence and the reduced seam

Name the difference balls A₁,A₂,A₃ for aᵢ−a₀ and B₁,B₂ for bᵢ−b₀. Name the three sum balls C for a₁+a₂−c, D for a₃+c−d, and E for b₁+b₂−d. Choose volume signs C,D,B₁,B₂ positive and A₁,A₂,A₃,E negative. The old sheets a₁,a₂,a₃,c,d,b₁,b₂ each occur twice, with opposite resulting signs. Their interior triangles give ordinary degree-two ridge rows linking the associated pairs of balls.

| Old disk | Two incident balls |
| --- | --- |
| a₁ | A₁, C |
| a₂ | A₂, C |
| a₃ | A₃, D |
| c | C, D |
| d | D, E |
| b₁ | B₁, E |
| b₂ | B₂, E |

These seven links form a tree on the eight ball labels. Ordinary interior paths and these inter-ball rows therefore give one connected coherently oriented regular dual graph G on the tetrahedra. The only unpaired old sheet types are a₀, with three positive occurrences, and b₀, with two negative occurrences.

Choose a subdivided edge in the interior of one original base-circle edge. The degree-two boundary cover of a₀ gives two old triangles adjacent there, each having three same-sign tetrahedral terminals. The degree-three cover of b₀ gives three old triangles, each having two same-sign terminals of the opposite orientation. All other link vertices represent ordinary ridge rows. In the graph link, each tetrahedron gives one edge. At an ordinary vertex orient the two incidences so one is incoming and one outgoing. At each exceptional vertex all incidences have the same sign (the orientations agree along the covering of the base edge). The six positive terminals and six negative terminals therefore form six disjoint directed regular corridors between exceptional labels, with any unrelated closed ordinary components harmless. Distinct corridors cannot reuse a tetrahedron because it occurs only once in this simplicial link.

Contract all six corridors in G, take a spanning tree, then prune to its minimal subtree containing their six marked contractions. A leaf marks one entire corridor. Cut its side off so no other marked corridor lies there. The cut lifts to two connected parts of the regular graph. The two branch rows at that corridor have exactly one terminal apiece on the leaf side; all their other terminals occur in the local link and are on the opposite side. After spanning trees within the two parts the residual rows have entries (1,2) and (1,1) up to signs, so the determinant has magnitude one. This supplies a full-column unit minor for the actual top boundary. Since the three-ball attachments kill the eight H₂ generators integrally and leave no H₃, the resulting simplicial complex has an integral two-tree by the relative sequence. Therefore this simultaneous minimal-sheet realization does not give the desired counterexample, even with arbitrarily lobed triangulations of the ball interiors. No determinant sampling is required.

The argument assumes exactly the one-sheet occurrences over old triangle interiors realized by these sphere maps, compatible simplicial triangulation, and no other attached three-dimensional pieces. Extra positively and negatively canceling sheets, or genuinely disconnected regular components with a different relation basis, require a different argument. In particular the two-ball example on three disks with matrix rows (11,18), (−4,−7), (−2,−3) has all three old sheet valences above two. The connectivity argument in the displayed table is unavailable there. No statement about arbitrary acyclic simplicial complexes follows from the nine-disk analysis.
