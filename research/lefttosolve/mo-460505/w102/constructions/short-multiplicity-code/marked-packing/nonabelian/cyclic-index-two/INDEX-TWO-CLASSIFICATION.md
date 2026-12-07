# Four nonabelian groups with an index-two cyclic subgroup

Use coordinates r^i s^j encoded by i+16j for i=0,...,15 and j=0,1. The presentation has r^16=1, srs^-1=r^a and s^2=r^b. The table records translation-invariant 72-block linear packings on 32 labels with four elements per block. All counts are before imposing the ambient ternary geometry.

| Group presentation (a,b) | Internally linear eight-, sixteen-, thirty-two-block orbits | Labelled packings | Classes under group automorphisms |
|---|---:|---:|---:|
| Dihedral (15,0) | 9, 0, 12 | 0 | 0 |
| Generalized quaternion (15,8) | 9, 0, 652 | 2,432 | 19 |
| Semidihedral (7,0) | 9, 32, 44 | 0 | 0 |
| Modular (9,0) | 3, 8, 272 | 368 | 12 |

Each positive case uses one orbit of eight subgroup cosets and two free block orbits. In particular the semidihedral group is impossible even before geometric constraints are considered. Its 32 internally legal sixteen-block orbits were all included in the search.

The verifier partitions all 35,960 four-subsets into their actual translated orbits and tests all unordered pairs in each developed orbit. Since all pair families are translation invariant, disjointness between two families is equivalent to disjointness of their neighbourhoods at the identity. It tries every nonnegative orbit profile satisfying u+2v+4w=9 and exhausts the compatible choices in each. It enumerates every group automorphism by possible images R,S of the two generators: R must have order sixteen, S lies outside its subgroup, and the two presentation relations must hold. These conditions induce a surjective endomorphism and hence give exactly the automorphisms. Full quadrangle coordinates and labelled orbit sizes are retained for every class. A separate calculation using invariant right differences found identical class counts and automorphism orders.

Run `node check-index-two.mjs` and compare stdout byte for byte with index-two-catalogue.json. The groups here have fixed labelled regular actions. Isomorphisms of abstract packings need not preserve that group action.
