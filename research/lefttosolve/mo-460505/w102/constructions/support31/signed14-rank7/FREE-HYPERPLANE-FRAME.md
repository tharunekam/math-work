# Eight-coordinate frame and residue-free host bound

Continue SCORE-PROFILES.md, for its sole remaining weighted fourteen-residue rank-seven orbit in the conditional regular 2187-point translation model.

List its eight residue-free projective functionals in lexicographic order:
```
1112121
1112212
1121112
1121221
1211111
1211222
1222122
1222211
```
Their unique projective relation is (1,2,1,2,2,1,2,1). The map sending v to (a_i f_i(v)) for these coefficients is a linear isomorphism from F3^7 onto the sum-zero subspace of F3^8: the only relation is nonzero in every coordinate, and the rank is seven. The independent exact replay exhausts the 3^8 coefficient tuples and checks all 1093 projective image points. In these coordinates each of the fourteen residues has four 1s and four 2s. The score is the number of zero coordinates.

Every score-five candidate corresponds to a projective weight-three word. A sum-zero word with precisely three nonzero coordinates has all three entries equal. There are exactly C(8,3)=56 such projective words, all of which are eligible (not residues or their secants). They themselves form a cap: for two different triple indicators with overlap t in {0,1,2}, their difference has weight 6-2t and their sum weight 6-t, neither equal to 3. This representation reduces a substantial part of the point search to ordinary three-subsets of an eight-element coordinate set.

All 182 nonresidue secant points of the 91 residue pairs are distinct. Hence no four residues lie in a projective plane: opposite secants of a coplanar cap quadrangle would intersect. Every host therefore contains at most three residues. For each of the C(14,3)=364 residue triples, the checker enumerates the full plane (all 27 coefficient tuples), and records its eligible fourth points. The exact 1316 possible three-residue quadrangles are distributed as follows, with the second index the number of residue triples containing the candidate in their plane:
```
(score, number of triples): number of candidates
(0,0):8   (0,4):21
(1,2):168
(2,2):280
(3,0):112 (3,2):168
(4,0):84
(5,0):56
```
In particular a selected score-four or score-five point can never be the fourth short direction of a host containing three residues.

For a residue-free hyperplane h the identity W(h)=24+3A(h) simplifies to A(h)=n(h)-8, where n(h) is its number of selected weight-three directions and A(h) its number of vector hosts. Thus the total number of host incidences over the eight free hyperplanes is sum_i i*n_i-64. Among the 118 surviving score profiles, the distribution of this total is:
```
0:46  1:32  2:21  3:12  4:6  5:1
```
Consequently there are at most five such host incidences and at least three of the free hyperplanes contain no vector host whatsoever. This is a conditional restriction, not a construction or a root exclusion. The independent Python finite computations and published JavaScript exact calculation agree. Replay `node verify-free-frame.mjs` at commit 98aa9159227f54f6d6c5711392c020a8832c0205 (source blob 5a2587dfefa9785a548727e8b5def0d24270888c); the previous exact score-profile inequalities are verified at 06fa3901ac2d4679f4b81a0c3b381e268baa84e4. Source bytes were read back at the immutable commits and matched the executed source.
