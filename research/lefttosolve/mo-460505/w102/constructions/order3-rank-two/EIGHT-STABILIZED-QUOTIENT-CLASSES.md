# Eight affine-centralizer classes of invariant stabilized nine-point quotients

**Scope.** Continue AFFINE-COMPANION-PLANE-ORBITS.md at f0cfdf79405e4a215da02131ef26a327478b793e. This is a complete finite reduction of every g-invariant nonvector translation orbit whose stabilizer s is a short direction of H outside F=im(g-I)^2. It does not settle the possible lifts into the full 2187-point geometry or the registered existence theorem. No Bose or W124 case is reassigned.

## Exact domain and normalization

In the quotient V/s, g has two length-three Jordan blocks. Put R=F3[e]/(e^3) and identify V/s with R^2, g acting as multiplication by 1+e. The fixed space is e^2 R^2 and E/s=e R^2. Every candidate stabilized plane has a g-invariant representative P disjoint from E, by the preceding affine-companion theorem. Its quotient K consists of three length-three point orbits outside e R^2. The 36 unordered pair difference directions of K must be distinct (the Sidon condition). Its affine rank must be at least five by NONVECTOR-SPAN.md, since P is the full inverse image of K.

There are 648 points outside e R^2, hence 216 point orbits. Every such point has a unit coordinate in R. An invertible R-linear map sends it to (1,0): if its first coordinate u is a unit use the matrix with rows (u^-1,0),(-v*u^-1,1); otherwise interchange the roles of the two coordinates. This commutes with g, preserves e R^2, and sends the whole distinguished point orbit to the anchor orbit O_0. Thus the remaining two point orbits range over exactly binom(215,2)=23,005 unordered pairs. This normalization is a local coordinate change; it does not presume any global geometry automorphism.

The first exact enumeration uses the ring encoding t+3j+9a and point label x+27y for (x,y) in R^2. List point orbits in increasing order of the least unused physical point label. The anchor is O_0={1,4,16}. Of the 23,005 normalized rows, exactly 15,336 are Sidon sets. Their affine ranks are 4 (27 rows), 5 (4,374 rows) and 6 (10,935 rows). The rank-four rows are impossible by the nonvector span theorem; 15,309 rows remain. Exactly 12,150 have three distinct top-coordinate vectors in R^2/eR^2 and 3,159 have exactly one equal-label pair. No surviving row has three equal labels.

## Complete equivalence reduction

The relevant affine centralizer consists of GL_2(R) followed by a translation in e^2R^2. To see this, commuting with multiplication by 1+e is equivalent to commuting with e, hence a linear map is R-linear. An affine translation commutes with g precisely when its translation vector is fixed, namely in e^2R^2. Both operations preserve the local Sidon, span and outside-E conditions. All of these linear maps lift through the g-invariant singleton direction s; fixed quotient translations lift to H. When later checking global host or cap constraints, the fixed host quadrangle must be transported as well, or allowed to range over all quadrangles containing s. The eight-class count does not classify global quadrangle-decorated candidates.

The stabilizer of the point (1,0) in GL_2(R) consists of the matrices with columns (1,0),(a,b), where a is arbitrary in R and b is a unit. There are 27*18=486. The upper shears for a=1,e,e^2 generate the additive group; the units -1,1+e,1+e^2 generate the 18 units. When a coordinate map sends one normalized row to another, the preimage of the anchor can be any of its three point orbits. One representative per orbit suffices since the powers of g preserve K. A normalization at that point followed by an anchor stabilizer gives every possible normalized linear image. The two fixed translations e^2*(1,0) and e^2*(0,1), with re-normalization, generate the affine part.

The first verifier uses union-find on all 15,309 rows, all six stabilizer generators, the two other possible anchor orbits, and the two fixed-translation generators. It obtains 17 linear classes and eight affine classes. The independent verifier does not use ring inverses, generators or union-find. It uses physical Jordan-chain coordinates, direct span closure instead of elimination, all 486 anchor stabilizers generated from second cyclic-generator images, all nine fixed translations, and all three choices of distinguished orbit. It constructs the complete normalized row set for each claimed representative, verifies pairwise disjointness, and checks that their union is precisely the independently enumerated 15,309-row domain.

## Exact representatives

Labels below use x+27y with ring digits t+3j+9a. Row indices are zero-based orbit IDs in the specified canonical enumeration. Sizes count normalized physical rows, not numbers of unnormalized plane orbits in the geometry.

| Orbit pair | Point labels in three ordered orbits | Rank | Equal-label pairs | Class size |
|---|---|---:|---:|---:|
| 6,7 | 1,4,16; 27,108,432; 28,112,448 | 6 | 0 | 6561 |
| 6,36 | 1,4,16; 27,108,432; 57,228,642 | 6 | 0 | 2187 |
| 6,39 | 1,4,16; 27,108,432; 60,240,636 | 6 | 0 | 2187 |
| 6,47 | 1,4,16; 27,108,432; 68,236,647 | 5 | 0 | 729 |
| 6,64 | 1,4,16; 27,108,432; 88,343,589 | 5 | 1 | 1458 |
| 6,66 | 1,4,16; 27,108,432; 91,337,592 | 5 | 1 | 1458 |
| 6,92 | 1,4,16; 27,108,432; 149,317,485 | 5 | 0 | 486 |
| 60,61 | 1,4,16; 82,328,583; 83,332,590 | 5 | 1 | 243 |

In particular there are only five local classes when e(P)=0 in the capacity inequality of AFFINE-COMPANION-PLANE-ORBITS.md. If U_s=4, every one of its four constituent planes has one of these five local shapes.

## Verification

Executed commands (both exit zero, standard Python 3 only):
- python quotient-classes.py
- python quotient-class-replay.py

First source commit 1221de19581e042bb4786289a6ad91d33bc0bf1f, Git blob ce74317ad4c03e8aea5e47b4dd50586c1bbc2ad0, SHA-256 72957707ae8a2a89def9836d9ecc9152c1c807ce2d5c6cbc14b72843d1d6fd7f.
Independent replay commit b2a95508aa8f64f4d290cf8242cdcfb54372ed47, Git blob 6e02bdf03bd424840b7c46138c2d0f7acb1a03f4, SHA-256 18112009398c2f5f2dc7107cd495c4aca897707eeb644edaaa264367d6c270b4. Both published source blobs were read back and matched the executed local bytes exactly.

The next mathematical obligation is the exact lift/host incidence test for these eight local shapes, with all possible fixed-host quadrangles and compatible actual signed directions. A projected 2-(9,3,3) block-cover relaxation is not an actual plane construction. An exploratory full-domain exact-cover attempt timed out; the subsequent eight-representative relaxation completed with all eight shapes passing, so no additional geometric exclusion is claimed from that exploration. The present classification is a completed finite result, not an assertion that these eight shapes are geometrically realizable. No Lean-kernel acceptance or upstream submission is asserted.
