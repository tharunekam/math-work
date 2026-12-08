# Nineteen different digits exclude a nonzero affine tangent under a three-hue cap

At a conjugation-stable place over five with residue F25 and Frobenius conjugation, consider an arbitrary set of at least nineteen distinct normalized residue digits. Suppose each of the four nonzero norm banks contains at most three actual Euclidean lengths between the representatives. Its first nonzero tangent chart, when present before scale five, cannot be affine. Equilateral triangles are allowed. This strengthens the affine part of TWENTY-THREE-DIGITS.md; it does not by itself exclude the ring chart or a nonaffine first motion.

Normalize an actual edge to 0,1. The affine correction on a residue digit (x,y) is y(u,v), with (u,v)≠(0,0). Every nonzero displacement occurs on a nineteen-site support by 2·19>25. The twenty-four slopes each have at least two codes in every bank. A code thus represents at most two true lengths. If a bank has two observed codes, at least one pins an individual true length, and if it has three, every code pins an individual length. As in TWENTY-ONE-DIGIT-ELEVEN.md this gives 49 possible sets of usable directions. A usable direction has a single physical length, uniform under translating its residue endpoints.

## Recovering two full pentagons from an incomplete grid

Choose independent residue directions e and f for which e,2e,f,2f are all usable. Include their negatives. Index digits by i e+j f for i,j in F5. A rectangle on four occupied cells has equal opposite physical side lengths. Its two residue diagonals are independent because the sides are independent and 2 is a unit. Subtracting the squared lengths shows that opposite physical vertices have the same sum. Thus each coordinate column of the physical points satisfies all the homogeneous rectangle rows with coefficients +1,+1,−1,−1.

Suppose each pair of distinct horizontal indices occurs together in at least one occupied row, and each pair of distinct vertical indices occurs together in an occupied column. The bipartite incidence graph of five row and five column labels is then connected. Assigning a vector value X_i+Y_j to cell (i,j) gives a nine-dimensional scalar space on the support: ten coefficients give a one-dimensional kernel by connectedness. The code computes the rectangle rank mod 101. If it is at least s−9, the real nullspace has dimension at most nine. It consequently equals the space of additive arrays, and the physical points can be written X_i+Y_j throughout the support.

Every difference X_i−X_l is physically observed because the two columns co-occur in at least one row. Since the horizontal directions are usable, its positive length depends only on i−l in F5. The same holds for Y_j−Y_h. In each five-site array the cyclic permutation preserves all pairwise distances. It extends to an isometry of its affine span. This span must be a plane, since a finite set on a line has no isometry of order five. The isometry is a rotation through a primitive fifth root. Write the first rotation as multiplication by a complex fifth root ζ and the second as multiplication by ζ^k for some k=1,2,3,4. Both roots lie in the coordinate field, as ratios of consecutive nonzero differences. All their reductions are one because T^5−1=(T−1)^5 in characteristic five.

## Three phases already give three distinct true lengths

Fix nonzero index increments a,b. Set z=X_a−X_0 and w=Y_b−Y_0. These are measured unit differences with independent residue directions a e,b f. For an occupied pair (i,j),(i+a,j+b) its squared physical length is the squared norm of z+ζ^(kj−i)w. Every such pair lies in a single affine code, since it has the same normalized residue displacement.

For two distinct powers c,d of ζ, equality of the squared norms of z+cw and z+dw implies
$
cd\,\overline z w=z\overline w.
$
Indeed, expand, multiply by cd and cancel c−d. All four factors are units. After reduction c and d are both one and conjugation acts by Frobenius. Thus the residue of z/w equals its conjugate and belongs to F5. This contradicts independence of a e and b f. Therefore distinct phases give distinct true lengths. A single affine code with three realized phases is impossible under the three-hue bank bound. ResiduePhaseGrid.lean gives the algebraic cancellation and its ring-homomorphism consequence.

For each possible k the final grid test finds some a,b for which at least three residues kj−i occur among the actual occupied starting and ending cells. Both increments can depend on k. The proof uses only observed mixed edges, and the required horizontal and vertical differences are each checked to be observable.

## Exhaustion

Translate a missing digit to zero, enumerate all remaining five holes and test all 49 masks. Among 2,082,696 mask/complement pairs, the preceding increment test certifies 1,955,112, and full translated parallel lines certify 60,264. The existing full-pentagon grid test certifies 40,536 more. The partial-grid rank and transverse mixed-phase argument certifies all remaining 26,784. The counts sum to 2,082,696. Any larger support contains nineteen digits, with both pinned endpoints retained if necessary.

Run `node affine-three-phase-grid.mjs 19`. This is an exact finite proof of the stated affine obstruction. Its full geometric and valuation assembly has not been verified in Lean.
