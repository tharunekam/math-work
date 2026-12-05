# Coordinate projections for complementary column selection

Let A,D be integral matrices on actual simplex labels with im D = ker A. Partition the middle coordinates into G,H, and let L = im(D_H) ⊂ ℤ^H. There is a natural isomorphism
```
ℤ^H / L  ≅  im(A) / im(A_G).
```
Send a physical coordinate to the class of its A-column. This is surjective. A coefficient vector h goes to zero precisely when one can add a coefficient vector on G to get a true A-relation, which is precisely the statement h∈L by integral exactness.

Suppose A_G has a basis of its intrinsic integral image made of its actual columns. For P⊆H of size rank L, the following are equivalent.

1. The projection L→ℤ^P is an isomorphism.
2. The physical coordinate classes indexed by H∖P freely generate ℤ^H/L.
3. Adjoining the physical A-columns in H∖P to the chosen basis on G produces an integral basis of im A.

For (1)⇔(2), prescribe the P-coordinates and subtract the unique relation restriction with those coordinates. Uniqueness follows because a relation restriction vanishing on P is zero. For (2)⇔(3), pass to the displayed quotient, using that the chosen G basis already gives unique integral coordinates on its image. In particular L must be primitive if any such extension keeping the entire G basis exists. A full-rank unit minor of D_H on P is sufficient. Surjectivity onto P can also use integral combinations of many physical higher columns.

## Three common-core rows

Consider the three-color ray graph for three marked lower faces above a common core, as in [the sector calculation](THREE-COMMON-STARS.md). The following description applies in the full three-color model with all three color coordinates available. Orient the graph edges consistently with their physical ray differences and keep the three color-edge coordinates. Columns consist of the directed graph incidence on rays plus a signed color-edge entry on a cross-color move; same-color moves have color entry zero. Additional triangle columns, when available, have zero ray entries and color vector ±g, where g is the oriented boundary of the color triangle. Components with no edges are allowed. Let d≥0 be the gcd of all graph-cycle windings and of 1 when a triangle column is present, with d=0 for a zero gain lattice. Then:

* If d=0, choose P to be all ray vertices except one per graph component. Projected forest differences give a unit; every zero ray combination has zero gain.
* If d=1, take the same P plus **one actual color-edge coordinate**. First use an actual graph forest to prescribe the retained ray coordinates. The difference still needed in the chosen color coordinate is filled by integer combinations of cycle chains (and triangle columns if present), whose color gains generate ℤg. This gives a surjection on the physical coordinates P. A vector in L with zero selected ray coordinates has all ray coordinates zero, since the signed incidence sums are zero on each graph component. Its color part is a multiple of g; the retained color coordinate detects that multiple, proving injectivity.
* If d>1, g is primitive on the actual three color-edge coordinates, dg lies in L, and g is not in L because a combination with zero ray part is an integral graph cycle, possibly plus triangle columns. Thus ℤ^H/L has torsion. No integral basis containing a full basis of A_G can result from merely adjoining H-coordinate columns.

Consequently a physical basis on G lifts whenever im(A_G) is primitive in im(A) in this three-color model. In the primitive winding-two and winding-three cone there is no full-rank unit minor on actual higher columns, but the projection onto actual P rows is invertible on the integral **image**: subtracting the gain-two cycle from the gain-three cycle realizes the last coordinate. This demonstrates why restricting the exceptional selection argument to single higher-column minors would discard some viable actual bases of A.

The argument uses only integral chain operations. The coordinate-elimination part has a [Lean source candidate](../../../math-fleet/workers/w112/gen2/ExceptionalChambers.lean); the physical original still has cases in which a basis on G itself has to be changed.
