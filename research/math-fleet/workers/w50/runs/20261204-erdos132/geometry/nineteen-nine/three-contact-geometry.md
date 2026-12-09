# Coordinate transport for the three-contact obstruction

The companion ThreeContactGeometry.lean imports the existing FivePointGap and PlanarGram modules. Its normalized theorem, three_contacts_impossible, concerns three distinct points on the unit circle about an observer at the origin. The diameter ratio r satisfies 1 < r and r² < 3. Every relevant pair distance has squared length at most one or exactly r². Each of the three contacts is assumed to have a diameter mate within the closed unit disk about the observer. The theorem derives False.

The diameter mates may coincide with one another. The short-or-diameter palette also admits a zero distance when a mate equals a different contact. These coincidences require no additional exclusion hypothesis.

## Selecting a middle contact

The vector sum of the three unit contacts has positive dot product with each contact, by FivePointGap.three_contact_half_plane. Thus the contacts occupy one open half-plane. For a normal W and three rays A,B,C, the exact identity

    (W·B) det(A,C) = (W·A) det(B,C) + (W·C) det(A,B)

orders their determinant signs. The three pair determinants are nonzero because distinct unit points with squared distance below three are neither equal nor antipodal. A finite sign split selects one positive cone relation B = αA + βC, with α and β strictly positive.

FivePointGap.cone_weights_gt_one gives α+β > 1. The dot product identity

    A·B + B·C = (α+β)(1+A·C)

then gives both A·B > A·C and B·C > A·C, since the individual adjacent dot products are at most one and A·C > -1. Consequently both adjacent chords are shorter than the outer chord. Both adjacent chords are therefore below the diameter and belong to the short part of the palette.

## The diameter mate

A diameter mate V of the middle contact cannot be short from both outer contacts, by the existing positive-cone disk lemma. Suppose V is diametral from A and B.

Put T = A+B, n = |V|², m = |T|², and z = V·T. Equal diameters and equal unit norms imply V is parallel to T. The short chord AB gives m ≥ 3. The equal diameter equations give z = n+1-r², and the parallel Gram identity gives z² = nm. Since 0 ≤ n ≤ 1 and r² > 1, these imply z < 0 and n > 0.

If VC is short, V·C ≥ n/2 > 0. The bounds AC² ≤ r² ≤ 3 and BC² ≤ 1 give T·C ≥ 0. Parallelism also gives

    (V·T)(T·C) = |T|²(V·C).

Its left side is nonpositive and its right side is positive, a contradiction.

If VC is diametral, V has the same projection on all three unit contacts. The positive-cone relation and α+β > 1 force that projection to vanish. The independent outer rays then force V = 0, contradicting r > 1.

## Exported declarations

* half_plane_middle selects one of the three positive cone orders.
* unit_three_middle derives the half-plane and nonzero determinants from the unit-circle hypotheses.
* middle_chords_shorter proves both strict adjacent-chord inequalities.
* short_side_unit_impossible proves the Cartesian five-point contradiction.
* middle_has_no_diameter_mate excludes a diameter mate of the selected middle contact.
* three_contacts_impossible combines the three possible orders.
* three_set_contacts_impossible translates and scales an arbitrary observer and positive penultimate distance to the normalized setting.
* diameter_contacts_card_le_two proves the finite-set cardinality bound.

The finite-set theorem accepts a finite subset of the Euclidean plane, an observer in that set, positive lengths L < D with D² < 3L², and the short-or-diameter palette on every pair. The observer is assumed to have no diameter spoke. It proves that the set of its L-neighbors that themselves have a D-mate has cardinality at most two. Translation, division by L, and the finite-cardinality argument are included. Applying the theorem to the root statement requires the established ambient diameter-ratio and two-largest-distance hypotheses.

## Verification status

The source has no proof holes and no custom axioms. Native Lean compilation remains pending. The exact executable three-contact-geometry-check.cjs verifies nine polynomial identities and 4,912 strict three-contact fixtures drawn from 47 rational unit-circle points, with zero violations. These checks are supplementary to the pending compiler verification.
