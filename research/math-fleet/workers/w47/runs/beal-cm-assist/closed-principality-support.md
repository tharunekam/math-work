# Actual closed point-product principality

The source at 884f37e42010e603924dd4eb99daebe4cbcf850a contains six new Lean modules and nineteen named axiom audits. Each module has zero proof placeholders. Native Lean verification is pending.

## Finite generator support

An actual principal ideal on the geometric ordinate open has an affine numerator after multiplying its generator by a power of the inverted ordinate. The numerator has two polynomial coordinates. Their nonzero coefficient values form one finite set.

The smaller coefficient field admits a normalized linear projection from the geometric coefficient field. The existing coordinate-ring projection extends this to the quadratic curve. This projection reflects membership in extended ideals. Clearing a common localization denominator then reflects containment and equality of localized ideals. Once the numerator's finite coefficients descend, the original localized ideal is principal.

The point-ideal base-change theorem identifies the extension of each actual point ideal. Its finite-product version supplies the matching ideal required by the general descent theorem.

## Actual complete coefficient extension

The finite residue-support constructor realizes the selected coefficients in the residue field of a genuine finite complete extension. Its fraction field is an AdjoinRoot of a monic polynomial lifted from the residue field. Its coefficient ring is the actual integral closure of the original complete discrete valuation ring.

The residue reduction factors through the actual residue field and agrees with the original residue embedding. Applying finite-support descent yields principality of the finite point product on the actual closed ordinate open over that residue field.

## Further enlargement

The localization universal property constructs the map between the actual ordinate opens under a coefficient-field extension. Extension of ideals through this map preserves principality. The same result applies to the residue-field map induced by any further compatible local-order extension.

The finite Galois closure can therefore be taken after the finite coefficients have been realized. The new normal-closure theorem constructs the actual finite Galois field, its complete integral order, the injective local inclusion of the preceding order and the principal residue point product. The owner still needs to assemble this with simultaneous generic-point replacements and native-check the combined construction.

## Exact files

The accompanying JSON records every source path, UTF-8 byte count, SHA-256, Git blob identity and named audit count. The earlier five residue-support modules contribute thirteen additional named audits. The complete eleven-module support package has thirty-two named audits.

## Verification state

These commits record completed source proofs. All new native checker results remain pending. The original Beal root theorem and its remaining RM and CM comparison remain open.
