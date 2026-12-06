# Rank-free integer inputs for the face-fan induction

`span-data.json` supplies exact rational decompositions for the 885-node homogeneous face fan. Its inputs are the archived `polytope.json` and this directory's `certificate.json`. Run `node span-data.mjs polytope.json certificate.json span-data.json`. All coefficients are integers divided by their row's positive leading denominator.

For each node choose a spanning basis from its vertex list. At the root the ten Cartesian unit vectors have explicit expressions in this basis. At each internal node the apex has explicit coordinates in its basis. For every positive-apex facet, each parent basis vector has explicit signed coordinates in the apex followed by the child basis. The checker recomputes the vector equality coordinate by coordinate. All child basis vectors have zero facet value and the apex has strictly positive facet value.

These identities replace dimension arguments in the real proof. If a parent-span vector has zero facet value, express it as a scalar multiple of the apex plus a linear combination of child basis vectors. Evaluate the facet. Its nonzero value at the apex forces that scalar to vanish, so the vector belongs to the child's span. At a simplex leaf the chosen basis equals the stated leaf vertex list. The first-class ratio proof can therefore use these inclusions directly.

The packet contains 6,206 ten-coordinate decompositions, 40,698 stored denominator and numerator entries, and no integer greater than 60 in absolute value. A separate direct BigInt reader checked all 62,060 scalar equalities. The data contain 197,559 bytes with SHA-256 `6892cf34011e7b3cff2b1f99566cfd6fcf4dd59c2a7f2cf0a529a7b9f8278d5e`. Both exact-input programs are independent of Lean verdicts.
