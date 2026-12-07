# A division-free ternary copositivity criterion for the physical half certificates

For a linearly ordered commutative ring, write the six upper-triangular entries of a symmetric matrix in row order as a, b, c, d, e, f. Its form on x, y, z has diagonal coefficients a, d, f and mixed coefficients 2b, 2c, 2e. Copositivity means that the form is nonnegative whenever x, y, z are nonnegative.

The binary test B(u,v,w) requires u ≥ 0, w ≥ 0, and either v ≥ 0 or v² ≤ uw. To test the ternary form, consider each of its three simultaneous row and column permutations that places a different coordinate first. A pivot at a succeeds when either of the following conditions holds.

1. Both b and c are nonnegative, a ≥ 0, and B(d,e,f) holds.
2. Both b and c are strictly negative, a > 0, and B(ad−b²,ae−bc,af−c²) holds.

The form is copositive exactly when a pivot succeeds. This formulation uses addition, multiplication and comparisons in the coefficient ring. It handles zero diagonal entries, singular matrices and equality in the determinant comparisons.

## Proof

Restricting a copositive binary form to the axes gives nonnegative diagonal entries. If v is negative and u vanishes, evaluation at (w+1,−v) gives −(w+2)v² < 0. Thus u is positive. Evaluation at (−v,u) gives u(uw−v²) ≥ 0. Conversely, completing the square proves sufficiency when v is negative, and nonnegative coefficients prove sufficiency when v ≥ 0.

For a ternary pivot with b,c ≥ 0, set x=0 to get the binary condition and evaluate on the first axis to get a ≥ 0. Adding back nonnegative terms gives the converse direction. For two negative incident entries, the binary argument gives a > 0. Multiplying the entire ternary form by a gives the square (ax+by+cz)² plus the binary form with coefficients ad−b², ae−bc, af−c². To prove necessity, evaluate the original form on (−by−cz, ay, az) for arbitrary y,z ≥ 0. This vector has nonnegative coordinates, and its value is a times the binary form. The two signs of the three off-diagonal entries are sufficient for the pivot selection. Either two nonnegative entries meet at one coordinate or two strictly negative entries meet at one coordinate.

The included Lean source proves both directions for the binary and ternary tests and the Schur equivalence. It imports Init. Lean 4.33.1 accepted the source. Its three printed axiom reports list propext, Classical.choice and Quot.sound. The source SHA-256 is 8b01a92a4c44023a9e664b09bb388bf124eca1d98fee50bd8d2a30bf84658683. The corresponding compiled object had SHA-256 c3c14a68913bab5ae39f87b597b42a38d3cad7e6364c70c49776f2c0b28c8acf.

## Application to the half problem

A partition into three capacity classes gives a pointed cone in a space of dimension at most three. Every feasible capacity is a nonnegative combination of at most three extreme rays. At the normalized ray endpoints fix a feasible physical half for each rule in a finite lottery. The same three barycentric coefficients interpolate both the original capacity and each rule's physical half. The quadratic gap between the target edge bound and the expected unordered edge mass therefore needs copositivity only on triples of rays. The construction also works on faces, segments and individual rays. Copositivity on triples is used here with the dimension bound on capacity space.

The JavaScript test uses exact BigInt arithmetic for the determinant comparisons. An independent minimization on each simplex checks the edges and a possible stationary point in the interior. On the 531,441 symmetric integral matrices whose six entries range from −4 through 4, both tests classified 31,370 as copositive and 500,071 as failing. The same two criteria agreed throughout the replay of all 94,557 distinguished-site capacity polygons on the two physical templates, including the eleven triangles with explicit endpoint half vectors. The finite samples check the executables. The Lean equivalence applies to arbitrary coefficients under its ring assumptions.

Run the following commands in this directory.

```sh
lean -o CapacityQuadratics.olean CapacityQuadratics.lean
node check-ternary-criterion.mjs
node verify-three-independent-criteria.mjs
```
