# Smaller equations for two alternative degree-two maps

These models have maximum absolute integral-basis entries 2,362 for matching mask 8404992 and 4,008 for mask 2277420. They belong to the \(H_2\) pencil projections, whose rational inverse maps and exact plane witnesses are in alternate-covers. The coefficients, the nonsingular changes of binary variables and the nonzero ordinate scalings are in models.json. The verifier reconstructs each polynomial identity and compares its integral-basis and power-basis representations. A succession of local transformations and an archimedean lattice reduction produced the explicit matrices. The certificate makes no assertion of global minimality.

The two standalone Magma inputs search these alternate coordinates directly. Each begins by running the same rational-point intrinsic on a curve with a known point from the coefficient-two problem. The normalized control polynomial is
\[
  V(t+72/7)/V(72/7).
\]
Here \(V\) is the quartic factor for the degree-15 pair field, and \(V(72/7)/\delta\) is a square for the original twist 7. The signed points at \(t=0\) are therefore actual overlap direction \(8/7\) in the earlier coordinates. The test requires the intrinsic to recover one sign before it proceeds to the new target. The control uses Bound 1 and DenominatorBound 1. Each target uses Bound 1 and DenominatorBound 2.

Run the Python verifier with --gp /path/to/gp to check the algebra and regenerate both Magma inputs byte for byte. The printed JSON should equal replay.json. The Magma inputs implement bounded positive searches. The equations and a successful control alone give no new point on either residual matching cover.
