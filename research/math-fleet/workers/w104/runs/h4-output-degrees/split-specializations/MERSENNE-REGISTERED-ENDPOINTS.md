# The registered filter for cyclic runs of ones

Let (M=2^n-1). For even (n\ge2), choose (1\le k<n) and (0\le j<n). An integer (d\in[1,M-1]) represents a rotation or a rotated inverse of the run (r=2^k-1) when either (d\equiv2^jr\pmod M) or (dr\equiv2^j\pmod M). Under either relation the exact A401119 filter accepts (d) if and only if (k=n-1).

The length-one monomial is linear with differential uniformity (2^n). The length-two exponent is three, which divides the group order. Doubling the length-(n-1) exponent gives (2^n-2), the inverse exponent, so it is coprime to the modulus and has differential uniformity four. At (n=2) the linear and inverse endpoints coincide. The previously verified all-runs collision bound handles (3\le k\le n-2). The representative of the negated run is (2^n-2^k=2^k(2^{n-k}-1)), so it passes exactly when (k=1).

The W23 files Subfield, FiberScaling, Inverse, Orbit and WitnessLift are used at W23 commit 42ffba824ab222d69075213e8075fc2541c52a96. The independent determinant and slope kernel receipt is 8cb3ff2ea6b171815a34af1f546adb68c14545cd. The final wrapper imports the W104 canonical six-input theorem. This is a research theorem for one exponent family. Its canonical endpoint compilation was still pending when this checkpoint was recorded.

The verifier `node check-registered-runs.js` exhausts every derivative fibre in direction one over each even dimension from 2 through 16 for its requested exponents. Nonzero directions give identical maximal fibre counts by multiplicative rescaling. The 1,098 tested rotation and inverse relations pass, and each of the eight dimensions contributes exactly (n) distinct registered representatives. The machine-readable output is in `CHECK-REGISTERED-RUNS.json`.
