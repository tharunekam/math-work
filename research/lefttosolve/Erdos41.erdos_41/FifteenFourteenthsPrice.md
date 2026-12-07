# A positive fraction of consecutive ranks exceeding their cubes

For every strictly increasing B₃ sequence f of nonnegative integers and every initial rank, there is a later zero-based index i such that f(j) > (j+1)^3 at every index between i and i+floor((i+1)/44), inclusive.

Take the integral geometric test with A=65, B=64, 2048 bins, and 161 retained offset values. Writing U and L for UnitGeometricScalar.upper and .lower, exact integer evaluation gives floor(10^9 L/U) = 1071759611. In particular 15 U < 14 L. The symbolic dilation theorem gives arbitrarily late indices i with 14 f(i) > 15 (i+1)^3. For each stated j, 44(j+1) ≤ 45(i+1). Since 14·45³ ≤ 15·44³, this gives (j+1)^3 < f(i) ≤ f(j).

The statement strengthens isolated unit-cubic violations to runs with an explicit relative length. This checkpoint includes the exact Lean statements and their dependencies. Its source-level compiler pass is pending. Earlier kernel receipts for the geometric bin test and its rational dilation are at 97223665129651d3d79011ae42da8d2efa67c0b1.
