# An energy-constrained assignment bound for distance-labelled permanents

At order 30, fix a prefix of distances carrying the successive labels 1, 2, 3. Each such prefix describes exactly 26! placements. The stored reflection certificate covers squared displacement E at least 164. Here is a complementary certificate for lower energy.

The existing four-block tangent returns a positive rational base Q and nonnegative exponents a_d for a fixed integer reference profile h. For every positive completion f its permanent relative to the natural permanent is bounded below in logarithms by log Q + sum_d a_d log(f(d)/h_d). This is the tangent used by the existing prefix verifier. Its four column blocks at order 30 have sizes 10, 5, 5, 10. Each supplied integer column weight is checked by the existing rational tangent builder.

Fix U=100000000. Obtain an integer b below U log Q and integers c[d,v] below U a_d log(v/h_d) using the existing rational log enclosures with downward rounding. Let D and V be the unassigned distances and labels. For an integer multiplier m>=0, supply integer potentials A_d and B_v satisfying

    A_d + B_v <= c[d,v] + m(d-v)^2

for every d in D and v in V. For any completion of energy E<=163 the sum of these inequalities over its matching implies

    U log(per(f)/per(natural)) >=
      b + sum_fixed (c[d,v] + m(d-v)^2)
        + sum_D A_d + sum_V B_v - 163m.

Strict positivity on the right proves the required strict comparison. Together with the previously derived reflection threshold this covers all energies. This certificate needs only edge comparisons, integer sums and exact rational tangent coefficients. Finding the multiplier and potentials uses a Hungarian assignment search. The checking procedure does not depend on its optimality.

The eleven disjoint prefixes in the JSON have strictly positive certified lower bounds. One independently reproduces a case already covered by the second-distance 11 search. Ten lie in the inner second-distance range 3–7. Their witness table rules out 10 × 26! assignments in that range. These counts may overlap separate prefix searches and should never be added to their coverage without comparing prefixes. Every listed tangent's unconstrained minimum from the generating search is negative. The independently checked claim uses only its positive constrained bound.

From this directory run `node energy-dual-check.js energy-dual-order30.json`. All prerequisite modules and numerical reference tables are present at math-work commit 61c674565ffff73b402ef4d4fa47117720464f87. This calculation proves the listed families. The full finite order and the all-orders conjecture still have open cases.
