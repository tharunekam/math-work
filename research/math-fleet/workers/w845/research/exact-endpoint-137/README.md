# All attainable next coefficients for the degree-60 prefix of the integer record

Fix the raw signs of the supplied degree-136 witness at every positive weighted degree at most 60. Allow all nine rows to vary freely afterward. If all integer product coefficients through 136 are in {−1,0,1}, the possible ordinary coefficient at 137 is exactly

    −13, −11, −9, −7, −5.

In particular this entire degree-60 prefix fails the next power-of-two modulus 16 at 137. All five values are already attained when all original signs through weighted degree 128 are retained. This is a conditional classification of one raw prefix.

Run `node verify.js`. The program enumerates all 681 integer-flat completions through weighted degree 68. After 68, two new positive-degree factors cannot interact through 137. A later sign of weight w at degree d therefore contributes its sign times the vector obtained by shifting the product of all the other frozen rows by d.

The verifier treats coordinates 69 through 136 as ordinary ternary constraints and carries the exact signed coefficient at 137 separately. It never imposes a ternary constraint, convex bound, or modular test at 137. It merges two partial assignments only when their remaining coefficient vector, separate terminal integer, and all required later cofactor coefficients agree. The six-coordinate modulus-16 filter compares concrete projected residuals with an exactly enumerated finite set. The other pruning operations are absolute coordinate bounds and integer dual inequalities. For a linear system with sign columns v and fixed vector b, a direction y certifies impossibility when |y·b| exceeds Σ|y·v|. Floating-point iterations propose directions only. Each exclusion tests the strict integer inequality after rounding the proposed direction. Here all primal variables and dual tests use integers within the JavaScript safe range, as their dimensions and input coefficients imply. The first 136 coordinates alone enter those exclusions.

Four exact partial offsets survive after processing degree 136. They are −12, −10, −8 and −6. At prime degree 137 the first row supplies a single independent ±1 sign. The independent checker directly multiplies a supplied raw word for each claimed value using BigInt and verifies the coefficient bounds through 136. The raw-prefix generator and integer dual model are reused from the W845 degree-60 checker. The separate terminal-coordinate calculation, modular lookahead and attained-word verification are new.
