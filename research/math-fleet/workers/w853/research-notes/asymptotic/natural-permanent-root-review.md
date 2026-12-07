# Independent natural permanent and normalization review

The root reviewer reconstructed all 149 integer permanents at orders 21 through 169 and all rational normalization enclosures from the unchanged natural.cjs. A separately written Ryser subset enumeration agreed at every order from 1 through 12. The complete second cold replay is saved in natural-root-replay.json. It passed after the execution-runtime reset.

## Integer transfer

The balanced state records the numbers of unmatched rows and columns and their color counts. Opening a stub at i assigns the two weights 1 and −i. Closing at j assigns j and 1. Their sum is j−i. Multiplicities count the choices of actual labeled stubs of each color. A same-site pairing cancels exactly. The row and column transitions therefore enumerate the ordinary distance-matrix permanent. The target-dependent state cutoff retains every trajectory that can reach an earlier empty state.

## Rational normalization

Under probability S_ij/n, the random variable X=1/(v_i v_j) has expectation equal to the mean trial row sum. Its reciprocal geometric mean is the required product of scale corrections to power 2/n. The inequality X+dD/X≤d+D yields the Kantorovich bound on the product of the two arithmetic means. Applying arithmetic–geometric mean separately gives the lower and upper product bounds in the manuscript.

The trial coordinates, row sums, pairwise overlap, and two-extrema ratio bound are checked using integer arithmetic. Squaring that ratio gives a valid bound on D/d. Raising the resulting rational product interval to the nth power encloses the normalized natural permanent. Floating-point iteration proposes the trial integers. The acceptance conditions and final enclosures use exact integers.

## Stochastic permanent lower bound

The separate positive-matrix induction was also reviewed. A homogeneous polynomial with all positive coefficients has a positive constant leading coefficient in any selected variable. For fixed remaining arguments in the stated upper-half-plane domain, all roots of that univariate polynomial have strictly negative imaginary part. Its logarithmic derivative at zero has strictly negative imaginary part. Extraction of the linear coefficient therefore propagates the required nonvanishing property.

For positive real remaining arguments, conjugation forces the roots to be real, and positivity forces them to be negative. Arithmetic–geometric mean at the specified positive t transfers the scalar lower bound with factor ((m−1)/m)^(m−1). These factors multiply to n!/n^n. Finally the permanent is a polynomial in the entries, so adding a positive epsilon and taking its limit handles zero entries. This supplies an explicit analytic proof of the permanent-capacity implication used by the higher-order certificates.

The full tagged-cofactor replay and the original all-order theorem remain under verification. The original-root Lean checker verdict is pending.
