# Finite ordered-sum certificates

For each integer row \(n\) from 64 to \(H-1\), count every ordered pair of selected nonnegative integers whose sum is \(n\). Take \(k=\lfloor\log_2(n+1)\rfloor\). Each witness must satisfy

\[
  2k-2\lceil\sqrt{k}\rceil \le r(n) \le 2k+2\lceil\sqrt{k}\rceil .
\]

The set of possible summands is the interval from 0 to \(H-1\). Counts on these rows use no larger summands. A different set is permitted at each horizon. Certificates for arbitrarily large horizons would yield one infinite set by compactness. Its ratio to the natural logarithm would approach \(2/\log 2\).

## Reproduce the finite checks

```sh
python search.py --verify certificates/horizon-2048.json
python check_obstruction.py certificates/horizon-512.json
python packed_check.py intermediate/horizon-3560.json
```

The search uses weighted single-membership changes, a mixed-integer solver for dyadic extensions, and full-prefix refitting. The Fourier transforms only rank candidate moves. Every published horizon is checked with two integer algorithms, one using enumeration of unordered pairs with multiplicity and one using membership tests for each possible first summand.

The 512 certificate has an exact linear obstruction. Combining 11 inequalities after integer rounding gives an upper bound of −11 for a linear combination of the new membership bits. Its minimum is −9. The same eleven weights before rounding give an upper bound of −19 on twice that linear combination, whose minimum is −18. Even fractional new memberships in [0,1] fail for that frozen prefix by row 552.

The 2048 certificate has 16 distinct unordered off-diagonal pairs on row 2080, already giving 32 ordered representations against the permitted maximum of 30. The paired terms are checked in the Lean source `../bridges/PrefixObstruction2048.lean`. Larger certificates can revise earlier values. The finite witnesses at different horizons need not be nested.
