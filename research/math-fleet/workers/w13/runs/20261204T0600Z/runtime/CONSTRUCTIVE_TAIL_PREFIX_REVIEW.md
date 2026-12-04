# Independent review of the long-shift and prefix counts

**The two estimates and their comparison are valid as stated.** I reviewed
`analysis/CONSTRUCTIVE_TAIL_AND_PREFIX_COUNTS.md` at SHA-256
`3d51dda8d27aa9d93f64d0a64fc25a9a9fc8c3474b096122d63df1cbfc4ca12c`.
The underlying upstream reduction at Git blob
`ff40f467926c1329bfada9647e4556ec513db9fc` compares the survivor count
with charges clipped to its chosen endpoint interval. The note studies
an explicit larger bound on charges over the whole population.

For a fixed positive predecessor m, the possible integer shifts run from
T+1 through tau(m)−3. Their count is `(tau(m)−T−3)_+`. Multiple charges
at one endpoint can only enlarge the upper bound. With s=T+3, the
inequality `(x−s)_+≤x²/(4s)` has the correct sign and constant. The
prime-power comparison between tau squared and the fourfold divisor
function follows from the displayed binomial identity. Summing over the
last coordinate of an ordered quadruple gives `U H_U³` as an upper bound.

For `n>J`, each marked prime `J<p≤z` divides exactly one of the J positive
predecessors. The prefix budgets bound the number of marked primes by
the fixed `L_J`. To check the Bonferroni direction, one can independently
retain each of the R marks with probability one half. The probability
of retaining none is `2^(−R)`, and inclusion-exclusion stopped at an
even order h bounds that probability from above. This remains true when
h exceeds R.

For each choice of j different primes, the Chinese remainder theorem
gives exactly `J^j` distinct classes. Counting each class in `[1,U]`
introduces absolute normalized error at most `1/U`. Summing the resulting
`J^j/U` errors, with the factors `2^(−j)`, is bounded by the stated
`(h+1)(Jz)^h/U` for large U. This bound also covers products of primes
larger than U. Extending the main polynomial to the full Euler product
costs at most the tail of the exponential series because the j-th
elementary symmetric sum is at most `Lambda^j/j!`.

With J fixed, take h even of order `C_J log log U` and `z=U^(1/(4h))`.
The stated prime reciprocal bounds imply `Lambda=O_J(log log U)`, so
one can choose `h≥2e Lambda` and `2^(−h)≪_J(log U)^(−J)` simultaneously.
Then each tail term at j>h is at most `2^(−j)`. The CRT error is
`(h+1)J^h U^(−3/4)` and is negligible against the claimed bound. The
lower estimate for the reciprocal sum yields
`exp(−Lambda)≪_J(log z)^(−J/2)`. Since `log z=(log U)/(4h)`, this gives
the stated saving. The factor `2^L_J` is constant for this argument.

For any prescribed B, one first chooses a fixed integer `J>2B`. Any
cutoff T(U) tending to infinity eventually includes those J shifts at
each endpoint larger than J. The remaining at most J endpoints disappear
in the asymptotic comparison. The resulting count is
`o(U/(log U)^B)` without a uniform estimate in J. At a fixed polylogarithmic
cutoff `T=floor((log U)^A)`, choose B larger than `max(A−3,0)` to compare
with the explicit bound of order `U(log U)^(3−A)`.

This establishes the claimed limitation of the coarse counting comparison.
The overlap between actual late failures and prefix survivors, and the
smaller clipped charge from the upstream reduction, remain open quantities.
This review is an ordinary mathematical verification of the note.
