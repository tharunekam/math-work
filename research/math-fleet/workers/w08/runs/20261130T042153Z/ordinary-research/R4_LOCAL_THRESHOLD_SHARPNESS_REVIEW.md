# Independent review: local-threshold sharpness under exact alignment

**Pass for the exact numerical example and the quantified ordinary construction.** Reviewed note SHA256 `bb91ea5dbfe634cd52cf3535f8d9741eaf3458e7d72c267da47ec569b734fc78`.

The example's exact modulus, R4 side conditions, alignment quotient, base-23 digits, window valuation 19, binomial valuation 19 and strict inequality `2N<23^38` were independently reproduced. The complete small-prime table also matches. Its Lean certificate has a separate source-and-guard review; neither that candidate nor this note inherits a compiler verdict from the older boundary identity.

The arbitrary-height theorem is valid for every prime `p=2h+1≥5`, offset `h+1≤j<p`, modulus M coprime to p, residue a and threshold B. A finite multiplicative period T permits adjustments at digit positions divisible by T. Those positions all have weight 1 modulo M. Their number grows without bound as e ranges over multiples of T, and the positive capacity `h−1` per position eventually represents every residue correction between 0 and M−1.

All corrected digits stay between `h+1` and `p−1`. Therefore q has exactly e−1 digits, none zero at the units position, and exactly e−1 carries on doubling. The offset contributes one carry, which stops in the intervening zero block because e≥2. The endpoint thus has exactly e carries and denominator exponent e. Its e−1 quotient digits also ensure `n<p^(2e−1)`, so `2n<p^(2e)`. The leading digit supplies a uniform lower bound tending to infinity, independently of the residue correction; this establishes the full arbitrary-threshold quantifier.

The finite audit covers all allowed offsets and all residues for primes 5,7,11,13,23 and every coprime modulus through 18: 4,361 cases pass. Ten additional constructions exceed thresholds `10^100` or `10^1000`. Each uses independent Legendre and digit-carry calculations. Cases M=1, T=1, p=5 and e=2 are explicitly included.

The result refutes a **local inference** from exact alignment and selected-prime payment to the squared-size bound. It does not assert all other large-prime payments, full-window divisibility, or failure of a separately proved global necessary condition. No blocking mathematical objections remain.
