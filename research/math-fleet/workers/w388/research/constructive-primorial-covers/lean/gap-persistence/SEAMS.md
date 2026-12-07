# Gaps at the boundaries between consecutive copies of a primorial wheel

Take a prime q at least 5, let m be the product of the primes less than q,
and let t range from 1 to q−1. Consider the consecutive units of qm on
either side of tm. Exactly two of these q−1 gaps have width q+1. The
other q−3 have width 2.

| Condition at the copy boundary | Left endpoint | Right endpoint |
| --- | --- | --- |
| q divides tm+1 | tm−1 | tm+q |
| q divides tm−1 | tm−q | tm+1 |
| q divides neither neighbor | tm−1 | tm+1 |

An offset r with 2 ≤ |r| < q has a prime divisor less than q. This prime
divides m and tm+r. Both offsets ±q are coprime to m. The new prime q
also misses tm±q since 0 < t < q and q is coprime to m. Thus deleting
one of the neighbors forces the next endpoint on that side to be exactly
q steps from tm. The two neighboring sites differ by 2, so q cannot
delete both. The equation tm ≡ −1 modulo q determines one nonzero
index R. Reflection gives q−R for the other deletion.

All displayed endpoints lie strictly between 0 and qm. Indeed m exceeds
q for q ≥ 5. At q=5 the old product is 6. The two exceptional intervals
are [1,7] and [23,29] in the period of length 30, while the two other
internal boundaries are flanked by [11,13] and [17,19].

The classical recursion forms q copies of the old cycle and removes the
sites divisible by q. Holt and Rudd's Theorem 2.3 gives the unique copy
where each old site is removed. Their Corollary 2.4 explains why the ends
of a gap of width coprime to q are removed in distinct copies. Applying
this recursion to the width-two gap at a period boundary gives the
exceptional indices above. The distinction here is the exact endpoint
formula for the ordinary, non-wrapping interval used by the registered
catalogue. There is no new-priority claim. See [F. B. Holt and H. Rudd,
*On Polignac's Conjecture*, §2 (2014)](https://arxiv.org/abs/1402.1970).

**Verification.** The strict Lean 4.33.1 receipts for `SeamGap.lean` and
`SeamPhases.lean` establish the three cases and their joint classification
for m, q and a witness R satisfying the displayed arithmetic hypotheses.
`WheelChinesePhase.lean` establishes the required CRT witness using
pinned Mathlib. The enclosed integer-gcd replay checks each of the 1,686
internal boundaries for all 29 primes from 5 through 127. The primorial
specialization is tracked separately in the worker state.
