# Independent replay of the stopped endpoint

**All eight cofactor primality certificates and every six-prime smooth
budget passed independent replay at `n=1000000000067669741059920`.**
Shift five is the first actual failure. It has eight explicitly checked
divisors against a budget of seven.

I checked the 43 Lucas–Pratt nodes recursively from the eight roots,
traversing 112 factor edges. Each internal node p supplies a fully
certified factorization of p−1. Independently implemented binary modular
exponentiation established that its given generator has order p−1 in
the unit group modulo p. Lagrange's theorem then implies that this
group has p−1 elements, proving p prime. The eight true divisor counts
at shifts 1, 2, 3, 4, 6, 8, 12, and 24 are respectively 2, 4, 4, 6,
8, 8, 12, and 16. The certificate roots match the archived endpoint's
original cofactor values.

For the smooth maximum, I enumerated the 25,127 exponent triples on
{2,3,5} and the 2,815 triples on {7,11,13} whose products are below n.
For each first triple, binary search selected the allowable interval of
second triples, with prefix maxima giving the best divisor count and its
least attaining integer. Every six-prime smooth integer below n has a
unique such decomposition. The maximum is 114,240, first attained at
`990580014454238208000000` with exponent vector `(16,9,6,5,3,3)`.
Every smooth part of a positive predecessor is itself among those smooth
integers. Thus twice its count is at most 228,480, covering all shifts
from 228,478 through n−1.

For each smaller shift, I counted the prime powers `p^j` satisfying
`k=n mod p^j` by walking their residue classes. The resulting stream of
228,477 divisor counts has SHA-256
`8221959b2040e81113ced5cf15a1861ad101b1b5a90da1d8d23048fe6a912c70`.
All budgets pass and equality holds exactly at shifts 2, 4, and 6.

The deterministic external replay returned exit zero. Its exact receipt
is `JOINT_CANDIDATE_REVIEW.json`, SHA-256
`3f8fc87db650453e3fb24b0e84e4f50f3e0be1a059a2ffb8f563ffab323f2e48`.
The independent verifier is `review_joint_candidate.py`, SHA-256
`1df27818de2f0a7fbf7ffe9e318094242310f2d36738df1eb07353b911462435`.
The receipt binds the two original verifier programs, the prime proof,
both original receipts, the historical archive, and the shift-five
certificate by SHA-256. This establishes the stated conjunction at one
specific rejected endpoint.
