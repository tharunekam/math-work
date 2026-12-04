# Checkpoint 38 — quotient-grid high-contact obstruction

Parent C37: c477495e624d7a0dd2c9ec32033e33b9e870babd. Exact calculation commits: 916574558d2258d72d72c723a66e4c99016cfdf6, 71070a2e17fa8626fab6938ab1dcbd9c6dc11fd5, 599c29a1112ec0fab2f3f2e4fa6e10b2730e8275.

The theorem in ../seven-term/QUOTIENT_POLES.md includes the fixed origin in the simple-pole classification and reduces strict improvements to six (contact, degree) pairs: (3,5),(3,6),(3,7),(4,7),(4,8),(4,9). It combines a geometric trigonal argument with normalized Laurent principal parts on the quotient, exact contact systems, and the Riemann–Hurwitz excess-pole budget. All contact-five, six and seven cases are excluded, not just a sampled subset. The proof is scoped to grid-supported rational functions on the 22 specified septic curves.

Actual exact arithmetic, at primes 1009 and 1013:
- 1,447,156 and 1,447,157 simple-pole support checks, respectively, with identical three equality supports.
- 280,368 local Laurent normalization checks per prime.
- 16,198,160 contact-five excess-multiset rank tests per prime (32,396,320 total), with all counts matching the complete stars-and-bars enumeration and no dependent set.
- 79,750 other repeated-pole rank tests per prime, including separate checks for contacts four, six and seven and normalized contact-five tests.
- Latest exact source blob dce36ac6b61735639b241aafd55b23f49fcb3e9d; output blob c65128a1fba2fe503109fc4f19defa91c1c. Both read back byte-for-byte from the immutable calculation commit. Reproduce with node quotient-poles-check.js.

Internal mathematical review: the trigonal model's arithmetic genus equals that of the known normalization, making adjunction valid. The origin is ramified in the septic-to-quotient map, so origin pole order is measured in x^2. Its third equality support was absent from the C37 simple-upstairs problem. The normalized Laurent principal-part span is exhaustive by descending cancellation and the simple-pole theorem. The finite-field tests give rational rank lower bounds after primitive scaling, not just numerical evidence. The sorted multiset counts certify full coverage. A single JS implementation was executed at two different primes, not two independent research agents; no new Lean kernel or Magma proof was performed. No global specialized rank/index or effective original height bound has been obtained. Claim #59 remains open; no prize submission or acceptance.

Next: actual pole-support constraints for contact 3 and 4, or a new genuinely global integer-point or all-length argument. Do not rerun the contact-five through seven exhaustions.
