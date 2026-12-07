# Reusing exactly the original 91 prime slots on all four low children

The same 91 prime moduli from `stripe-720-incomplete-pencil-41.json` admit different CRT phases which cover every exponent pair k=9+3,603,600u, l=1+3,603,600v. This keeps the original 495-digit CRT modulus and divides the step in each exponent by two, quadrupling the fully covered low portion in a fixed period. It uses no additional supplier primes. The multiplier residue itself changes. As before, the phases lift to (E/41)-power roots and combine with the prior 166,289 rows.

Among the 10 parity-dependent candidate rows two have the same high direction and the same low normal. Fitting both to complementary low parities first led to a partial solution with one uncovered point. A local search on actual row intercepts found the complete table. The final verification needs only the 91 explicit rows and their modular witnesses.

All 4·41²=6,724 low/high states are covered. Their multiplicities are 2,415 singly covered, 2,320 doubly covered, 1,296 triply covered, 487 with four hits, 162 with five, 31 with six, 7 with seven, 2 with eight, and respectively 1, 2 and 1 with 37, 38 and 39 hits. Exactly 79 of the high lines have a private point, and their common low kernel has Hermite normal form diag(3,603,600,3,603,600). Therefore this fully covered low class is exact for the fixed 91-row arrangement.

```bash
python3 stripe_720_power_centers_export.py /tmp/w74-7735.json
node stripe_720_conditional_41.mjs /tmp/w74-7735.json --reuse-only
```

The 93-row construction in `stripe-720-conditional-41.md` is a separate verified set of CRT phases. Both classify the same low exponent cell, with different multiplier congruences.
