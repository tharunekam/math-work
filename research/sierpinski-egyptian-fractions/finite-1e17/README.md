# Sierpiński Egyptian fractions through 10^17

The candidate theorem `SierpinskiRangeSeventeen` states that every natural denominator n from 2 through 100,000,000,000,000,000 satisfies the registered three-positive-unit-fraction equation for 5/n. The exact integer verification is complete. The native Lean verdict is pending.

The registered R2 reduction handles primes outside its exceptional arithmetic progressions. Inside them, the 25 masks leave 136,897 values of 278460k+1 in the stated interval, including the unit. A second enumeration using a different CRT wheel returned precisely the same ordered index list. Removing the unit leaves 136,896 values. The proof checks 859 Type I families. For each surviving value p it finds positive a, d and f such that f divides 5a²d+1 and 5ad divides p+f. With e=(5a²d+1)/f, v=(p+f)/(5ad) and h=ve−a, the positive integers x=ahdp, y=avd, z=hvd satisfy 5xyz=p(xy+xz+yz). The registered argument lifts the prime cases to every denominator in the interval.

The compact Lean file recomputes the occupied positions of each residue bitmap and checks their equality with the complete bitmap. Each of 64,291 occupied residue classes has at most nine positions. An independent exact-integer program checked every positive fraction, all 25 masks, the exceptional unit and the complete ordered-list digest.

Run `node replay.mjs registered-R2.lean RangeSeventeen.lean` with the canonical prerequisite at Git blob `2150a04f5e8de94335121fa6b1e97b2f2e2515d3`. The script authenticates both input files before checking them. The verified lower bound through 10^16 is available in math-work PR #614.

[Compact native checker](https://github.com/tharunekam/math-work/actions/runs/48068598976) · [Independent table-based native checker](https://github.com/tharunekam/math-work/actions/runs/48067830928) · [Blind second sieve](https://github.com/tharunekam/math-work/commit/50b4a7a29682de969b886feebc3c279a2ce5da02) · [Full positive witness table](https://github.com/tharunekam/math-work/commit/2a92c9c923f0f5ab1c6a300f4d362626d445d9c9)

## Ordered triples and first-denominator divisors

For each of the 136,896 nonunit survivors, the replay also checks that the three displayed denominators are strictly increasing in the order `avd < hvd < ahdp`. With first denominator X = avd, it checks p < 5X ≤ 3p, 5X − p = f, v ∣ X, a ∣ X, and v + pa = fh. The largest selected offset f is 491,934. These integer checks apply to every such survivor, including composites. The least one is 1,054,171,591,201.

## Formal ordered-witness extension

OrderedDivisors.lean proves the integer identities and strict order from positive Type I parameters. OrderedWindow.lean combines that result with the compiled finite table. For each nonunit surviving denominator it asserts three strictly increasing denominators, the exact fraction equation, and two divisors of the least denominator that satisfy the weighted congruence. A 202-index test removes a numerical lower cutoff. These two extension files are awaiting kernel verification.

With the same registered R2 module available as for the main check, add this directory to LEAN_PATH, compile RangeSeventeen.lean and OrderedDivisors.lean with Lean’s -o option, and then compile OrderedWindow.lean. The integer replay separately checks all these ordered and divisibility identities.
