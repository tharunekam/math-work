# The ordinary supplier of 8191 in the repeated-41 tail

Session `sess-20261208-1548-a6cb`. The registered H2 asks for a uniform bound on the dyadic exponent. This packet proves necessary conditions on the ordinary prime support.

**Source exclusion.** Eighteen named primes, including 8191 and the alternatives 26407 and 53791, cannot divide either exceptional factor under `a ≡ 2 (mod 4)`, `3 ∤ a`, and `8 ∣ e`. For each prime, an odd power of 2 has period dividing 12 and avoids minus one at residues 2 and 10. An odd power of 41 has period dividing 8. The verified table establishes these facts by repeated squaring. The balance then requires an ordinary supplier for each listed prime present in the support.

**First supplier.** If `8191 ∣ p + 1`, the small-prime catalogue gives `p > 18128`. The saturated primes 3 and 5 divide none of these successors. Checking the 32 possible smaller multipliers yields `p ≥ 262111`. The registered-argument draft derives these inputs from the canonical unitary balance.

**Successive suppliers.** Write `p + 1 = kq` for a supplier of `q`. When `k < 36258`, its odd prime divisors are at most 18128. Under the catalogue, occupancy of the six small core primes and the single use of 8191 reduce the allowed factors to 2, 41, 1303, 3301 and 3361. Checking the resulting 38 multipliers shows the eligible first suppliers are 262111, 1048447 and 27538141 below this cutoff. For 262111 the only small-multiplier supplier is 524221. For 524221 the smallest is 1375555903.

The ordinary doubling bound and these three jumps give a total reciprocal mass, strictly above 8191, of at most 5725 parts per billion. The sharpest of the three arithmetic case bounds is `1/262110 + 1/524220 + 2/1375555902 = 687952691/120182319157740`.

The checked core modules use Lean 4.33.1. The final Mathlib-facing specialization `supplier_registered.lean` awaits checking against the canonical import. The uniform exponent bound remains open.
