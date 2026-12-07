# Ordered prime bands and the backward Rosser error bound

Let a band's positive weights be v(p), let S<1 bound their sum, and let r be the first rank at which the cost/parity gate discards the selected subset. For incoming parity e and cost a, a rank k below r leaves the state (e+k modulo 2,a+kc), where c is the band's charge. The following positive recurrence bounds the error divided by the actual independent-product density:

    B(current and lower bands, e, a)
      ≤ [ S^r/r! + Σ_{0≤k<r} S^k/k! · B(lower bands, e+k mod 2, a+kc) ] /(1−S).

The empty family has error zero. For a first discard, the selected prime set is unique. Its unused suffix cancels from the normalized error. In the band containing the last selected prime, the partial inverse density is bounded by 1/(1−S); the preceding primes remain in their given total order even when charges tie. For the retained terms the same finite subset has just one order, and the total weight of distinct k-subsets is at most S^k/k!. Concatenating a band with the lower primes contributes its own boundary times the untouched lower density, plus the positive transfer of the lower boundary. These identities give the recurrence above.

## Exact arithmetic

Both computations visit the 509 bands j=3,…,511 in backward order and 2,460 parity-cost states per band. The charges are j+1, S=139/(125j), and D=1229. A cost greater than D can be represented by D because all future positive-charge gate comparisons are identical. The first implementation rounds each positive coefficient upward before applying it to the next table. The second evaluates the factorial polynomial by Horner's rule and rounds upward at each nested operation. Each implements a separate upper bound on the real recurrence.

| Method | Scale Q | Lower error numerator | Upper error numerator | 32(Q−L)−(Q+U) |
|---|---:|---:|---:|---:|
| Backward coefficients | 2^96 | 70951960017621237661979738346 | 58937161321635811336626787421 | 126673156056679048879884045923 |
| Backward Horner | 2^96 | 70951960017621237661962264738 | 58937161321635811336611514648 | 126673156056679048880458474152 |
| Backward Horner | 2^25 | 30358820 | 25214538 | 43490614 |

At 25 bits the mixed numerator exceeds Q=33,554,432 by 9,936,182. At 24 bits the same test falls short by 111,022. The fine 25-bit table entails 6,875,558 nested updates, and its largest first-cut rank is 306. A second experiment encloses every pair of consecutive input costs, considers every possible first rank for the pair and takes the larger upper bound at the two reachable successor bins. It uses 626,070 states. At 26 bits its mixed numerator 36,985,031 exceeds Q/2=33,554,432 and supplies a weaker density constant of 1/64. Using the exact-cost result keeps the original 1/32 constant.

An independent exhaustive program compared 1,523,712 labeled subsets against the single-prime and four-band transfers for 372 initial states. Of those terms 179,896 survived their gates. A separate 253,952-mask experiment found the same 15,013 unique first cuts in two implementations, including 6,326 inside a group of equal charges. It also checked all 80 subfamilies in 16 small factorial moments.

Run `node replay-model.mjs` to reproduce the counts, normalized endpoint values, published intermediate tables, low-precision failures and coarse-cost experiments. The included Lean sources state the finite-band domination theorem, the actual lower-tail identity, the cutoff gate rule, and the explicit integer-window inequalities for the proposed O(x^(5/2)) bound. The stock native kernel run is pending. The full 25-bit table, the relation between its integer Horner rounding and the real recurrence, and the global Jacobsthal conclusion do not yet have complete ordinary-kernel receipts.

A third 25-bit evaluator determines each first cut by scanning the actual gate instead of using a closed rank formula. All 8,127,698 divisions passed both exact integer quotient inequalities, and every recorded table checkpoint matched the BigInt evaluator. Its maximum dividend was 5,297,706,994,433,875, below the exact-integer limit 2^53-1, and its largest table entry was 83,119,539,891.
