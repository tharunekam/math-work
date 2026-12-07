# Lean certificate for the dyadic successor bound

The actual all-order conclusion is the three named theorems in `ValuationSuccessor.lean`. For each base b, if d<2^4000, d<2^j and 2^m divides (b^(2^v)+3)/4+d, then m<j+e. The three values of e are 22, 26 and 23. Taking j as the bit length of positive d recovers the valuation statement in 9cd7b8e13690457229bc76fa8ad5b7bb9ecc500c.

Both Lean modules use only the standard Lean distribution. `ValuationWords.lean` implements a bounded scan, checks its terminal state is fixed, and proves that the finite scan controls every future index. It verifies coverage of sliding e-bit windows using the union of e shifted words. A set bit gives an explicit lower bound for the least residue in each column. `ValuationSuccessor.lean` proves the square orbit represents b^(2^v) modulo 2^(w+2), transfers division by four into a congruence modulo 2^w and applies the column bounds to actual divisibility. Each concrete certificate is stated with `decide +kernel`.

The corresponding exact BigInt replay visited 4,099 words per base and reached the fixed point 1. The auxiliary inference also agreed with direct integer valuations on 1,920 smaller examples. The canonical stock kernel has not yet compiled these three new supporting files. No new upstream submission is implied.

## Three remaining small forests in rank five

For F and P, only 64, 128 and 64 products of the actual low tips can occur in the three surviving rows. Repeated squaring modulo 2^66 gives the valuation of K(v)+d exactly because none of these sums vanishes modulo 2^64. The individual maxima for (F,P) are (20,21), (14,15) and (19,18), while taking disjoint subsets gives 37, 26 and 29 as the respective pair maxima. The script reproduces all nine numbers. The separate small Lean file claims the six individual bounds and proves that its finite orbit scan controls every later v. Those six alone suffice for the final valuation contradiction without using disjointness.

In the three relevant configurations the combined low-prime valuations are 134, 122 and 126. Adding the five repeats, the earlier bound of nine primary contributions and the disjoint secondary maxima gives 185, 162 and 169. Even the crude estimate t+1≤(C+3)/2<2^3043 for the one possible escaping C-successor prime gives at most 3042 in its valuation. Thus the worst total is 3227, below the required a+1≥3329. Independently summing the six individual maxima still gives at most 3231. This removes the 2^43 lower bound for r and the multiplicative-order filters from this last comparison. The earlier classification of the three rows at a76d806f2a4c416117bafc29d30febc37db8c043 still uses that lower bound.

To replay the files together, use Lean v4.33.1 from this directory.

```sh
lean -j1 -o ValuationWords.olean ValuationWords.lean
LEAN_PATH=. lean -j1 ValuationSuccessor.lean
lean -j1 RankFiveTipWords.lean
node verify-valuation-words.cjs
node verify-exact-rank-five-tip-valuations.cjs
```
