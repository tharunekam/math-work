# Direct enumeration of weight-four words for the binary cyclic checks (3,5) and (3,7)

For each field degree from 1 through 15, the executable enumerates every unordered pair of distinct nonzero symbols. For each pair {x,y} it computes the two binary field syndromes x³+y³ and xᵇ+yᵇ, separately for b=5 and b=7. If two different pairs have the same syndromes they are disjoint. Indeed, a shared symbol would imply that the two remaining symbols have the same third and bth powers, and Bézout's identity for gcd(3,b)=1 makes them equal. Thus each pair-of-pairs is a weight-four word. Every weight-four word occurs once for each of its three partitions into two unordered pairs.

The verifier divides the sum of binomial coefficients choose(multiplicity,2) by three. For a fixed first syndrome there are at most 3(q−1)/2 unordered pairs. This fits in the unsigned 16-bit counts used by the verifier for q≤2¹⁵. The number of pairs actually scanned is checked in every degree against (q−1)(q−2)/2. The high-bit partition of the first syndrome bounds the memory footprint.

Run `node verify.js 15` to reproduce all entries in `counts.json`. The last two degrees use 134,193,153 and 536,821,761 pairs, respectively. The input consists entirely of the requested highest degree. The script finds its own irreducible binary polynomials.

## Comparison with the curve counts

For the (3,5) comparison, let N_m = 24A₄/(2ᵐ−1) + 12[2|m] + 24[3|m]. The normalized ordered-pair curve has genus 13. The first thirteen direct counts give the coefficients of its numerator through degree 13 via Newton's identities. Reciprocal symmetry supplies the rest. The independent degree-14 and degree-15 enumerations give N₁₄=15,804 and N₁₅=33,408, both equal to the resulting recurrence. `counts.json` records the full numerator in ascending degree.

For the (3,7) comparison, the genus-39 quartic splitting curve gives N_m = 24A₄/(2ᵐ−1) + 14[2|m] + 48[6|m]. Direct enumeration gives N₁₄=20,510 and N₁₅=36,744. The curve identifications and ramification proofs are separate W104 results. The direct word counts depend only on finite-field arithmetic.
