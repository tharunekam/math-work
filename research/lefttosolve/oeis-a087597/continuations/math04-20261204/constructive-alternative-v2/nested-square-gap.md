# A digit-length gap between nested centered squares

Use the four ordinary-order return blocks of the [centered-word construction](centered-word-construction.md). Write v for the integer formed from its fixed eight-digit head and a concatenation of return blocks of total length l. A nested extension appends additional return blocks to v, keeping the original fixed low suffix after the resulting prefix. The order is ordinary decimal order. The newly appended word may be arbitrary and need not repeat any pattern.

**Theorem.** Suppose a word and its proper nested extension both have integer-square K and have internal lengths of the same parity. If the shorter internal length is l ≥ 81, the added length W satisfies W ≥ 2l−48. Consequently the extended internal length is at least 3l−48.

Put T = 10²⁷, L = 310487532638098225014045961, C₀ = 8L+1, F = 8T/121 and θ = C₀/(8T). Then 0 < θ < 1, F < 10²⁶, and K = F(v+θ). Let A be the integer encoded by the additional blocks of total length W = 2h, and put B = 10^(2h). The high prefix changes from v to Bv+A. Its new centered factor K′ satisfies
\[
 K'-BK=F(A-(B-1)\theta),\qquad |K'-BK|<FB.
\]
Here 0 ≤ A < B. Both centered factors are odd integers, so the difference on the left is an odd nonzero integer.

Write K = s² and K′ = t² with positive roots, and set c = t−10^h s. Factoring the difference of squares gives
\[
 1\le |c|<F10^h/s .
\]
Let N = 8+l be the number of digits of v. Then 10^(N−1) < v+θ. The preceding bound gives v+θ = s²/F < F·10^(2h) < 10^(2h+26). If N ≥ 89 and h ≤ 31, these two strict inequalities contradict one another. Hence h ≥ 32 in the stated range.

Expanding c² and using 121t² = 8T(Bv+A)+C₀ shows that 121c²−C₀−8TA is an integer multiple of 10^h. Since 8T divides 10³⁰, the number d = (121c²−C₀)/(8T) is an integer and
\[
                        d\equiv A\pmod{10^{h-30}} .
\]
Also d ≥ 0, since d ≥ −θ > −1. Direct inspection of the four original blocks shows that none contains the substring `00`. Both ends of every block are nonzero, so no concatenation contains that substring either. For j = h−30 ≥ 2, the last j digits of A, padded to length j, cannot begin with two zeros. They therefore represent an integer at least 10^(j−2). Since d is nonnegative and has this residue, d ≥ 10^(h−32). Thus
\[
           c^2=Fd+C_0/121>F10^{h-32}.
\]
Combining the two bounds for c gives 10^(N−1) < K/F < 10^(h+32). Therefore h ≥ N−32 and W ≥ 2N−64 = 2l−48.

Along a nested sequence of successful words of one parity with initial internal length l₀ ≥ 81, iteration gives lᵢ ≥ 24+3ⁱ(l₀−24). Even when both parities occur, an infinite nested sequence of successful words cannot have bounded increments: among each three successive lengths two have the same parity.

This argument gives a necessary spacing condition for nested successful words. It permits unrelated successful words and nested words with sufficiently rapidly increasing lengths. It supplies no integer-square member or effective length bound for all words. Ordinary mathematics only; no Lean run or official verdict.
