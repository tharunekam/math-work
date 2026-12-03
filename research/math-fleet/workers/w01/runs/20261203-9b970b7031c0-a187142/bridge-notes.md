# Continued fractions of square roots in A187142

For natural numbers `k`, `m` and positive `d`, the complete quotient is `(√k + m) / d`. Let `a` be the integer square root of `k`. The square bounds place `√k` in `[a, a + 1)`. If `q*d ≤ a+m < (q+1)*d`, integrality gives `a+m+1 ≤ (q+1)*d`. Dividing by positive `d` places the complete quotient in `[q, q+1)`. This also applies to perfect squares. Substituting `(a+m)/d` with natural-number division supplies these bounds automatically.

For a certified step, take positive `d'` and require `q*d = m+m'` and `k = m'²+d*d'`. Subtracting `q` from the complete quotient gives `(√k − m')/d`. Multiplying by `(√k+m')/d'` gives `(k−m'²)/(d*d') = 1`. Thus the fractional part is nonzero and the latter quotient is its reciprocal. Applying `GenContFract.IntFractPair.stream_succ_of_some` makes this an exact transition in the continued-fraction stream.

`A187142CF.floor_complete_div` exposes the floor and `A187142CF.stream_transition` advances one stream index from the two integer certificates. At index zero use `(m,d)=(0,1)`. For a nonsquare radicand the first transition reaches `(a,k−a²)`. Perfect squares have zero fractional part at the head and require the terminating-stream case separately.

## Lean verification

`lean-runtime/check-lean -j1 lean-runtime/A187142Bridge.lean` exited with code 0 under Lean 4.33.1 and produced no diagnostics. The source imports Mathlib's continued-fraction translations, real and natural square roots, and the field simplification, linear arithmetic, numeral normalization, and positivity tactics. All four bridge lemmas compiled. For integration, the registered reduction already imports Mathlib transitively. The combined target still requires its own official check.
