# Independent review of the normalized-span argument

Reviewed by the root worker on 2026-12-03. This is a mathematical review, not a
Lean receipt. The reviewed argument is in
`../resume-departure/LARGE_NORMALIZED_SPAN.md`, together with its explicitly
named local lemmas. No solution of the original root is asserted.

## Result and exact scope

The argument supplies a candidate proof of an absolute bound on
`k - v₂(r)` for the first nonbinary denomination `A = 2^k + r`. It also supplies,
for each fixed integer `j`, an absolute bound `K_j` on the number of nonbinary
denominations through `A + j 2^k / 4`. Neither constant is practical here.
The review found no concrete gap in the following steps. Formal verification
of the real-analysis and combinatorial estimates remains outstanding.

1. The fractional transfer decreases `2^h Q` by a factor of at least two.
   If the new normalized dimension decreases, the loss is paid for by a
   strictly larger decrease in height. Monotonicity and the 1-Lipschitz
   property of `G` therefore preserve `h ≤ G(s)` in both directions of the
   scale change. The retained actual nonbinary denomination keeps starts
   at or above `A`.
2. Below `2A` an optimum contains at most one nonbinary denomination. Its
   binary residual can contain `B` at most once; purely binary optima can
   contain at most three copies. The stated factors `2` and `4` in the
   coverage bounds safely include these possibilities and fixed low bits.
3. The cyclic-prefix restriction loses at most a factor of the word length.
   After the deliberately empty leading block, every restricted prefix
   satisfies the needed `G` bound. The entropy Taylor estimate has a
   positive uniform margin on the stated compact interval; rounding and
   polynomial losses can be absorbed in one absolute threshold.
4. At a common fake target, distinct masks determine distinct centers.
   Cauchy--Schwarz gives the claimed intersection lower bound. Canceling
   that intersection creates two different candidate multisets. At least
   one is not shortest; deleting least bits until the first success gives
   the new single-step ray. All its remaining powers are below `B`, which
   supplies the additional power required by the single-step theorem.
5. Each `(h,s)` occurs at most once in the lexicographic descent. Summing
   the positive stage costs over all possible pairs therefore bounds every
   test window, including the final one. The bound does not assume that
   new starts are monotonically increasing. The chosen initial room is
   larger than the total travel budget.
6. The complementary bound or the short first-tie lemma supplies an early
   start for large normalized spans. The signed octal coding has disjoint
   positions across blocks, a controlled top block, and the stated suffix
   density. The resulting surviving mask meets the admissible height
   bound once the normalized dimension is sufficiently large.
7. In the fixed-horizon induction, a new center above `X` has residual
   less than `B/2` in the relevant counting window. Representations with
   only earlier centers are counted by first fixing finitely many center
   multiplicities and the multiplicity of `B`; the remaining binary digits
   give the advertised constant times a binomial ball. The constant may
   depend on `j` and `K_j`, as the argument allows.

## Outstanding obligations

An upper bound on `k-v₂(r)` leaves arbitrarily large common dyadic scale.
It does not turn checks at finitely many values of `B` into a proof for all
systems. Nor does a separate bound `K_j` for each fixed horizon give a
uniform bound in `j`, a universal final horizon, or a global density
contradiction. A uniform small-pattern/scale argument remains necessary.

The supporting forward/complementary rays, mask-transfer lemmas, asymptotic
estimates, and this review are paper arguments. The independently checked
predecessor-ceiling source and its kernel receipt are separate artifacts;
their checked status must not be attributed to this dossier.
