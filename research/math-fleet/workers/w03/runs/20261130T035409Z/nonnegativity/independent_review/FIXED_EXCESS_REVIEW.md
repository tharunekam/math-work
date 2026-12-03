# Independent review: effective positivity for every fixed excess

## Verdict

**Pass for the complete ordinary mathematical argument.** The reviewed report is `FIXED_EXCESS_DIAGONALS.md`, SHA256 `e10a4f2b2d88488177c1d18ca89c7f683f7279f8fd847a294f989aa8c5330d9e`.

For each fixed integer `delta>=1`, the report proves an exact finite factorial expansion for `Q_(r,r+delta)` whenever `r>delta` is even, a strictly positive leading coefficient, an error bound, and effective eventual positivity. It also correctly separates excess zero. No universal nonnegativity of the complete catalog coefficient, fixed-cycle-count theorem at all indices, Lean verification or novelty claim follows from this result.

The reviewer independently derived the central estimates before reading the frozen report, then checked the full report, certificate implementation and recorded output. The earlier logarithmic report remains unchanged and separately reviewed. No new numerical sweep is needed for this proof review.

## Finite reduction and changing normalization

Every partition of `r+delta` into `r` positive parts has at most `delta` non-one parts. The strict condition `r>delta` therefore guarantees a one. Subtracting one from each non-one part gives a bijection with the integer partitions of `delta`, preserving the multiplicities of the non-one parts. The remaining ones contribute exactly `(r-s)!` to the partition denominator.

A one makes the Ramanujan product vanish for every nonsquarefree divisor, since `c_d(1)=mu(d)`. Every prime at most `n=r+delta` is already present in `M_n`, so the surviving local divisor terms are precisely exponents zero and one. At a prime dividing `nu` non-one parts their normalized contribution is

\[
j_p=\frac{p+(-1)^\nu(p-1)^\nu}{p+1},
\]

using even `r`. A prime dividing none of the non-one parts contributes one. Thus enlarging the cutoff as `r` increases does not introduce hidden prime factors into the normalized moment: all new primes divide no part larger than one and cancel exactly against the normalization. Only primes dividing numbers at most `delta+1` matter.

Consequently the coefficients `B_(delta,s)` are fixed rational numbers independent of the even `r` in this range, and

\[
Q_{r,r+\delta}=\sum_{s=1}^{\delta}\frac{B_{\delta,s}}{(r-s)!}
\]

is exact. This is a finite identity; its proof does not exchange an infinite prime product, a limit, or a coefficient operation. The condition `r>delta` cannot simply be weakened: at equality the all-two pattern has no one and may have a different moment.

## Leading coefficient, bounds, and strict positivity

The unique excess partition of length `delta` consists entirely of ones, so its non-one parts are `delta` twos. The only relevant prime is two; the local moment is `(2+(-1)^delta)/3`, and the denominator is `2^delta*delta!`. This gives exactly the positive top coefficient stated in the report.

Put `t=r-delta>=1`. For `s<delta`, the ratio `(r-delta)!/(r-s)!` is the reciprocal of a nonempty product beginning at `t+1`, and is at most `1/(t+1)`. Multiplication of the exact expansion by `(r-delta)!` now yields both conclusions directly:

- Dropping positive lower-order terms and bounding the negative terms gives the stated lower bound involving `C^-_delta`.
- The triangle inequality gives the absolute error bound involving `C^abs_delta`.

The absolute error tends to zero along even `r` at fixed `delta`. The leading coefficient is strictly positive, so the strict threshold `r-delta+1>C^-_delta/b_delta` gives strict positivity, including the case `C^-_delta=0`.

For the coefficient-independent threshold, `A=(p-1)^nu>=1` gives `|j_p| <= (p+A)/(p+1) <= A`. The product of these upper bounds factors by the non-one parts. For each positive part `k`, `prod_(p|k)(p-1) <= rad(k) <= k`. Dividing by the non-one denominator gives `|W(alpha)| <= 1/prod_a(t_a!) <= 1`.

Taking absolute values after grouping can only reduce the bound. There are `p(delta)` excess partitions, and the top one is omitted from both error constants, so even `p(delta)-1` is a bound. The report's simpler `p(delta)` bound is valid. Together with `b_delta >= 1/(3*2^delta*delta!)`, it proves the sufficient threshold

\[
r\text{ even},\qquad r\ge\delta+3\cdot2^\delta\delta!\,p(\delta).
\]

The `+1` in `r-delta+1` makes the desired inequality strict even at the displayed boundary. If the boundary is odd, the next admissible even integer is used. No parity case or boundary case is missing.

For excess zero, the all-one moment is exactly one: the surviving squarefree divisor sum is the normalizing product. Thus `Q_(r,r)=1/r!` for even `r>=2`, as stated.

## Numerical illustration and limits

The report's excess-seven coefficient list agrees with the independently derived grouping. Its one negative grouped coefficient is `-29/155520`; its top coefficient is `1/1935360`. Their ratio is `3248/9`, so the displayed ratio bound gives first sufficient even value `r=368`. The coarse partition-number threshold gives first sufficient even value `29,030,408`. These are sufficient, nonoptimal thresholds. They are compatible with a stronger separate all-even-r excess-seven result and do not claim failure below either threshold.

The certificate implementation checks the finite coefficient construction separately from the prior general-valuation code, retains the source hashes, and labels its finite evidence correctly. Its recorded 271 excess-pattern checks, 24 full-partition comparisons and 29 finite-divisor moment comparisons are supplementary. The universal result follows from the complete finite reduction and inequalities above, not extrapolation from those checks.

The threshold depends on the excess. It does not uniformly control components whose excess grows with the index, and it does not bound the unresolved sum of those components. The original aggregate remainder condition for complete A086811 nonnegativity therefore remains unproved.

No source edits, Lean execution or remote writes were performed by this reviewer.
