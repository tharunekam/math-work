# Independent review of the sharp dyadic defect criterion

**Result: PASS for the ordinary algebra, exact source normalization, and stated scope.**

Reviewer: `/root/integrality_review`. The report under review is `SHARP_DYADIC_CRITERION.md`, SHA256 `a24a7cfaff8d525b152d7522734eaac7ab92d6ac2a0508ad5b10dcac4743c96e`. This reviewer did not author or modify it.

## Source and notation

I read the full earlier two-adic transfer source locally and independently fetched its exact public repository version at commit `9ce33c73cbe0b4175331ca7e02b642dc1fcd199f`; the connector returned Git blob `a9867301ec8eafb699661d9b81582566fd1931ef`. Its definition of `A_n(t)` is the odd-divisor normalized average and its `F_n(t)` is the complete even-order average. Therefore substituting `t=1` gives precisely the chain recurrence used in the new note:

\[
f_0=a_0/3,\qquad f_j=a_j-a_{j-1}/3+f_{j-1}/2.
\]

There is no confusion with the source's differently named all-even-part block. The degree-one boundary is zero for both sequences, so `m=1` is included without adding a constant-term correction. The source recurrence is polynomial-valued, which also supports the separately qualified coefficientwise-order observation.

## Algebra and sign certificates

With `h_j=f_j-a_j/3` and `delta_j=a_j-a_(j-1)/4`, direct substitution gives

\[
h_j=\frac12h_{j-1}+\frac23\delta_j.
\]

The initial value is zero. Iteration gives exactly the weighted finite sum in the note. Multiplying by the positive factor `3*2^j` yields

\[
3\,2^j f_j=2^j a_j+2\sum_{k=1}^j2^k\delta_k.
\]

This checks both the factor of two and the exponent orientation in the sign certificate. Likewise, the comparison with `a_j/3` is equivalent to nonnegativity of the weighted defect sum. These are genuine equivalences at each endpoint; individual defects can be negative. The empty sum at `j=0` is handled correctly.

Under `a_0>=0` and the quarter-dilation lower bound, induction proves all `a_j>=0`, while each defect is nonnegative by definition. The positive weighted formula then proves `f_j>=a_j/3>=0`. The actual odd-base and dyadic inequalities are premises of this sufficient criterion, not conclusions established for the cyclotomic averages.

## Sharpness

For `a_j=c^j` with `a_0=1` and `0<=c<1/4`, put `x=2c`. Substitution into the chain formula gives

\[
3\,2^j f_j=3x^j+\sum_{k=1}^{j-1}x^k-1
=\frac{(2-3x)x^j+2x-1}{1-x}.
\]

The denominator is positive and the numerator is eventually negative. The note's convergence argument is valid. An explicit alternative is to choose any positive integer `j` satisfying

\[
2^j>\frac2{1-4c}.
\]

Indeed, `0<=x<1/2` and `2-3x<=2` imply `(2-3x)x^j <= 2*2^(-j) < 1-2x`, which gives a strictly negative numerator. Such a `j` exists by the unboundedness of powers of two. For `c=0`, negativity already occurs at `j=1`. This confirms sharpness for the entire stated real range, without extrapolation from rational examples.

At `c=1/4`, all defects vanish and the claimed equality is exact. For every `c>=1/4`, the proposed lower bound preserves nonnegativity and implies the quarter bound, proving the other direction of the threshold assertion.

I also independently recomputed the targeted rational witness `a=(1,1/5,1/25)`, obtaining `f=(1/3,1/30,-1/100)`, and checked the two weighted defect certificates. This is an abstract recurrence counterexample; the note correctly does not assert these are actual cyclotomic values.

## Scope

The note, script, and exact algebra result agree on the limited conclusion: a useful sharp sufficient condition and an equivalent endpoint certificate derived from an existing recurrence. There is no proof here of the actual odd-base or quarter-dilation inequalities, no full sign solution, and no Lean claim. This review does not independently replay or approve the separate existing-table calculation in `EXISTING_RANGE_CHECK.md`; that calculation is outside the requested algebra review.
