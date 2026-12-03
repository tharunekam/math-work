# A scalar endpoint lemma for MO 121687

This is a mathematical argument for one specialization, not a proof of the full
coefficient conjecture. It concerns the endpoint with one low variable and
`n - 1` equal high variables. The formulas and large-`n` bounds below are exact;
the remaining finite values must be paired with an exact finite receipt before
calling the scalar lemma complete.

Put `h = n - 1`, and let the variables on the right be independent:

\[
 X=n\operatorname{Bin}(2h,1/n),\qquad
 Y=2h\operatorname{Bern}(1/2)+2\operatorname{Bin}(h,1/2).
\]

Both means are `2h`. Write `C_W(t) = E[(W-t)_+]` and
`a = ((n-1)/n)^(2n-2)`. Since `X` is supported at multiples of `n`,
`C_X` is linear between those multiples, while `C_Y` is convex. Therefore
`C_X-C_Y` is concave on each such interval, and it suffices to check interval
endpoints. Since `0 <= Y <= 4h < 4n`, only `t = n, 2n, 3n` are nontrivial.
For `t <= 0` the call functions agree; for `t >= 4h`, `C_Y(t)=0`.

Let `Z ~ Bin(h,1/2)`. Direct calculation gives

\[
\begin{aligned}
 C_X(n)&=n-2+na,\\
 C_X(2n)&=-2+4na,\\
 C_X(3n)&=n(9-1/h)a-n-2,\\
 C_Y(n)&=(2n-3)/2+E[(Z-n/2)_+],\\
 C_Y(2n)&=(n-3)/2+2^{-h},\\
 C_Y(3n)&=E[((n-4)/2-Z)_+].
\end{aligned}
\]

For example, the first three probabilities of `Bin(2h,1/n)` are
`a`, `2a`, and `(2-1/h)a`, respectively, which proves the three formulas for
`C_X` by adding the lower-tail correction to `E[X]-t`.

## Proof for every n >= 32

The elementary finite binomial estimate

\[
 (1+1/h)^h\leq\sum_{j=0}^{h}\frac1{j!}\leq\frac{11}{4}
\]

implies `a >= 16/121`. For the second inequality, the terms from `j=2`
onwards are bounded by the geometric series
`(1/2) sum_{r>=0}(1/3)^r = 3/4`.

Symmetry and Cauchy--Schwarz give

\[
 E[(Z-h/2)_+]=\tfrac12 E|Z-h/2|
 \leq \tfrac12\sqrt{\operatorname{Var}(Z)}
 =\sqrt h/4\leq n/16.
\]

The final inequality follows from `16(n-1) <= n^2`, valid here. Both positive
parts in the formulas for `C_Y(n)` and `C_Y(3n)` are bounded by this centered
positive part. Also `2^-h <= 1/4`. Hence

\[
\begin{aligned}
 C_X(n)-C_Y(n)
 &\geq 135n/1936-1/2>0,\\
 C_X(2n)-C_Y(2n)
 &\geq 7n/242-3/4>0,\\
 C_X(3n)-C_Y(3n)
 &\geq 231n/1936-2>0.
\end{aligned}
\]

For the third bound, `(23-16/h)/121 >= 22/121` because `h >= 31 >= 16`.
All three final rational expressions are positive already at `n=32` and
increase with `n`. Thus `X` dominates `Y` in convex order for every `n >= 32`.

## Connection with endpoint coefficients

The common homogeneous degree is `D=2n(n-1)`. The random exponent of the
single low variable on the two normalized sides is distributed as `X` and
`Y`, respectively. The coefficient of `z^(D-d) u^d` after substituting
the other `n-1` variables by `z+u` is the expectation of
`binom(D-X,d)` or `binom(D-Y,d)`.

For nonnegative integral `k`, the sequence `binom(k,d)` has nonnegative
second differences (the difference is `binom(k,d-2)` with the usual zero
convention, and the cases `d=0,1` are immediate). Its piecewise-linear
interpolation is therefore convex. Reflection `k -> D-k` preserves
convexity, so the scalar convex order proves all endpoint coefficients
nonnegative in this range.

The scalar convex order fails at `n=3` (at `t=3`), even though the original
polynomial coefficient inequality holds there. Therefore this sufficient
condition cannot replace the separate small-case proof.

## Status and limitations

- Large-`n` endpoint argument: derived above, not Lean formalized.
- Finite range `4 <= n <= 31`: use the team's exact scalar stop-loss receipts;
  the existing all-suffix scan was reported to cover `4 <= n <= 30`.
- Full multivariable MO 121687 conjecture: still open within this work.
- No assertion about positivity away from this endpoint follows solely from
  this scalar lemma.
