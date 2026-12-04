# Mixed-color finite moment recurrence

This module combines clique deletion with the two exact tuple-incidence
identities in `MixedPins.lean`. It concerns a finite graph `G` whose red and
blue graphs are both `k`-clique-free, with `0 < s ≤ k`.

Write `N = |V|`, let `F` and `H` be the actual red and blue `s`-clique
families, and put

\[
A=R(s,k)-1,\qquad B=R(k-s)-1.
\]

For an ordered `q`-tuple `X`, let `R_X` and `B_X` be its all-red and all-blue
common neighborhoods. Define `f_X` and `h_X` as the numbers of members of
`F` and `H` contained in these respective neighborhoods.

## Pointwise deletion estimate

The proved clique-deletion lemma gives

\[
c_X:=|R_X|\le A+f_X,\qquad d_X:=|B_X|\le A+h_X.
\]

These inequalities imply

\[
c_Xd_X\le A(c_X+d_X)+f_Xh_X.
\]

If either neighborhood has size at most `A`, its product is bounded by one
of the two baseline terms. Otherwise write `c_X=A+x`, `d_X=A+y`; deletion
gives `x≤f_X` and `y≤h_X`, and expansion proves the displayed inequality.

## Exact counts and the smaller diagonal threshold

The mixed pin set for `S∈F`, `T∈H` consists of vertices joined in red to
every vertex of `S` and in blue to every vertex of `T`. It has size at most
`B`: a clique of size `k-s` in either color would extend the corresponding
pin clique to a forbidden `k`-clique. Exact finite Ramsey attainment gives
the bound with the smaller *diagonal* Ramsey number.

Counting tuples in these mixed pin sets gives

\[
\sum_X f_Xh_X
 =\sum_{S\in F}\sum_{T\in H}|\operatorname{mixedCommon}(S,T)|^q
 \le |F||H|B^q.
\]

The other exact identities are

\[
\sum_X(c_X+d_X)
 =\sum_v\bigl(d_R(v)^q+d_B(v)^q\bigr)
\]

and

\[
D_q:=\sum_v\sum_w|N_R(v)\cap N_B(w)|^q
 =\sum_X c_Xd_X.
\]

Consequently the proved finite recurrence is

\[
D_q\le A\sum_v\bigl(d_R(v)^q+d_B(v)^q\bigr)+|F||H|B^q.
\]

This expression handles every natural exponent, including zero. For `q>0`,
the additional inequality `a^q+b^q≤(a+b)^q`, together with
`d_R(v)+d_B(v)=N-1`, gives

\[
D_q\le AN(N-1)^q+|F||H|B^q.
\]

The positive-exponent condition on this final sharpening is essential:
at exponent zero the degree-power sum is `2N`.

These finite identities and inequalities do not supply the missing
asymptotic lower bound on `D_q` needed for a Ramsey growth-limit argument.
No convergence or explicit growth-limit value is asserted here.

## Module composition

The import chain is `MixedMoments` → `MixedPins` → `Support`. Consumers that
also need the critical-graph coverage results should use
`CriticalCoverIntegrated`, whose import is the same `Support` module.
This keeps the Ramsey and cloning declarations attached to one module origin.

## Verification

The complete module passed a fresh direct Lean 4.33.1 run with warnings treated
as errors. All eight printed axiom audits use only `propext`,
`Classical.choice`, and `Quot.sound` (the elementary product lemma uses just
`propext` and `Quot.sound`). The source contains no `sorry` or `admit`.

`MixedMoments.receipt.json` contains the exact command, source hash, complete
output, exit status zero, toolchain pins, and dependency receipts. The mixed-pin
dependency was independently rebuilt and accepted immediately beforehand in
the same executor. `MixedMoments.Checkpoint1` preserves the verified source,
log, and receipt. The checked source SHA256 is
`a6aac5147b4832b2a756cba59b7d4cd6f6bab917bb0fe83a24c84ee770128c4e`.
