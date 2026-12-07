# Finite algebraic supersolution for the reverse count cap

The fixed cap in [REVERSE_COUNT_FIRST_POLE_CAP.md](REVERSE_COUNT_FIRST_POLE_CAP.md)
has a proof entirely by finite triangular comparison.

Use the notation of that manuscript. Put \(L_s=|\lambda_s|\), \(W=|w|\),
\(r=d/s\), \(e=k-s\), \(q=\theta/|v|\), \(\kappa=k/m\), and
\(\rho=W-B-4a>0\). At \(d=0\) put all potentials equal to zero. Define
\[
\alpha=(\kappa+Bq)/\rho,\qquad
\beta_0=a(\alpha+q)/(\rho+B),\qquad
V(s,d)=r(\alpha e+\beta_0).
\]
All these quantities are nonnegative.

The real comparison row has uniform U-deletion rate \(L_s\) and per-label
V-deletion rate \(W\). Direct substitution, without introducing a process,
gives
\[
Qr\le-Wr,\qquad Q(er)\le L_s r-Wer.
\]
For \(s\ge2\), a uniform U deletion preserves the average of the ratio
\(d/s\), so its contribution to \(er\) is exactly \(L_s r\).
At \(s=d=1\), extinction only decreases these two quantities. The V row
contributes exactly the two displayed negative terms.

Since \(L_s\le a+Be\),
\[
-(Q+4a)V\ge (\kappa e+qL_s)r\ge |h_{s,d}|.
\]
The first inequality follows from the exact factorization
\[
(\rho+B)(\alpha e+\beta_0)-L_s\alpha-(\kappa e+qL_s)
=(\alpha+q)(a+Be-L_s)\ge0.
\]
The original complex coefficients have moduli bounded by the real row
rates, and \(\Re D\ge\text{total rate}-4a\). Thus
\[
\Re D_{s,d}\,V(s,d)\ge
  \sum_{\text{successors}}|\text{complex coefficient}|\,V+|h_{s,d}|.
\]
The pivots have positive real parts on the cap. Induction on \(s+d\)
therefore gives \(|R_{s,d}-1|\le V(s,d)\) from the zero boundary at \(d=0\).

At the initial state,
\[
V(k,k)=\beta_0
=a\left[\frac{\kappa}{\rho(\rho+B)}+\frac q\rho\right]
\le a\kappa(\rho^{-2}+2\rho^{-1})\le(2/9)\kappa<1.
\]
This recovers the entire fixed-cap theorem, including its continued natural
numerator statement. An independent reader checked the extinction boundary,
the drift factorization, and the use of \(\Re D\), which may exceed a
negative comparison-rate bound without causing a problem.

## Formalization checkpoint

`lean/QueueReverseBarrier.lean` contains a checked formalization of the
complex one-row comparison, induction on the whole finite triangle, exact
deletion identities, drift factorization, and numerical \(2/9\) margin.
The source contains no proof placeholders. All ten named theorems compile
with clean stdout under pinned Lean 4.33.1 and Mathlib, and all ten transitive
axiom audits contain only `propext`, `Classical.choice`, and `Quot.sound`.
The [raw receipt](reverse-barrier-lean-receipt.json) records the exact compiler
and audit command arguments, source hash, pin commits, and exit status zero.
The [root review](REVERSE_BARRIER_LEAN_REVIEW.json) and
[runner log](reverse-barrier-lean-log.txt) preserve the artifact provenance.
The bridge from these generic lemmas to the specific physical reverse row
is still to be formalized, so this is not yet a Lean-verified physical cap theorem.

The existing pinned Lean/Mathlib workflow is configured to compile this
single new independent module and audit all ten named theorems. Previous
full physical and dimension builds and their immutable receipts remain
unchanged. This is an auxiliary formalization, not an official catalog
submission or completion of the unrestricted conjecture.
