# Independent review of the reverse count law and the first-pole cap

Two independent readers, including the integrator, reviewed the exact proof in
`REVERSE_COUNT_FIRST_POLE_CAP.md` (Git blob
`86765e380a0c43c2e64cbf3fba7443cd66c923ad`). Both found the argument complete
for its stated scope. The underlying `REVERSE_COUNT_PROCESS.md` is an exact
binomial translation of the physical queue, not an approximation of its
terminal law.

## Scope and quantitative statement

For integer \(m>n\ge k\ge2\), put \(\eta=1-n/m\). The actual natural
matching numerator is nonzero throughout the closed complex disk
\[
n|1-u|\le\eta^2/20.
\]
With \(z_0=v/(v-n/m)\), \(v=nu/k\), and the physical no-death
reference \(H_0\), its holomorphic normalization obeys
\[
\left|F/(H_0z_0^k)-1\right|\le(2/9)k/m.
\]
Inside the conjectured disk this proves nonvanishing of the original integral.
At the first pole and beyond it, the statement uses the continued numerator
and the continued normalized transform. It does not assert a finite
moment-generating integral at a pole.

When \(n/k\) is bounded and \(n/m\) stays below one by a fixed amount,
the radius is a positive constant times \(1/k\). For nearly equal dimensions
this bound can be weaker than the existing \(1/(5k^2)\) cap; the valid
regions may be combined. The result covers the saturated case \(n=k<m\),
but not equal board dimensions.

## Checks of the exact representation

The normalized endpoint moments \(q_{s,l}\) obey the original physical
row recurrence. Their binomial transform
\(Z_{s,d}=\sum_{l\le d}\binom dlq_{s,l}\) gives all three reverse
transitions, including the \(d=s\) endpoint where the unavailable
predecessor has coefficient zero. The full terminal value is \(Z_{k,k}\);
no death count is discarded.

For real \(0<u<1\), exchangeable U lifetimes have ordered spacings with
positive rates \(\lambda_s=n-k+s(1-nu/k)\).
Independent V clocks have positive rate \(nu/k\). Conditioning on the first
event gives exactly the reverse recurrence and the stated additive reward.
Positive discounted pivots ensure finiteness by induction over the finite
triangle. The common-cutoff representation remains integrable when
\(1-nu/k\le0\), because \(\lambda_k=n(1-u)>0\).
Complex values are defined through the rational recurrence, not through a
complex probability measure.

## Checks of the cap argument

1. With \(a=n|1-u|\), \(B=(n-k)/k\), \(e=k-s\), and \(w=v-n/m\),
   the identities
   \(\lambda_s=Be+(s/k)n(1-u)\) and
   \(D_{s,d}=\lambda_s+d(w+e/m)\) are exact.
   On the stated cap, \(v,w\ne0\), \(|w/v|\le1\), and
   \(\Re D_{s,d}>0\) for every \(d\ge1\).
   Thus every integral used to expand a reciprocal pivot is legitimate,
   including points outside the original unit disk.

2. Dividing by \(z_0^d\) gives residual
   \(h_{s,d}=-ed/m-\lambda_s(d/s)(n/m)/v\).
   Subtracting the constant solution produces a triangular inhomogeneous
   recurrence with zero boundary at \(d=0\). The finite path expansion has
   at most \(2k\) jumps.

3. Replace U jump coefficients by a genuine uniform-deletion process of
   rate \(|\lambda_s|\), and use independent per-label V rates \(|w|\).
   The remaining coefficient \(|w/v|\) is at most one.
   The difference between this real total rate and \(\Re D_{s,d}\)
   is at most \(4a\); hence the exact complex path sum is bounded by
   the real occupation integral with weight \(e^{4at}\).
   This comparison assumes neither a logarithm nor prior nonvanishing.

4. The U process is independent of all V lifetimes. Conditional on its
   history, \(d(t)\) is binomial with parameters \(s(t)\) and
   \(e^{-|w|t}\). This remains true after extending U beyond the
   boundary \(d=0\). The stopped U-death count has rate at most \(a+Be\),
   so \(\mathbb E e(t)\le at e^{Bt}\) and
   \(\mathbb E[|\lambda_s|1_{s>0}]\le ae^{Bt}\).
   Retaining the tagged survival factor yields an integrable error
   even near the first pole.

5. The remaining decay is
   \(\rho=|w|-B-4a\ge\eta-5a\ge3\eta/4\).
   The source integral is at most
   \[
   (ak/m)(\rho^{-2}+2\rho^{-1})
      \le (k/m)(4/45+2\eta/15)\le(2/9)k/m<1.
   \]
   All constants hold on the closed cap. Multiplying by the nonzero
   \(d>0\) natural pivot factors then proves numerator nonvanishing;
   the potentially singular no-death factors cancel exactly.

## Reproducible evidence

The integrator ran the complete pinned companion script with Python 3.12.16
and SymPy 1.14.0. Exact Gaussian-rational arithmetic passed 504 quantitative
margins, 10,332 triangular identities, 432 independent backward physical
event-flow comparisons, and 72 first-pole values. Arguments include both
real sides of the pole and nonreal points. Comparisons outside the
integral's convergence domain concern rational continuation.

[REVERSE_COUNT_CAP_REPLAY.json](REVERSE_COUNT_CAP_REPLAY.json) records the
source hashes, exact command, stdout and exit status zero. These finite
checks corroborate identities and normalizations; the analytic bounds above
establish the universal cap. No Lean verdict or official acceptance is
claimed. The unrestricted radius-one problem remains open.
