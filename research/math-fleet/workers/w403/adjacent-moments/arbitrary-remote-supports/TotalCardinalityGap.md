# A large moving gap forces unequal total cardinalities

Let \(S,T\) be the full ordinary and exceptional supports in a positive affine family for the registered adjacent-support question. Write \(K=2^A\) for its lower moving terminal and \(g\ge20\) for the moving terminal gap. Set
\[
  \ell=\bigl||S|-|T|-2\bigr|,\qquad
  y=\min(K,g+\ell-4).
\]
Then
\[
       (g-2)\log_2 y < g+3+A+\ell\log_2(4K/y).
\]
This controls the difference of the *full* cardinalities. In particular:

* If \(|S|-|T|\) is fixed, then \(g\le(\ell+1+o(1))\log K/\log\log K\) along increasing orders, with the constant in this asymptotic independent of speed and height.
* If \(g=K^{\theta+o(1)}\), \(0<\theta<1\), then \(\ell\ge(\theta/(1-\theta)+o(1))g\). If \(\log g/\log K\to1\), the same inequality gives \(\ell/g\to\infty\).
* If \(g\ge\epsilon K/\log_2K\) for a fixed \(\epsilon>0\), then \(\bigl||S|-|T|\bigr|\gg_\epsilon K\). The earlier [stationary-mass result](StationaryMassAndGap.md) bounds both stationary populations at this scale; this theorem separately bounds the difference between total populations.

The statements concern affine families, at either orientation. They do not exclude an isolated collision.

## Proof

Let \(t,v\) be the smaller- and larger-terminal stationary counts and \(r=t-v\). The [known ordering](StationaryCountOrdering.md) gives \(r\ge g+2\) and both counts are even. When the smaller terminal is ordinary the difference of moving cardinalities, ordinary minus exceptional, equals \(2-g\); it equals \(g+2\) in the other orientation. Thus in both cases \(\ell=r-g\ge2\), while the actual full difference is \(2+\ell\) for the smaller ordinary terminal and \(2-\ell\) for the smaller exceptional terminal. In particular a full ordinary support larger by at least four forces the smaller terminal to be ordinary. The [congruence obstruction](OrdinaryTerminalCongruences.md) then requires odd \(A\).

Put \(\{a,b\}=\{0,2\}\), with \(a\) on the smaller terminal. The ratio \(T_0\) in the [normalized count comparison](StationaryCountGrowth.md) is \(2^H K\) times a quotient of two products, where \(H=\nu_2((g-1)!)+a-1\le g\). The numerator has \(\ell\) factors at most \(K+t-1\), and the denominator has \(g+\ell+a-b\) factors at least \(v+1\). We have \(T_0>e^{-2}>1/8\). The stationary count comparison \(t\le2v+5\) gives \(v+1\ge r-4\ge y\). In particular
\[
  \frac{K+t-1}{v+1}\le2+\frac{K+2}{v+1}
    \le 2+\frac{K+2}{y}<\frac{4K}{y},
\]
because \(y\le K\) and \(K>2\). Consequently
\[
             y^{g-2} < 2^{g+3}K(4K/y)^\ell .
\]
Taking logarithms proves the claim.

For a direct lower bound on the discrepancy put
\[
 B=(g-2)\log_2(g-4)-g-A-3,\qquad B'=\min(B,K).
\]
Whenever \(B'>0\),
\[
                \ell\ge\frac{B'}{2\log_2(4K/B')}.
\]
Indeed \(y\ge g-4\) and \(y\ge\min(K,\ell)\). If \(\ell\ge K\) the conclusion holds at once. Otherwise \(B'<\ell\log_2(4K/\ell)\) (with a weak inequality if needed). Write \(u=B'/\ell\). If \(u\ge4\), then \(u<\log_2(4K/B')+\log_2u\le\log_2(4K/B')+u/2\). For \(u<4\), use \(\log_2(4K/B')\ge2\). If \(g\ge\epsilon K/A\) then \(B'\gg_\epsilon K\) for large \(K\), giving the third assertion.

For the power-law regime use \(y\ge g-4\) in both sides of the logarithmic inequality to obtain
\[
  \ell\bigl(A+2-\log_2(g-4)\bigr)
       >(g-2)\log_2(g-4)-g-A-3 .
\]
For fixed \(\ell\), the same inequality gives \(g\log_2g\le(\ell+1+o(1))A\) whenever \(g\to\infty\); bounded \(g\) already satisfies the first assertion. Inverting \(x\log_2x\) completes the proof.

[Exact integer comparison on both orientations and both sides of \(v=K\)](verify-total-cardinality-gap.py) · [Replay result](total-cardinality-gap-check.json)
