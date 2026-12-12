# Isolation after the finite numerical assembly

Session: `sess-20261211-2239-0366`.

**Status: source inspection and mathematical reconnaissance only.** This note
does not assert a Lean verdict, a new ownership claim, a proof of isolation,
registered H2/root completion, or a publication result. The numerical-assembly
candidate has its own independent hosted gate. No frozen proof source was
changed for this review.

Original dependencies were inspected at
`f1741d46df71efeb21c63c00227de8857a11f7b3`. Preserve W96/W9061606, 3727,
6b31, 19c7, b52e, e7c4, polarized-9c42, cca8, c022, 7759, l8f5, and all
earlier attribution.

## 1. Exact source boundary

The following are existing sources, not new claims made by this note.

| Source at the baseline | Git blob | Relevant content |
| --- | --- | --- |
| `verification/erdos1191/endpoint-gap-involution/sess-20261209-1418-polarized-9c42/polarized.md` | `8b01385612a3b2f2c7fe9aa51c23486c80192356` | Weighted collision equations (38)--(43), exact long transport, and the fixed-exponent isolation gap. |
| `verification/erdos1191/endpoint-gap-involution/sess-20261209-1216-polynomial-b52e/polynomial.md` | `d203ba79f03453619a4b831cd3ab212cf8fb23e6` | Truncated closure bound (33) and band-specific neighbor charge (34), including common upper endpoints. |
| `verification/erdos1191/endpoint-gap-involution/sess-20261209-0816-mean-6b31/regularity.md` | `339182926e6cd1d38c4933830a39a8bc26e754ed` | Critical profile and weighted band distribution from the original two-sided means. |
| `lemmas/CoarseHorizonObstructionC022.lean` | `b841efdd13ddae46a1c68679dbfb3721a748ce72` | `test_requires_weight` applies to **any** proposed allowance and forces `2*F < W`. |
| `lemmas/LocalHorizonAllowanceC022.lean` | `54bee06cd2847cb23e5fb24012288e988fe18103` | Exact `allowance_iff`, including the allowance itself. |
| `lemmas/LongMixedWeightC022.lean` | `7800ee95b7f6cb6065e13b5486391ef2583efc35` | Already proved exact weight-preserving, injective long-pair transport. |
| `research/math-fleet/workers/w9061606/h2-dyadic/UniformCounts.lean` | `10752232d95eedaa4e63abc858f74d49d60f8822` | Actual-code `critical_upper` and `fixed_jumps`. |
| `verification/erdos1191/regularity/session-7759/FRONTIER-REVIEW.md` | `f76439aaf2544d93b40992d0bd6b3a4af2e73918` | Exact residual statement, original-code interfaces, and the correction preventing duplicate regularity work. |

The immediate preceding numerical analysis is
`verification/erdos1191/low-annular/session-0366/NUMERICAL_ASSEMBLY_REVIEW.md`,
SHA256 `93a67f958d11aeeb6ea5b06d86519faa79011bf29ee3f557bd21d6ab933052a2`.
This review also inspected the exact original `LocalHorizonCriterionC022`,
`ProfileHorizonBridgeC022`, and released l8f5 remote-annular interfaces.

## 2. Fixed exponents still cannot overlap

With low marks in `[H^alpha,H]` and remote marks in `[H^u,H^v]`, the sharper
critical-profile estimate in polarized-9c42 requires

\[
\kappa>(v-\alpha)/2
\]

for the available weighted collision lower bound. At a transported output
scale `H^gamma`, where `gamma <= v`, the existing isolation charge requires

\[
\kappa<(\gamma-1)/2\le(v-1)/2.
\]

Thus changing fixed exponents or reducing the present collision radius does
not produce an overlap: the gap is at least `(1-alpha)/2`. The current
cardinality-times-cap estimate for `V` is weaker still. Re-proving exact long
transport cannot affect this comparison; that transport is already formalized.

## 3. A narrow low band cannot use the current local test

Consider the distinct proposal

\[
P=A\cap[H e^{-u},H],\qquad L=\log H,
\]

where `u` may be constant or grow like `log log H`. Under the actual critical
upper profile, summation over physical logarithmic shells gives the following
upper bound. In the asymptotic comparisons below, retain `D^2=H` as in the
assembly, so the original floor proxies on this support also compare with
`D/sqrt(a)` within fixed factors.

\[
W=\sum_{a\in P}\operatorname{proxyWeight}(D,a)
 =O\!\left(D\frac{u+1}{\sqrt L}\right).
\]

There is an obstruction before choosing any radius. The existing theorem
`CoarseHorizonObstructionC022.test_requires_weight` yields `W > 2*F` for a
passing original test, under the actual marked-bin geometry and positive
radius. It is not restricted to the old coarse choice of `F`.

For the current local allowance, `D <= allowance D U s`: substitute `X=D`
in `LocalHorizonAllowanceC022.allowance_iff`, since

\[
D^2\le D^2+8D^2U(s+1).
\]

Consequently the **current local test requires `W > 2*D`**, independently
of the collision radius. A band with `u=o(sqrt(log H))`, including both
suggested narrow widths, cannot satisfy that requirement for large `H`.
This is an application of an existing necessary test condition, not a
counterexample to the desired horizon conclusion.

Two changes would therefore be required before the narrow-band proposal can
even be tested mathematically:

1. A sharper allowance using actual late-scale regularity, rather than the
   universal allowance that is always at least `D`.
2. A localized horizon budget. The original test charges the term `J+1`
   with `J` equal to the full horizon exponent, of order `log H`. Upper
   marks confined to this low band occupy only `O(u+1)` assigned
   fourth-power horizons. That localization must be proved and incorporated
   into the budget; it is not achieved by changing numerical parameters in
   the current theorem. The existing finite concentration framework should
   be reused wherever it already permits an explicit horizon set.

Likewise, shrinking the band makes its endpoint mass shrink. An `o(N)`
isolation loss alone is insufficient when the proposed positive mass is
itself `o(N)`. A future argument must retain the relevant band-relative
mass or sum compatible estimates over many bands.

## 4. The logarithmic endpoint remains after granting those changes

The calculation in this section is conditional on a genuinely improved
allowance/packing argument. It assesses the **strength of the available
statistics and charge**, not a necessary lower bound on the actual offsets.

Keep `1 < gamma < 2`, let the top remote scale be `N=H^gamma`, and restrict
remote marks to `[N exp(-v),N]`. Assume `u,v=o(L)`, with both widths at least
a fixed sufficiently large constant. That restriction lets the original
critical profile and fixed-jump estimates supply lower counts on the
required intervals; no unproved uniform density on arbitrarily short
physical intervals is being assumed.

The useful sizes from those estimates are

\[
\begin{aligned}
W&\asymp D u/\sqrt L, &
V&\ll D^2 e^{u/2}/\sqrt{HL},\\
n&\ll\sqrt N/\sqrt L, &
Z&\gg H v/L.
\end{aligned}
\]

Here `Z` is the second moment of the original length-`H` remote bins.
Its lower estimate follows by the same disjoint-window Cauchy argument as
the released remote theorem. Localizing the remote outputs changes the
guarantee from `Z` of order `H` for fixed power-width annuli to `H*v/L`.
One must not keep `Z` of order `H` after restricting to a constant-factor
remote band.

Write `R=sqrt(N/H)`. With `Q` of order `H/K`, the resulting guaranteed
upper estimate for the diagonal/main ratio is of size

\[
\frac{Q n V}{W^2 Z}
\ll \frac{R}{K}\frac{L e^{u/2}}{u^2v}.
\tag{A}
\]

On the other hand, b52e's exact charge (34), at an output horizon `N'`, has
leading term

\[
2K F_A(H)\sum_{a\in A\cap[H e^{-u},H]}\sqrt{N'/a}
\ll K\sqrt{N'H}\,u/L.
\]

To make this an `o(N')` loss uniformly over output horizons comparable to
`[N exp(-v),N]`, the available sufficient condition is

\[
\frac K R\frac{u e^{v/2}}L\longrightarrow0.
\tag{B}
\]

The exact transported lower boundary is `N exp(-v)-H`; subtracting `H`
and rounding to a fourth-power horizon change only fixed comparison factors
in this regime, since `N exp(-v)/H` tends to infinity.

The common-upper-endpoint term of (34) and the truncated closure term (33)
do not improve (B). For these sublogarithmic widths and polynomially
subquadratic remote scales, the common-upper term is smaller at the
candidate radii. The leading nonzero-upper-difference charge is the
relevant boundary.

To obtain a vanishing diagonal estimate from (A) and a vanishing isolation
estimate from (B) by these bounds would require an asymptotic interval
between

\[
\frac{L e^{u/2}}{u^2v}
\quad\hbox{and}\quad
\frac{L e^{-v/2}}u.
\]

The ratio of the first expression to the second is

\[
\frac{e^{(u+v)/2}}{uv}\ge\frac{e^2}{4}>0
\qquad(u,v>0),
\]

because `exp(x/2)/x` is minimized at `x=2`. It cannot tend to zero.
For constant widths, both conditions meet at

\[
K\asymp\sqrt{N/H}\log H.
\]

If the remote annulus keeps fixed power width so that `Z` is of order
`H`, the collision threshold indeed drops to `sqrt(N/H)` for constant
low width. Its outputs then span a fixed range of powers of `H`, and
isolation must also cover the smaller output scale. This restores a power
gap. Restricting the outputs to the top band restores the lost `log H` in
`Z`, as above.

Band-dependent radii have the same per-band tradeoff. On constant-width
remote pieces put `K_j=sqrt(N_j/H)*L*lambda_j`. The two displayed controls
are proportional to `1/lambda_j` and `lambda_j`, respectively. They cannot
both vanish on the same pieces. For common positive averaging weights,
Cauchy gives `(sum omega_j lambda_j)*(sum omega_j/lambda_j) >=
(sum omega_j)^2`, so averaging alone supplies no missing margin. This does
**not** exclude a new correlation or multiscale selection theorem with
additional structure; such structure is precisely what the present estimates
do not provide.

The inspected older notes explicitly record the fixed-exponent gap. Their
mentions of shrinking bands concern interpolation or endpoint-tail estimates;
they do not supply the localized logarithmic margin calculated here. This
endpoint calculation is a new assessment of that proposal, not a retry of
the fixed-exponent argument or a claimed impossibility theorem for all routes.

## 5. A concrete useful OPEN interface

No inspected existing module gives the following actual-code, variable-width
upper mass estimate. It would be useful for constructing a genuinely sharper
local allowance and for formalizing the narrow-band obstruction. It would
**not** close isolation on its own.

Let `A = 1067008*m^2*M^2 + 1`, exactly the coefficient of the unchanged
`UniformCounts.critical_upper`. A proposed contract is:

```lean
theorem actual_annular_proxy_mass_upper
    (b : ℕ → ℕ) (code : Erdos1191.EndpointTriangle.Consistent b)
    (m M J i j D : ℕ) (hij : i ≤ j)
    (late : 2 * (J + 1) ≤ i + 1)
    (lower : ∀ k ≥ J,
      4 ^ k ≤ m * Erdos1191.EndpointTriangle.value b (4 ^ k))
    (upper : ∀ k ≥ J,
      Erdos1191.EndpointTriangle.value b (4 ^ k) ≤ M * 4 ^ k) :
    i * (∑ a ∈ LowAnnularWeightBridge0366.annulus b i j,
      AssignedProxyWeightCCA8.proxyWeight D a) ^ 2 ≤
        4 * (1067008 * m ^ 2 * M ^ 2 + 1) * (j - i) ^ 2 * D ^ 2
```

This is an unimplemented target, with no new profile or desired-statistic
premise. It allows arbitrary natural `D` and empty annuli.

The finite derivation is specific. Partition the original annulus into its
disjoint shells `(4^t,4^(t+1)]`. If `X_t` is a shell's proxy mass, finite
Cauchy and the original pointwise inequality
`a * proxyWeight D a ^ 2 <= D^2` give

\[
4^tX_t^2\le \operatorname{count}(t+1)^2D^2.
\]

Apply `critical_upper` at `t+1`, use `i <= t+1`, and cancel the positive
factor `4^t` to obtain `i*X_t^2 <= 4*A*D^2`. A second finite Cauchy over
the `j-i` shells gives the proposed result. This keeps both exact shell
endpoints and the original floor proxies.

Combined with the existing necessary test condition and `F>=D`, this would
give the precise necessary width condition `i < A*(j-i)^2` for the current
local test at positive `D`. A further actual forward-window specialization
could cover `(a,4^s*a]` by at most `s+1` physical shells above the cutoff and
give a bound of the form `i*X^2 <= 4*A*(s+1)^2*D^2`. A useful replacement
allowance would therefore scale like `D*(s+1)/sqrt(i)`, rather than the
current universal `D*sqrt(s+1)`.

That is a concrete finite regularity-to-local-statistics target, distinct
from re-proving regularity, appending a count conjunction, or duplicating
long-pair transport. Before any claim, check the current shared branch for a
new owner or implementation. Even after such an allowance and a localized
horizon budget, section 4 leaves a genuine endpoint correlation problem.
The next step that would resolve the registered residual must improve the
diagonal/packing or mixed-neighbor charge using structure not present in
these scalar bounds; no such improvement is proved here.
