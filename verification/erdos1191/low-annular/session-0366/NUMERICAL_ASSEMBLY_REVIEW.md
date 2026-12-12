# Finite numerical assembly review for the actual low and remote annuli

**Status: READ_ONLY_MATHEMATICAL_INTEGRATION_REVIEW.**

Session: `sess-20261211-2239-0366`. Reviewer: the session's `audit_prs` agent.
Recorded at the parent's explicit request after the read-only integration
review. This document creates no new ownership claim, Lean declaration,
native acceptance, registered-target verdict, upstream submission, or
leaderboard claim. It is a mathematical derivation and inventory for a
future separately claimed and checked assembly. The current low-annular
proof sources remain under their existing verification scope.

Original mathematical and formalization credit remains with W96/W9061606,
3727, 6b31, 4c82, e7c4, polarized-9c42, cca8, c022, 7759, l8f5, and the
other original authors. The explicit finite parameter choices and slack
allocation in this review are the contribution of session 0366. No original
source, theorem statement, mean definition, mark predicate, or proxy is
replaced.

## 1. Outcome and verification boundary

The actual low-annular proxy-mass lower bound and the actual remote-annular
second-moment lower bound are mathematically sufficient to satisfy the
existing strict local-horizon numerical test. Explicit finite parameter
choices give the certificate

\[
16\,\mathrm{LHS}\le 11\,\mathrm{RHS},\qquad
0<\mathrm{RHS}.
\]

Thus the test is strict. This uses only additional finite estimates derived
from the original marked sets and constructive proxies. No desired mass,
prescribed count profile, per-bin remote population, unproved numerical
slack, or asymptotic critical-density estimate is assumed.

This certificate has not been implemented or compiled in Lean in this
review. The main missing formal work is a direct cardinality-times-cap
bound on the actual low second moment, exact interface instantiation, and
finite arithmetic assembly. No new shell-partition or geometric-sum
module is needed. The existing isolation obstruction remains after that
work. The parent independently identified the simpler V bound below;
this record incorporates that improvement to the initial review.

Source context when this note was prepared:

- Durable public source checkpoint:
  `4814af0e54fb3f3e0c97651857e3084202331979`, tree
  `16cc79cacdd990a0296a96df03604e36ecf99cc0`. This is the parent's
  connector-equivalent publication of the locally reviewed checkpoint.
- The remote packet is marked PROVED and RELEASED in the ledger at
  `877b8a3aab889bbeb9ba58e59d75d9b565e9a877`. Its exact verified source
  commit is `1479ff5ffb8741354e51a9968bccec5f3e0b8f78`, run
  `48904754493`, job `150404660371`. This review read the public contract
  at the release commit; it does not replace the packet's independent
  compiler/artifact authentication.
- The low-annular candidate originally reviewed had main source SHA256
  `cb8a5617aafce3f8f95593492024173bdc60f7a2c8ca24e51bf879ace8a448df`
  and bridge SHA256
  `4f381c3d8c06b3ce54fd560203965bde766e40feae916733bc48c9f0e886e460`.
  Their genuine hosted gate and any diagnostic repairs are recorded
  separately by the parent. This document does not assert that those
  original candidate bytes passed a native gate.

## 2. Original hypotheses and notation

Let `b : Nat -> Nat` satisfy the original
`Erdos1191.EndpointTriangle.Consistent b`. Write `mu` for the lower-mean
multiplier, to distinguish it from the parameter called `m` in c022's
test, which is a lower bound for the physical low marks.

Assume the original eventual dyadic mean bounds

\[
4^j\le\mu\,\mathrm{value}(b,4^j),\qquad
\mathrm{value}(b,4^j)\le M\,4^j
\quad(j\ge J).
\]

The lower inequality at any eligible index implies `0 < mu`. Enlarge the
upper cap across its finite initial segment to a fixed natural `U >= 1`
such that

\[
\mathrm{value}(b,4^j)\le U4^j\quad\text{for every }j.
\]

For example, the exact finite choice

\[
U=1+M+\sum_{e<J}\mathrm{value}(b,4^e)
\]

works: early values are bounded by the finite sum and `4^e >= 1`, while
late values use `M <= U`. A future Lean assembly must check this elementary
extension rather than silently strengthen the original premise.

Use the released theorem
`Erdos1191.RemoteAnnularSecondMomentL8f5.remote_annular_second_moment`
with these original means to obtain fixed `w, R0` with `0 < w` and
`J + 1 <= R0`. Its conclusion, with actual bins and the original prefix,
is

\[
n4^k\le16672\mu^2(r+nw)Z
\quad(k\le r,\ R_0\le r).
\]

Define positive natural constants

\[
C=4{,}268{,}032\mu^2,
\qquad B=100{,}032\mu^2w,
\qquad T=25{,}600\,UCB^2.
\]

The symbol `B` here is a scalar constant. It is distinct from the function
`B i` naming a remote-bin origin in c022's theorem.

## 3. Aligned finite parameters and actual sets

Choose a positive multiple of `8*w`,

\[
h=8w\ell\ge\max(2T,8J,R_0),
\qquad t=w\ell=h/8.
\]

Such multiples exist above every fixed natural threshold. Use the following
exact parameters; no rounding of the physical exponents is required.

| Quantity | Exact choice |
| --- | --- |
| Low annulus exponents | `i = 7*t`, `j = h = 8*t` |
| Physical horizon | `H = 4^h` |
| Proxy scale | `D = 2^h` |
| Collision radius | `K = D = 2^h` |
| Low set | `P = LowAnnularWeightBridge0366.annulus b (7*t) (8*t)` |
| Minimum physical low mark | `m_cut = 4^(7*t) + 1` |
| Remote exponent start | `r_remote = 10*t` |
| Remote exponent top | `top = 12*t` |
| Number of jump windows | `n_windows = 2*ell` |
| Remote ambient prefix | `A = markPrefix b (4^(12*t))` |
| Remote bin index set | `I = Finset.Ico (4^(2*t)) (4^(4*t))` |
| Remote bin | `R z = A.filter (fun x => z*H < x /\ x <= (z+1)*H)` |
| Remote-bin origin function | `origin z = z*H` |

The remote parameters match the public interface exactly, since
`10*t + (2*ell)*w = 12*t`. The bin exponent differences are
`10*t-h = 2*t` and `12*t-h = 4*t`.

Define the exact c022 statistics from these sets:

\[
\begin{aligned}
W&=\sum_{a\in P}\operatorname{proxyWeight}(D,a),\\
V&=\sum_{a\in P}\operatorname{proxyWeight}(D,a)^2,\\
M_{\mathrm{cut}}&=\operatorname{proxyWeight}(D,m_{\mathrm{cut}}),\\
N&=\sum_{z\in I}|R_z|,\\
Z&=\sum_{z\in I}|R_z|^2.
\end{aligned}
\]

These are the same `W,V,M,n,Z` that occur in
`ProfileHorizonBridgeC022.test`, with its low horizon index `J` instantiated
as `h` and its physical minimum parameter `m` as `m_cut`.

The low-set and remote-bin geometric premises follow from the original
definitions: all points are marks; low marks lie in `[m_cut,H]`; remote
bins are half open intervals of length `H`; their origins are at least
`H`; and distinct such bins are disjoint. The l8f5 partition theorem
identifies their total population with the actual remote annulus. These
facts still require checked Lean instantiation in the future assembly.

## 4. The two main lower bounds

The current low theorem
`LowAnnularProxyMass0366.low_annular_proxy_mass` gives

\[
t^2D^2\le66688\mu^2(8t)W^2.
\]

The width condition holds because `h >= C`: indeed
`66688*mu^2*(8*t) <= t^2` is implied by
`t >= 533504*mu^2`, equivalently `h >= C`. The chosen `h >= 2*T`
implies this condition. The finite lower-mean premise holds because
`7*t >= J`.

Cancelling `t > 0` and multiplying by eight yields

\[
\boxed{hD^2\le CW^2}.
\]

The released remote estimate gives

\[
(2\ell)H\le16672\mu^2(12w\ell)Z.
\]

Cancelling `2*ell > 0` yields

\[
\boxed{H\le BZ}.
\]

Thus, with `S = W^2*Z`,

\[
\boxed{hD^2H\le BC\,S}.
\]

Both `W^2` and `Z` are positive: their displayed lower bounds have positive
left sides and positive finite coefficients. Hence `S > 0`.

The constants are exact:

\[
64\cdot66688=4{,}268{,}032,
\qquad6\cdot16672=100{,}032.
\]

## 5. Upper statistics from the original code and weights

### 5.1 Remote population

The actual disjoint bins partition a subset of the actual prefix at
`4^(12*t)`. Sidon prefix capacity therefore gives

\[
\boxed{N\le2\cdot2^{12t}}.
\]

This is an upper bound on the total original population, not an assumed
uniform bound on each remote bin. The public c022 prefix theorem
`ProfileHorizonBridgeC022.sidon_profile` supplies the required capacity
after checking the unchanged mark/consistency transport.

### 5.2 Pointwise low cap

`AssignedProxyWeightCCA8.proxy_weight_upper` implies

\[
4^{7t}M_{\mathrm{cut}}^2
\le m_{\mathrm{cut}}M_{\mathrm{cut}}^2
\le D^2=4^{8t}.
\]

Cancellation of the positive power gives

\[
\boxed{M_{\mathrm{cut}}^2\le4^t=2^{2t}}.
\]

### 5.3 Low proxy second moment: a direct bound suffices

Every `a` in `P` satisfies `4^(7*t) < a`. The unchanged proxy upper bound
therefore gives, pointwise,

\[
4^{7t}\operatorname{proxyWeight}(D,a)^2\le D^2=4^{8t},
\qquad \operatorname{proxyWeight}(D,a)^2\le2^{2t}.
\]

Equivalently, the public `ProfileHorizonBridgeC022.proxy_cap` bounds each
proxy by `M_cut`, after checking `m_cut <= a`. Sidon prefix capacity gives
`P.card <= 2*2^(8*t)`. Summing the constant squared cap gives

\[
V\le |P|\,2^{2t}
\le (2\cdot2^{8t})2^{2t}.
\]

Thus the sufficient bound is simply

\[
\boxed{V\le2\cdot2^{10t}}.
\]

There is no shell partition, finite geometric sum, or critical-density
upper estimate in this primary route. Although weaker as a function of
`t` than the initial review's shell bound, it gives a smaller usable error
coefficient at the deliberately generous exponent margins chosen here.

### 5.4 Exact proposed public V contract — not implemented here

The following is a proposed future public statement, with its full natural
domain and no extra density, population, or mean premise. The displayed
declaration has no proof body because this review does not create a Lean
theorem or claim acceptance.

```lean
theorem annular_proxy_second_moment_le
    (b : ℕ → ℕ)
    (code : Erdos1191.EndpointTriangle.Consistent b)
    (i j K : ℕ) (hij : i ≤ j) (hjK : j ≤ K) :
    (∑ a ∈ LowAnnularWeightBridge0366.annulus b i j,
      (AssignedProxyWeightCCA8.proxyWeight ((2 : ℕ) ^ K) a) ^ 2) ≤
        2 * (2 : ℕ) ^ j * (4 : ℕ) ^ (K - i)
```

It includes `i = j`, `i = 0`, and all zero endpoints allowed by the stated
ordering. The proof is just the original proxy cap for each point,
`P.card <= 2*2^j`, and a constant finite sum. This can be an inline or
private assembly helper rather than a separate module; the displayed
contract specifies precisely the needed general inequality without
claiming a future public API or ownership. The choice `i=7*t`,
`j=K=8*t` gives the bound above.

### 5.5 Optional sharper estimate, not required for the assembly

The initial review also derived the stronger-in-exponent estimate

\[
V\le8\cdot2^{2K-i}\quad(i\le j\le K).
\]

For a physical shell `(4^e,4^(e+1)]`, its cardinality is at most
`2*2^(e+1)` and each squared proxy is at most `4^(K-e)`. Summing over
`i <= e < j` gives

\[
V\le4\sum_{e=i}^{j-1}2^{2K-e}\le8\cdot2^{2K-i}.
\]

Existing horizon-index fiber machinery in `ProxyShellBudgetC022` could
support a later proof. This sharper estimate is optional research
information only. It is not an input to the constants or numerical
certificate below, and no new shell-square obligation should be created
for this assembly merely to obtain it.

## 6. Exact bin count and the diagonal/short-gap error

The definition is

```text
WeightedSumsetLowerC022.binCount L K = (L + K) / (K + 1).
```

For `H = K^2` and `K >= 1`,

\[
2H-1+K=(2K-1)(K+1).
\]

Therefore

\[
\boxed{Q=\operatorname{binCount}(2H-1,K)=2K-1},
\qquad Q\le2K,
\qquad QK\le2H.
\]

Let

\[
E_0=Q\big((N+2K)V+2(N+K)KM_{\mathrm{cut}}^2\big).
\]

The previous bounds give these four termwise estimates:

| Term | Upper bound |
| --- | --- |
| `Q*N*V` | `8 * 2^(30*t)` |
| `Q*2*K*V` | `8 * 2^(26*t)` |
| `Q*2*N*K*M_cut^2` | `8 * 2^(30*t)` |
| `Q*2*K^2*M_cut^2` | `4 * 2^(26*t)` |

All four exponents are at most `32*t`, and `D^2*H = 2^(32*t)`. Thus

\[
\boxed{E_0\le28D^2H}.
\]

The minimal arithmetic threshold for the next displayed estimate is now
`h >= 112*B*C`. Retain the earlier safe threshold
`h >= 2*T >= 304*B*C`; it implies `112*D^2*H <= S` without changing any
later constants. Hence

\[
\boxed{4E_0\le S}.
\]

This uses only finite power comparison and arithmetic. It does not rely
on an unformalized assertion that an error eventually becomes negligible.

## 7. The local allowance consumes at most one quarter

Set

\[
s=\left\lfloor\frac{h}{2T}\right\rfloor,
\qquad F=\operatorname{allowance}(D,U,s).
\]

The exact existing definition is

\[
F=\left\lfloor
\frac{D+\lfloor\sqrt{D^2+32D^2U(s+1)}\rfloor}{2}
\right\rfloor.
\]

Use `LocalHorizonAllowanceC022.allowance_le_simple` in its proved form,

\[
F\le D\big(2+\lfloor\sqrt{8U(s+1)}\rfloor\big).
\]

For `a=U*(s+1) >= 1`, elementary square comparison gives
`(2 + sqrt(8*a))^2 <= 25*a`. Thus a safe finite bound is

\[
\boxed{F^2\le25UD^2(s+1)}.
\]

This estimate does not move a floor before multiplication or use the
already disproved coefficient `1 + floor(sqrt(...))`. A future Lean proof
can establish the coarse square bound directly in natural arithmetic.

Since `h >= 2*T` and `s = h / (2*T)` using natural division,
`T*(s+1) <= h`. Using the exact identity

\[
25{,}600=25\cdot32^2,
\]

we obtain

\[
\begin{aligned}
C(32BF)^2
&\le25\cdot32^2UCB^2(s+1)D^2\\
&=T(s+1)D^2\\
&\le hD^2\\
&\le CW^2.
\end{aligned}
\]

Cancel `C > 0`, then compare natural squares:

\[
\boxed{32BF\le W}.
\]

The close-scale term is `E1 = 4*Q*K*W*F`. It satisfies

\[
E_1\le8HWF,
\qquad32BHWF\le HW^2\le BW^2Z.
\]

After cancelling `B > 0`,

\[
\boxed{4E_1\le S}.
\]

## 8. Threshold choice and strict slack

Choose

\[
p=1,
\qquad q=512BC,
\qquad r_{\mathrm{good}}=
\left\lfloor\frac{h}{512BCU}\right\rfloor.
\]

Then `p <= q*U`, and `r_good >= 1` follows from the chosen lower bound on
`h`. Let the exact threshold bracket be

\[
\theta=(h+1)+(qU-1)(r_{\mathrm{good}}-1).
\]

Natural division gives `q*U*r_good <= h`, so

\[
\theta\le2h+1\le3h.
\]

The threshold contribution in the actual test is
`E2 = 16*Q*K*D^2*theta`; unlike `E0` and `E1`, it already contains the
numerator/denominator dependence through `theta`. Therefore

\[
E_2\le96hD^2H.
\]

Since `h*D^2*H <= B*C*S` and `q=512*B*C`,

\[
\boxed{16E_2\le3qS}.
\]

The complete left and right sides of the exact test are

\[
\begin{aligned}
\mathrm{LHS}
 &=Q\left(q\big((N+2K)V+2(N+K)KM_{\mathrm{cut}}^2+4KWF\big)
          +16KD^2\theta\right)\\
 &=qE_0+qE_1+E_2,\\
\mathrm{RHS}&=qW^2Z=qS.
\end{aligned}
\]

The three estimates prove

\[
16\,\mathrm{LHS}
\le4qS+4qS+3qS
=11\,\mathrm{RHS}.
\]

Since `RHS > 0`, this implies `LHS < RHS`. This is exactly
`ProfileHorizonBridgeC022.test` at the actual chosen parameters.

The useful output is the restricted-fiber conclusion of
`LocalHorizonCriterionC022.local_horizons`, not merely the corresponding
full endpoint mean. It yields a positive number proportional to `h` of
actual occupied horizons, at threshold `1/(512*B*C)`, for actual separated
participating low pairs counted once. The restricted conclusion contains
the information needed by the weighted-incidence route.

## 9. Required original-definition transport and API inventory

Inspection finds the same definitions on both sides:

- `Erdos1191.EndpointTriangle.Consistent` and
  `EndpointGapInvolution.Consistent` both have the original endpoint-code
  consistency quantifiers.
- `Erdos1191.EndpointTriangle.Mark` and `EndpointGapInvolution.Mark`
  both mean an endpoint of a represented positive cell.
- `Erdos1191.EndpointTriangle.value` and
  `AssignedHorizonMassCCA8.endpointMass` are both
  `sum d in Icc 1 N, Nat.sqrt (N / b d)`.
- The low source already uses the unchanged
  `AssignedProxyWeightCCA8.proxyWeight`.

These observations make direct unfolding/definitional transport plausible;
they are not a substitute for checking the exact import/module setup and
elaborating those transports in Lean. No stronger consistency predicate,
different generating set, altered endpoint value, or replacement proxy
may be introduced.

| Required input | Existing source/API | Remaining use |
| --- | --- | --- |
| Actual low mass | `lemmas/LowAnnularProxyMass0366.lean`, `low_annular_proxy_mass` | Instantiate at `i=7*t`, `j=K=8*t`, verify its gate separately. |
| Actual low set and proxy sum | `lemmas/LowAnnularWeightBridge0366.lean`, `annulus`, `proxyMass` | Retain literal original sets/weights. |
| Actual remote second moment | `lemmas/RemoteAnnularSecondMomentL8f5.lean`, `remote_annular_second_moment` | Instantiate `k=8*t`, `r=10*t`, `n=2*ell`. |
| Remote geometry and population | `lemmas/RemoteAnnularPartitionL8f5.lean` | Use exact bin partition, cardinality, disjointness and original prefix. |
| Sidon prefix capacity | `lemmas/ProfileHorizonBridgeC022.lean`, `sidon_profile` | Derive the remote total and actual low-set cardinality. |
| Proxy pointwise capacity | `lemmas/AssignedProxyWeightCCA8.lean`, `proxy_weight_upper`; alternatively `ProfileHorizonBridgeC022.proxy_cap` | Derive `M_cut^2`, the pointwise low square cap, and V by a constant finite sum. |
| Exact local allowance | `lemmas/LocalHorizonAllowanceC022.lean`, `allowance`, `allowance_le_simple` | Prove the safe square cap and `32*B*F <= W`. |
| Exact bin count | `lemmas/WeightedSumsetLowerC022.lean`, `binCount` | Check `Q=2*K-1` under `H=K^2`. |
| Strict scalar test | `lemmas/ProfileHorizonBridgeC022.lean`, `test` | Assemble the displayed `16*LHS <= 11*RHS`. |
| Restricted and full horizon conclusion | `lemmas/LocalHorizonCriterionC022.lean`, `local_horizons` | Supply actual marked geometry and global dyadic cap. |

The new proof obligations are therefore finite and identifiable: the
direct cardinality-times-cap V estimate, exact set/type transports,
parameter arithmetic, and final instantiation. There is no required new
shell-square module. These obligations remain unclaimed by this review.
A future owner must freshly audit the shared ledger before claiming any
such scope.

## 10. Isolation remains a distinct mathematical obstruction

The choices above correspond to physical exponents

\[
\alpha=7/8,\qquad u=5/4,\qquad v=3/2,
\qquad K=H^{1/2}.
\]

After the existing long transport, output horizons have order `H^gamma`
with `gamma` in `[5/4,3/2]`, while both lower endpoints are at most `H`.
The existing isolation argument requires an offset exponent strictly below

\[
\frac{\gamma-1}{2}\le\frac14.
\]

The guaranteed radius exponent `1/2` does not meet that condition.

Even optimizing the radius in the primary statistic estimates leaves a
gap. For `K = H^kappa`, the direct bound
`V <= 2*D^2*H^(1/2-alpha)` makes the current diagonal-error estimate,
relative to the main lower bound, scale as

\[
\frac{H^{v/2+1/2-\alpha-\kappa}}{h}
=\frac{H^{3/8-\kappa}}{h}.
\]

It is controlled at `kappa >= 3/8` by these direct bounds, while the
available isolation range is below `1/4` even at the largest remote
horizon. The optional sharper shell estimate from section 5.5 improves
this sufficient-control threshold to `(v-alpha)/2 = 5/16`, still leaving
an exponent gap of `1/16` above `1/4`. That optional improvement is not
needed to pass the numerical test at our chosen `kappa = 1/2`.

These are limitations of the available upper estimates and proof
strategy, not necessary lower bounds on the actual offsets and not
counterexamples to the registered theorem. A stronger statistic, an
offset-reduction argument, or stronger isolation might change them.

The separation `s` above is a small positive proportion of `h`. Its
positivity supplies meaningful logarithmic separation of low endpoints,
but does not shrink the collision radius. Positive restricted endpoint
mass must not be mistaken for the missing long-output isolation
contradiction.

The detailed prior mathematical boundary is retained in
`verification/erdos1191/endpoint-gap-involution/sess-20261209-1418-polarized-9c42/polarized.md`,
especially its section 4. The coarse-allowance obstruction and the
floor-too-early counterexample also remain valid and unchanged.

## 11. What this note does and does not record

The coefficient identities and slack fractions were checked by elementary
integer/rational arithmetic during review. The identities and full
derivation are displayed above; such arithmetic checks are not Lean
acceptance receipts. No local Lean execution, new compilation, kernel
replay, source mutation, workflow mutation, ledger claim, commit, or push
was performed for this review. The only requested write is this Markdown
record.

The exact pending boundary is: the finite numerical assembly is supported
by the derivation above and awaits a separately owned, exact-source Lean
implementation and gate; isolation, registered H2/root completion,
official stock acceptance, publication, and leaderboard credit remain
unasserted.
