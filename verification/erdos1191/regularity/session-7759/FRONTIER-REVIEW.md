# Erdős 1191: integration and mathematical frontier

Session: `sess-20261211-2243-7759`. Read-only review archived by the session's
`audit_upstream` agent. Active branch snapshot at archival time:
`71254b777461f7555ec653b137e46e5d8f29d670`.

**Scope.** This records source inspection and mathematical integration analysis,
not a new Lean proof, ownership claim, registered result, or upstream checker
verdict. The historical W9061606 modules below were read but were **not** natively
rebuilt or independently replayed during this review. The separately recorded
session-7759 receipts concern their own exact finite modules. Preserve the
original W96, W9061606, 3727, 6b31, e7c4, polarized-9c42, cca8, and c022 credit.

## 1. Exact residual statement

The registered residual is
`Erdos1191.erdos_1191.parts.i.R2.H1.R3.H1.R1.H2.R1.H2`.
Its defining reduction is:

```text
research/math-fleet/workers/w9061606/h2-intrinsic/reductions/Erdos1191.erdos_1191.parts.i.R2.H1.R3.H1.R1.H2.R1.lean
```

Read it from a sparse checkout using `git show <snapshot>:<path>`. The relevant
definition, with the original natural-number conventions, is:

```lean
def H2 : Prop :=
  ∀ b : ℕ → ℕ,
    (∀ i j x y : ℕ, 0 < i → 0 < j → 0 < b i → 0 < b j →
      (x = b i ∨ x = b i + i) → (y = b j ∨ y = b j + j) →
      x < y → b (y - x) = x) →
    (∀ p q t : ℕ, q ≤ p → p < t → t ≤ 2 * q →
      ∃ c L : ℕ, 0 < c ∧ ∀ H ≥ L,
        H ≤ c * ((Finset.Icc 1 H).filter
          (fun d => d ^ p < (b d) ^ q ∧ (b d) ^ q < d ^ t)).card) →
    ∀ m M U : ℕ, ∃ N ≥ U,
      let S := ∑ i ∈ Finset.Icc 1 N, Nat.sqrt (N / b i)
      m * S < N ∨ M * N < S
```

Failure supplies fixed `m M U` and, at every `N ≥ U`,

\[
N\le mS(N),\qquad S(N)\le MN.
\]

At positive horizons these force positive `m` and `M`. The positive-band
hypothesis adds no independent quantitative margin: the registered sibling H1
already derives every displayed band from the positive lower endpoint mean.
`research/math-fleet/workers/w9061606/h2-dyadic/CriticalReduction.lean`
also expresses the unreduced H2 and its equivalence with this restricted case.

## 2. Existing formal results to reuse

The following exact files are under
`research/math-fleet/workers/w9061606/h2-dyadic/` in the active snapshot:

| File | Relevant declarations and content |
|---|---|
| `EndpointTriangle.lean` | Original `Mark`, `Consistent`, `value`, marked prefixes, interval capacity, and finite endpoint sandwich. |
| `DyadicMass.lean` | `charge`, `mass_bounds`: actual integer square-root weights compare with cumulative dyadic counts within a factor of two. |
| `EndpointScale.lean` | `step`, `code_bounds`: recurrence and the comparison specialized to the original code. |
| `ProfileGrowth.lean` | `prefix_square`, `normalized_count`: rational square growth and inverse count estimates from product bounds. |
| `EndpointCumulative.lean` | `cumulative`: unconditional cumulative mean bounds with explicit integer error terms. |
| `EndpointEscape.lean` | `small_mean`, `large_mean`, `dichotomy`: H2 conclusions under explicit cumulative subsequence assumptions. |
| `CodeEnergy.lean` | `aggregate_energy`, `count_lower`: a uniform Sidon ceiling and critical lower counts from positive lower means. |

Source inspection found substantial overlap with generic finite regularity
arithmetic. Another generic telescoping theorem would not advance the missing
Sidon argument. The session-7759 Std modules provide independently checked finite
support, but their actual-code interfaces still matter.

The current finite packet uses `lemmas/EndpointWeightCore7759.lean`,
`lemmas/EndpointMassLower7759.lean`, `lemmas/EndpointMassUpper7759.lean`,
`lemmas/DyadicShellIdentity7759.lean`, `lemmas/FiniteSquareTelescoping7759.lean`,
and `lemmas/DyadicSquareBridge7759.lean`. Consult their separate receipts for exact
compiler commands, object hashes, axiom audits, and kernel replay. This review
neither extends those receipts to historical modules nor substitutes a narrative
argument for the original registered theorem signature.

The companion mathematical explanations are `ReverseProfile.md`,
`LowerMeanDensity.md`, and `ColoredPatterns.md` in that same directory. The later
6b31 refinement is
`verification/erdos1191/endpoint-gap-involution/sess-20261209-0816-mean-6b31/regularity.md`.
These documents explicitly leave the critical case open.

## 3. Constants and indexing for the new bridge

Write

\[
F_j=\operatorname{population}(b,4^j),\quad
S_j=\operatorname{endpointMass}(b,4^j),\quad
V_j=\operatorname{markWeight}(b,4^j),\quad
C_j=\sum_{i=0}^{j}F_i2^{j-i}.
\]

Here `C_j` is `DyadicShellIdentity7759.cumulative F j`. Its normalized version is
\(T_j=C_j/2^j=\sum_{i\le j}F_i/2^i\). Keep the integer numerator separate from
this normalized quantity.

### Endpoint bounds give the required products

`DyadicMass.mass_bounds` and `EndpointScale.code_bounds` already supply

\[
V_j\le C_j\le2V_j,\qquad
(F_j-1)C_j\le4S_j,\qquad S_j\le F_{j+1}C_j.
\]

This direct cumulative comparison is sharper than combining only the shell
comparison and `2*shell = cumulative + F`.

For `j ≥ 1`, assume the failure bounds at `4^(j-1)` and `4^j`, and `F_j ≥ 2`.
Then

\[
4^{j-1}\le mS_{j-1}\le mF_jC_{j-1},\qquad
C_j=2C_{j-1}+F_j,
\]

so \(4^j\le2mF_jC_j\). Also
\((F_j-1)C_j\le4M4^j\), and \(F_j\le2(F_j-1)\), giving

\[
\boxed{4^j\le2mF_jC_j,\qquad F_jC_j\le8M4^j.}
\]

The eventual two-mark condition needs only one positive endpoint sum. A
contributing positive label `d` has `0 < b d ≤ N`; its distinct marks `b d` and
`b d + d` lie below `2*N`. Monotonicity then gives two marks at every sufficiently
large dyadic horizon. A separate infinite-set development is unnecessary here.

### Common denominator and the interval base

At a fixed final index `K`, `DyadicSquareBridge7759.product F K j` is exactly

\[
P_{K,j}=4^{K-j}F_jC_j.
\]

For `j ≤ K`, the product bounds become
\(4^K\le2mP_{K,j}\) and \(P_{K,j}\le8M4^K\). The power factor is essential;
the bridge does not telescope unscaled `F_j*C_j`.

For `r ≤ K+1`, put

\[
\ell=K+1-r,\quad B=\operatorname{before}(F,K,r),\quad
\Delta=C_K^2-B^2.
\]

The already proved `horizon_difference_bounds` applies with the natural bounds
\(L=4^K\mathbin{\mathrm{div}}(2m)\) and \(U=8M4^K\), yielding

\[
\boxed{\lfloor4^K/(2m)\rfloor\ell\le\Delta\le16M4^K\ell.}
\]

To retain the exact lower constant without a floor or rational cast, the useful
small arithmetic specialization would telescope the lower inequalities after
multiplication by `2*m`:

\[
4^K\ell\le2m\Delta,\qquad\Delta\le16M4^K\ell.
\]

This specialization is a proposed integration statement, not a new theorem
proved in this review. For `r ≥ 1`,
\(B=2^{K-r+1}C_{r-1}\). Normalizing the proposed exact version gives

\[
\ell/(2m)\le T_K^2-T_{r-1}^2\le16M\ell.
\]

The initial square is at **`r-1`**, because the interval includes index `r`.
For `r=0`, `before` is zero; for `r=K+1`, the interval is empty and both sides
vanish. These estimates recover `T_K` of order `sqrt K`, and the product bounds
recover `F_K` of order `2^K / sqrt K`. They produce regularity, not contradiction.

## 4. Smallest useful integration scopes

First check for an existing actual-code assembly before claiming more work.
If absent, the following are concrete interfaces, not additional assumptions.

1. **List/Finset identification.** Identify
   `EndpointWeightCore7759.endpointMass` with `EndpointTriangle.value`, the
   positive marked List with the original marked Finset, their length/cardinality
   and weight sums, and `cumulative (fun j => population b (4^j)) k` with
   `EndpointScale.aggregate b k`. Preserve the original `Mark`, consistency,
   positive-label enumeration, and `Nat` zero-denominator convention.
2. **Actual product certificate.** From failure bounds on the original endpoint
   sums, prove the boxed product inequalities above, including the shifted scale
   and two-mark condition. This supplies the hypotheses of the generic argument
   instead of assuming them again.
3. **Finite regularity assembly.** Combine that certificate with the interval
   bound and retain its initial square and denominator multiplier. Reuse
   `ProfileGrowth.normalized_count` if working in the historical Mathlib setup.

These are engineering completion steps toward a usable regularity result. They
do not establish nonexistence of a regular critical Sidon profile.

## 5. The unresolved mathematical obstruction

The scalar bounds permit
\(F(x)\asymp\sqrt{x/\log x}\). No contradiction follows from proving those
bounds more cleanly. The inspected source leaves two explicit frontier points.

**Cumulative escape.** `EndpointEscape.small_mean` needs `SmallSubsequence b`.
No inspected theorem supplies that hypothesis for every residual code.
`CodeEnergy.aggregate_energy` proves
\(C_k^2\le4168(k+1)4^k\), so its alternative `LargeSubsequence` cannot be a
universal escape mechanism for consistent codes. This ceiling on cumulative
growth does not itself bound every individual normalized endpoint mean.

**Weighted incidence versus isolation.** Read
`verification/erdos1191/endpoint-gap-involution/sess-20261209-1418-polarized-9c42/polarized.md`.
Its weighted incidence argument requires an offset exponent
\(\kappa>(v-\alpha)/2>(v-1)/2\). The available isolation estimate at an output
scale `H^r`, with `r ≤ v`, requires an exponent below `(r-1)/2`. These ranges
do not overlap. Positive weighted mass on many original-gap horizons therefore
does not yet contradict the output-horizon budget.

The subsequent formal theorem is
`lemmas/LocalHorizonCriterionC022.lean`, especially `local_horizons`.
Its explicit numerical `test` remains a hypothesis. The guides
`verification/erdos1191/local-horizons/session-c022/README.md` and
`verification/erdos1191/profile-obstruction/session-c022/README.md` explain the
improved local allowance and the failure of the older coarse allowance. Neither
supplies the actual low/remote lower statistics with sufficient slack or resolves
the offset mismatch. A new mixed-neighbor budget or multiscale argument is needed.

## 6. Primary references and logical status

The zero-liminf assertion
\(\liminf_x F(x)\sqrt{\log x/x}=0\) is Erdős 1191(i), **not** the established
classical bound. The original source is Paul Erdős, *A Survey of Problems in
Combinatorial Number Theory*, Annals of Discrete Mathematics 6 (1980), 89–115:
[original PDF](https://users.renyi.hu/~p_erdos/1980-03.pdf).
Printed page 98, PDF page index 9, was inspected visually. It states a positive
lower bound for `limsup a_k/(k² log k)` and asks whether that limsup is infinite.
It supplies the problem, not the missing contradiction.

The cited classical presentation is András Balog,
[Additive Combinatorics, Theorem 2.5](https://www.renyi.hu/~balog/ACcourse/LectureNotesNew.pdf),
printed pages 14–15. The theorem and its block/Cauchy proof were inspected. It
proves `liminf F(x)/sqrt(40*x/log x) ≤ 1`, a finite positive constant bound.
It does not force zero. The [maintained problem page](https://www.erdosproblems.com/1191)
still identifies the zero-liminf question as open in the retrieved record.

The earlier W96 endpoint comparison was also read at its exact source:
[WEIGHTED-ENDPOINT-CRITERION.md, commit 2294e8447f09ed968ae7aa61fc046f9b162974b2](https://github.com/tharunekam/math-work/blob/2294e8447f09ed968ae7aa61fc046f9b162974b2/research/lefttosolve/Erdos1191.erdos_1191.parts.i/w96/gen4/peak-tradeoff/WEIGHTED-ENDPOINT-CRITERION.md).
It explicitly leaves the universal small-mean assertion open. It is a research
derivation, distinct from a registered native verification receipt.

As a bare statement, excluding all-scale regular critical Sidon profiles is a
restricted-case obstruction, weaker than the full zero-liminf conjecture. Earlier
registered compactness/transport reductions make that restriction sufficient in
this chain. The band hypothesis does not close it, and none of the primary
references inspected here supplies the needed exclusion. Future work should
preserve this distinction when reporting finite milestones or selecting claims.

## 7. Correction: the original-code critical count band already exists

A later read-only review by session `sess-20261211-2243-7759` at snapshot
`b88a43d7221b16a418e3092a1d6753304579b126` found that the source inventory
above omitted W9061606's `UniformCounts.lean`. The earlier discussion must not
be read as saying that only the generic `ProfileGrowth.normalized_count`
is available or that a new count-regularity proof is mathematically missing.

All four files below are in
`research/math-fleet/workers/w9061606/h2-dyadic/`. Write
`C k := EndpointScale.count b k` and `S N := EndpointTriangle.value b N`,
with the original `EndpointTriangle.Consistent b` hypothesis.

- `CodeEnergy.count_lower` proves
  `4^k ≤ 1042*m^2*(k+1)*(C (k+1))^2` from the single lower mean
  `4^k ≤ m*S (4^k)`.
- `UniformCounts.critical_upper` proves
  `k*(C k)^2 ≤ (1067008*m^2*M^2+1)*4^k` when
  `2*(J+1) ≤ k`, all lower means hold from index `J`, and
  `S (4^k) ≤ M*4^k`.
- These are actual-code estimates, not abstract profile hypotheses.
  Applying the first at `k-1` gives the matching lower estimate
  `4^k ≤ 4168*m^2*k*(C k)^2` on the same late range.
  Thus the two-sided critical band is already formalized through the existing
  estimates. A conjunction wrapper would only package their conclusions.
- `UniformTail.all_cutoffs` and `SymmetricPopulation.all_cutoffs` already use
  `UniformCounts.fixed_jumps`, `UniformCounts.critical_upper`, and
  `CodeEnergy.count_lower` in their actual-code arguments.

| Original file | Immutable Git blob |
|---|---|
| `CodeEnergy.lean` | `7deaab874052a9207b7889246c068af268102535` |
| `UniformCounts.lean` | `10752232d95eedaa4e63abc858f74d49d60f8822` |
| `UniformTail.lean` | `ef40962b10a1acf2e4d5d7d23d410d9671876824` |
| `SymmetricPopulation.lean` | `05f90b83622f579424d30eff914a586cb479179a` |

The historical `CodeEnergy.receipt.json` and `UniformCounts.receipt.json`
record Lean 4.33.1 compilation on Mathlib `0df444a` and named standard-axiom
reports; their recorded source hashes match the inspected immutable sources.
This discovery is source/receipt inspection, not a fresh compiler or independent
kernel replay and not an official upstream acceptance claim.

The new session-7759 finite certificate preserves the exact initial-prefix
square and provides a separate reusable integral interval interface. Its
verification does not establish a missing contradiction. Do not spend another
claim re-proving generic regularity or adding a count conjunction wrapper.
The genuine remaining obstruction is excluding an actual consistent Sidon code
with this persistent critical band, or supplying the currently unproved
subcritical-tail/mixed-incidence hypothesis used by the existing conditional
escape theorems. Preserve all W96 and W9061606 attribution.

