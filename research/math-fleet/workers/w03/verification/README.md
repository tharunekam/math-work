# w03 integrality helper verification

This is a narrowly scoped, push-triggered Lean check for exactly five fixed
helper profiles in the A086811 integrality work. It runs in
`tharunekam/open-math-agents`, on `research/math-fleet/w03`, without changing w10
or using the official catalog checker. It has no dispatch, schedule, PR, comment,
merge, ownership, or repository-write operation. All five profiles use the same
workflow, queue, pinned compiler, and existing w03 dependency cache.

The reviewed source versions are immutable w03 commits:

- Weighted divisor pairing/parity: `2f6caf1cedb2354f3fe5e8d928e6814dfdf1cc1f`.
  This version already passed [hosted run 46352524179](https://github.com/tharunekam/open-math-agents/actions/runs/46352524179)
  with all four required axiom reports. Reuse that evidence for unchanged bytes.
- Missing odd prime: `d06251525cb5d593b7674485f152f2745f2ec46b`.
  This version passed the hosted kernel check with all six required reports.
  The exact accepted request is retained in
  `tests/missing-prime-accepted-request.json`; reuse its evidence for unchanged bytes.
- Partition contribution: `b8c823f7dd65c71dedaedf9b90aa5f4abb2044c9`.
  This version passed [hosted run 46356228050](https://github.com/tharunekam/open-math-agents/actions/runs/46356228050)
  with all six required reports. The accepted request is retained in
  `tests/partition-accepted-request.json`; reuse that evidence for unchanged bytes.
- Combined finite-product parity and normalized cyclotomic units:
  `f2186a9f4f06462b26ed42fde9238d51ec8f5e8d` passed
  [hosted run 46359815106](https://github.com/tharunekam/open-math-agents/actions/runs/46359815106)
  with all eighteen required reports. The accepted request is retained in
  `tests/finite-product-accepted-request.json`. The v2 fixed contract and its
  verification identity remain unchanged; the old failed fourth guard remains
  rejected. Reuse accepted evidence for unchanged bytes.
- General integrality: the new `general-integrality/GeneralIntegrality.lean`
  source embeds the exact accepted fourth source and seven exact source tails
  for coefficient transport, rational normalization, and the generic `n >= 5`
  endpoint. The new component checkpoint is
  `983d9dfe128cf9366c12c53253beff03a6e43473`. Its `ASSEMBLY.json` records each
  component's immutable provenance and byte-preserving transformation. The
  first combined source at `8e6b971fde2d3825175cf55e0a48ad4f263394b6` was
  rejected by actual run `46361946577`. This second candidate contains exactly
  the three reviewed compiler-directed repairs: the natural antidiagonal lemma
  namespace, an explicit polynomial coefficient expression before rewriting,
  and two explicit positive-index simplifications. Their exact component
  checkpoint is `c1b6927866f61f3fd9ea8bb7ce9b636074f83081`. The source statements and
  entire raw guard remain unchanged. The corrected combined source is immutable
  at `d9103ed09e840b236eb2a711eb3f76a130ea5e91`. The actual `request.json`
  binds those exact source and guard bytes for the diagnosed-error retry.
  `request.template.json` remains deliberately invalid until an actual source
  commit and valid request label are supplied for any future request.

| File under `research/math-fleet/workers/w03/runs/20261130T035409Z/integrality/` | SHA256 |
| --- | --- |
| `WeightedDivisorParity.lean` | `0fe5d165f51f6fd95c7337b87066c4a64ee55f8ffdc1a26c81923500aa8e5e6a` |
| `WeightedDivisorParityGuard.lean` | `3bf37b9a83049d5a7d43f3681a87f4fc859a03c21906252ca19d0b28d93315d1` |
| `MissingOddPrime.lean` | `b39957107c4d88ba5770ae3aad7b55709c2027ffd94d60c73c34d297c491cb37` |
| `MissingOddPrimeGuard.lean` | `605bd1ec50263ebb579f1a6866cb128e01690dc0caa3e9840e73e30977ea7c38` |
| `partition-contribution/PartitionContributionParity.lean` | `572d07c0e9fab5196f0560efb17b1e2fa278637453d488216a417016beb27a0c` |
| `partition-contribution/PartitionContributionParityGuard.lean` | `c17c994d75a6262a13e035bd315cbbdbd9e019e205cc71285e0c164b6b6355b2` |
| `finite-product/FiniteProductParity.lean` | `9005d17e355eb927b7df4f0c281e294a74d7576d4358caddbf37e198b9ee62e6` |
| `finite-product/FiniteProductParityGuard.lean` | `53ecb442c4d5e26d43fb25c51cc935700b4e69d270ab5f6d8425fecea122cab6` |
| `general-integrality/GeneralIntegrality.lean` | `516f1545f4b0a98b4b864b74b851f948c226f319d2d8005fa944b08e54ecbf7c` |
| `general-integrality/GeneralIntegralityGuard.lean` | `5c9d4c8df62039f01a6dbee07cbfb2f3ee20d25772cff5a3bcb39b17d83c80ed` |

The request binds the exact repository, commit, paths, SHA256, Git blob identities,
and theorem list. Each profile is selected by its exact helper path; its guard
path, guard SHA256/Git blob, and complete ordered theorem list are hard-coded in
the runner. A request cannot mix profiles, select an arbitrary namespace, add a
sixth helper, or weaken a statement. The four accepted request schemas and
verification identities remain unchanged. Their exact
successful requests are retained as compatibility fixtures under `tests/`.

## What a successful result means

The weighted-divisor profile checks exactly two source theorems:

- `A086811Review.weighted_divisor_pairing`: the complete weighted divisor sum
  factors by `p + 1` under the stated vanishing/pairing hypotheses, without an
  oddness hypothesis.
- `A086811Review.weighted_divisor_sum_even`: the same weighted sum is even when
  the prime is odd.

The missing-prime profile checks exactly three source theorems:

- `A086811Review.sum_odd_primes_gt`: for `n ≥ 5`, the sum of the odd primes at
  most `n` exceeds `n`.
- `A086811Review.sum_distinct_prime_divisors_le`: the sum of any finite set of
  distinct prime divisors of a positive natural number is at most that number.
- `A086811Review.exists_odd_prime_not_dvd_parts`: a finite indexed family of
  positive natural numbers with total at least five has an odd prime at most
  the total that divides none of its parts. The prime can depend on the family;
  repeated part values at distinct indices are allowed.

The partition-contribution profile checks exactly three new source theorems:

- `A086811Review.mobiusQuotient_mul_prime`: the extended Möbius quotient
  changes sign when multiplying by a prime absent from the quotient index and
  the positive part size; both nondivisor cases are included.
- `A086811Review.mobiusQuotient_eq_zero_of_sq_dvd`: a prime square in the
  divisor forces that exponent to vanish when the positive part is coprime to
  the prime.
- `A086811Review.partition_contribution_weighted_sum_even`: for positive
  occupied part sizes and multiplicities with total `n >= 5`, the weighted
  divisor sum of the symmetrized contribution is even when `M > 0` contains
  every odd prime at most `n`. The prime can depend on the partition.

The composition embeds only unchanged same-project dependency bodies: the
accepted w03 helpers and pinned w07 `ParityPairing`/`PartitionAlgebra` sources.
`ASSEMBLY.json` binds each original and embedded body, byte range, and hash.
These declarations are dependencies of the new composition; they are not
reported again as newly checked standalone results. The new guard expands
the literal divisibility conditional and actual Möbius function.

The fourth profile checks exactly nine new source declarations in two related
scopes. Its first five declarations establish the finite polynomial endpoint:

- `A086811Review.coeff_prod_finite_monomial_sum` extracts a coefficient from
  the actual finite product as a sum over bounded multiplicity tuples.
- `A086811Review.coeff_symmetrized_finite_product` gives the corresponding
  expansion for the sum of the two products.
- `A086811Review.symmetrizedContribution_filter_pos` removes exactly the
  multiplicity-zero indices, whose two factors both equal one.
- `A086811Review.indexed_partition_contribution_weighted_sum_even` permits
  arbitrary positive indexed weights, repeated weights, and zero multiplicities.
- `A086811Review.finite_product_coefficient_weighted_sum_even` combines those
  statements into parity of the weighted degree-n coefficient sum for the two
  explicit finite products indexed by `Fin n`, with weights `i+1` and cutoff `n`.

The last four declarations establish exact normalized cyclotomic-unit interfaces:

- `A086811Review.normalizedCyclotomicUnit_eq_moebius_product` identifies the
  normalized cyclotomic unit with its finite Möbius product of actual units.
- `A086811Review.normalizedCyclotomic_series_eq_moebius_product` states this
  equality in the ambient ring of integral power series.
- `A086811Review.normalizedCyclotomicUnit_coeff_eq` recovers cyclotomic
  coefficients in degrees at least two.
- `A086811Review.oneSubPowUnit_coe_of_pos` identifies the positive-index
  elementary unit with `1 - X^e` in that ring.

The fourth profile does not yet connect these two scopes by coefficient
truncation. In particular, it does not claim full integrality. Keeping the
unchanged dependency declarations in this combined compilation is necessary
for the new composition; it is not a separate rerun of accepted standalone work.

The v2 guard change adds an explicit Units type to the ambient-series integer
power before its power-series coercion. This fixes the actual elaborator's
attempt to synthesize integer powers of arbitrary nonunit power series. It
adds no mathematical hypothesis and weakens no endpoint. The source uses
explicit typed intermediates for the diagnosed proof errors; no `set_option`
exception or compiler-budget increase is allowed by the unchanged preflight.

The fifth profile checks exactly nine new declarations and closes the actual
coefficient bridge for the generic `n >= 5` endpoint:

- `powerSeries_product_coefficients_eq` transports bounded coefficient equality
  through finite products; `finite_monomial_factor_coeff` computes a positive
  weight's bounded factor coefficient.
- `coeff_unit_inverse_eq_finite_geometric` and
  `oneSubPowUnit_zpow_coeff_eq_finite_factor` identify the positive-weight unit
  factors with the finite polynomial model for all possible Möbius exponents.
- `normalizedCyclotomic_coeff_eq_finite_product`,
  `cyclotomic_coeff_eq_finite_product`, and
  `cyclotomic_pair_coeff_eq_finite_products` connect actual cyclotomic
  coefficients to the accepted finite-product endpoint, including the prime
  `q > n` pair when `q` does not divide the positive divisor index.
- `cyclotomic_weighted_numerator_even_of_prime_cover` and
  `cyclotomic_average_is_int_of_prime_cover` give actual numerator parity and
  rational integrality for `n >= 5`, `M > 0` containing every odd prime at most
  `n`, and prime `q > n` absent from `M`.

All nine names are in `A086811Review`. The final statement has no assumed
coefficient identity or parity oracle: the source proves these through the
preceding declarations and exact accepted dependencies. The catalog primorial
specialization and small indices remain outside this packet. The exact
WeightedNormalization body and the two unconditional rational-cast declarations
are reused from the same repository. Their original provenance and selection
are recorded in `ASSEMBLY.json`; the unrelated conditional w10 endpoint is not
included.

Each guard preserves the precise original types. The weighted guard fixes
natural-number quotients cast to integers; the missing-prime guard explicitly
expands the set of odd primes instead of relying on the helper's set definition.
The runner compiles the exact helper, exact guard bytes, and named copies of
every guard example. The named copies are formed only by replacing their initial
`example` tokens with
`theorem MathFleetW03Guard.<corresponding_name>`; their types and proof terms
remain identical. The runner appends four axiom commands for the weighted profile,
six for either three-theorem profile, or eighteen for either nine-theorem profile. It requires exactly one complete actual
report for every source and guard theorem.

`result.json.status == "kernel_checked"` requires compiler exit zero, exact
compiler input, matching provenance and runtime pins, every fixed original-type
guard, and all four, six, or eighteen axiom reports using only `propext`, `Classical.choice`,
and `Quot.sound`. Missing, repeated, forbidden, malformed, or conflicting
reports fail. Nonzero exits and timeouts fail; missing evidence is a fault.

The fifth profile's successful result verifies the generic cyclotomic
coefficient argument and its stated `n >= 5` integrality conclusion. It does
not establish the full catalog integrality conjunct for every `n >= 2`,
nonnegativity, or completion of the catalog target. It does not use or report an
official catalog acceptance. All corresponding result flags remain
false, including `integrality_conjunct_verified`, `nonnegativity_verified`,
`catalog_target_completed`, and `upstream_acceptance_observed`.

## Fixed runtime boundary

The setup reuses the pinned dependency boundary of the repository's reviewed
[w10 verifier](https://github.com/tharunekam/open-math-agents/blob/c5d8bcb83f815fd6bb5e8e19ae830681c58f075d/research/math-fleet/verifier/README.md).
The full original deployment has
[observed successful hosted evidence](https://github.com/tharunekam/open-math-agents/blob/c5d8bcb83f815fd6bb5e8e19ae830681c58f075d/research/math-fleet/workers/w10/reviews/20261130/hosted/RESULT.json).

| Component | Pin |
| --- | --- |
| Hosted runner | `ubuntu-24.04`; `LEAN_NUM_THREADS=1` |
| Lean toolchain | `leanprover/lean4:v4.33.1` |
| Actual Lean compiler commit | `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` |
| formal-conjectures public dependency | `9097e2f90e66d2f6244209cb1c07f7120d17ec53` |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Full FC `lake-manifest.json` SHA256 | `c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9` |
| Elan bootstrap script source | `3cc76985a1becb3c03cd65c1c5007e6f186ae474` |
| Elan script SHA256 | `a620ff1641616222c8d37c54845492004bb84d6877cdbc944dd65c1aa685bf53` |
| Checkout action | `11d5960a326750d5838078e36cf38b85af677262` |
| Cache restore/save action | `0057852bfaa89a56745cba8c7296529d2fc39830` |
| Artifact upload action | `ea165f8d65b6e75b540449e92b4886f43607fa02` |

Every one of the nine dependency Git revisions is checked against the full
frozen manifest, and each tracked dependency tree must be clean before checking.
The actual Elan/Lean/Lake versions are recorded. As in the original workflow,
the pinned Elan script downloads its published installer binary; the hosted OS
image and installer binary are not claimed to form a hermetic image. The Lean
release and compiler commit are separately verified.

The checkout of formal-conjectures and its Mathlib dependencies is solely a
public compilation dependency. No other task source or private/proprietary
repository is checked out. Task-source reads, project writes, and report
publication stay in `tharunekam/open-math-agents`; the named pinned public
repositories are compilation dependencies.

## Cache, credentials, and source trust

The job declares only `contents: read`, and all checkouts use
`persist-credentials: false`. It contains no secret references, repository-write
token, arbitrary request command, or user-supplied shell argument. The Lean
subprocess receives only the necessary runtime environment fields; GitHub and
Actions credential variables, injected Lean paths, and unrelated inherited
variables are excluded.

The workflow uses the **same existing w03 cache key** for all five profiles, containing OS, architecture,
Lean, FC, Mathlib, and the full dependency-manifest hash. It uses no broad
fallback keys. A cache miss installs the pinned compiler and retrieves public
dependency build artifacts on the hosted runner. After all runtime/dependency
checks pass, the trusted cache is saved **before** any helper source is
compiled. No cache save occurs after helper execution. This branch-local cache
persistence is authorized and does not require repository-write permission.

The observed w10 cache cannot be assumed available on w03: GitHub's
[cache isolation rules](https://docs.github.com/en/actions/reference/workflows-and-actions/dependency-caching#restrictions-for-accessing-a-cache)
exclude sibling-branch caches. The initial w03 run can therefore be cold;
subsequent source corrections can reuse the w03 cache. The older default-branch
`lean-mnt-v1-*` cache uses different paths and a different key and is not an
interchangeable fallback.

This lane is authorized for the exact reviewed helpers and guards, with reviewed
source corrections under one of the five fixed statement contracts. The source
preflight rejects proof shortcuts, additional imports, custom syntax, execution
commands, and other features this arithmetic helper does not need. These checks
and environment filtering are defense in depth; this is **not an adversarial
Lean-code sandbox**. A new source hash must receive source review before a new
request. Do not use this runner to execute arbitrary third-party Lean files.

## Operation sequence

1. Confirm the live w03 lease and current w03 branch head using the existing
   coordinator protocol. Preserve w10 and all other workers. The hosted runner
   neither grants nor renews ownership.
2. Check existing evidence and current runs for the same source SHA256, exact
   guard, and pinned runtime. If matching work is queued/running, observe it. If
   matching evidence is complete, reuse it. A new label or source commit with
   unchanged bytes is not new work.
3. Publish the reviewed combined helper and guard in a source commit first.
   Fill `request.template.json` with that actual exact
   full commit, source identities, and valid request label, then save it as
   `request.json`. The unresolved template must fail validation. Changing source
   paths alone does not trigger this workflow.
4. Publish exactly one subsequent request commit. It may change only
   `.github/workflows/math-fleet-helper-w03.yml` and files under
   `research/math-fleet/workers/w03/verification/`. Put worker `STATE.json` or
   other checkpoint updates in a separate later commit. Use the expected current
   branch head, no force push, and read back exact committed bytes.
5. The push starts the job for that exact workflow commit. The runner rejects
   another branch/repository, a force/deletion event, a merge commit, a
   multi-commit push, or changes outside the verifier boundary. Do not dispatch
   or rerun another worker's workflow.
6. Record the observed run URL, workflow commit, attempt, queue state, and actual
   conclusion. A successful push or a queued job is not kernel evidence.
7. Download and inspect this run's
   `math-fleet-helper-w03-<workflow-commit>-<attempt>` artifact. Check its archive
   identity and `SHA256SUMS`, exact request/source/guard identities, environment,
   invocation, compiled bytes, all four, six, or eighteen required axiom reports, and `result.json`.
8. Under the live w03 lease, record the truthful result in the worker checkpoint.
   For a compile rejection, use the actual diagnostic to make a reviewed source
   correction, publish a new immutable source commit, then a new one-commit
   request. Keep the original failed evidence. Retry unchanged bytes only for a
   diagnosed infrastructure fault or reviewed runner fix.

The accepted weighted verification key remains
`8b2e8ff2af7b41d41554d0f7c366530bb446d5a3fd46c46c8f6cca49e6e333a3`.
The accepted missing-prime verification key remains
`f7c659e8541210e5597771d0d61f0ee9ca93b1a0dd80550d4bd2b90b3ce707fa`.
The accepted partition-composition verification key remains
`b706763893197744bd47802eebbd5bd1d46d4041d56750fffab7717774679250`.
The accepted combined finite-product/cyclotomic verification key remains
`2a20e0fd412080c3d213d43c706eb052148b9a5db36564a7c3a96ee05a2e6beb`.
The new general-integrality verification key is
`0deb145c3150a19e5aef4322951ee64d88e39ebc16dbd88bf6f03fc0244c6566`.
Each binds mathematical source, original guard, theorem list, and runtime policy;
request labels and source-commit-only changes do not create a new key.

## Bounds and offline tests

There is one w03 helper job at a time, without canceling an earlier run. It uses
the already observed concurrency syntax, a 60-minute job limit, a 20-minute setup
limit, and an internal 1,800-second compiler timeout within a 32-minute compiler
step. Timeout handling terminates the compiler process group and records the
failure. The helper imports only cached `Mathlib`; it does not build a catalog
statement or a reduction chain. No local compiler bootstrap is required.

The original hosted cache archive was 3,297,074,437 bytes before decompression.
That alone exceeds the audit workspace's approximately 396 MB free space.
Its uncompressed peak disk and RAM minima were not measured in the retained
evidence; this plan relies on the same hosted runner class that completed the
recorded check. Timeouts or resource failures remain failures with evidence.

Run the offline adapter gates from a checkout containing the source files:

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -I research/math-fleet/workers/w03/verification/test_helper_runner.py -v
```

For the separate local review staging directory, set
`FLEET_HELPER_TEST_SOURCE_DIR` to the original integrality source directory,
`FLEET_FOURTH_HELPER_TEST_SOURCE_DIR` to the accepted fourth source directory,
and `FLEET_FIFTH_HELPER_TEST_SOURCE_DIR` to the general-integrality assembly.
The original eight focused delta checks compared all four accepted verification keys,
compiler inputs, and named guard hashes with retained actual evidence. They
check the fifth source and raw guard, reject the unresolved request template,
reject cross-profile mixing in every direction, require each of the eighteen
fifth-profile reports, reject foreign old-profile reports, and reject mixed
guards before compiler launch. The executable AST outside the fixed profile
map is unchanged, and the workflow is byte-identical. The earlier broader
failure-gate tests and failed-fourth-guard fixture remain available. Synthetic
request metadata appears only in temporary offline fixtures and is never
written as the workflow request.
This source-only retry does not repeat the adapter suite. Its bounded checks
verify the exact three component replacements, unchanged full guard, unchanged
runner and workflow, and the final request/compiler-input identities.
These tests use synthetic compiler logs and do not certify a theorem. A green
documentation-only run likewise checks no helper and is labeled
`skipped_documentation_change`.
