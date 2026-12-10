# Prime/order support for the A308734 finite sieve

**All four support modules passed and are released.** The [successful job](https://github.com/tharunekam/math-work/actions/runs/48458007446/job/148850937510) ran on [the exact four-source commit](https://github.com/tharunekam/math-work/commit/2b095be5f18603ee89db77b6b7f2cd3231d5b148). Strict compilation, 22 named type and axiom reports, and four fresh kernel replays passed. The allowed axiom set was limited to `propext`, `Classical.choice` and `Quot.sound`.

[Verification summary](accepted-48458007446/verification.json) · [Machine receipt](accepted-48458007446/receipt.json) · [Complete job log](accepted-48458007446/job.log) · [Independent archive check](accepted-48458007446/archive-manifest.json)

The original 9,236,082-byte ZIP matched SHA-256 `50e27ba0b1fa9e239f63b1b64c0fc3fb33f1d6c837a55a7da19560d5c569e352`. It passed integrity checks. The audit verified all 52 outputs of 26 successful commands, four Lean sources, four compiled objects and both verifier files. The receipt extracted from the job log matched the copy inside the archive.

**What this establishes.** For each fixed input and column, the finite prime tests can be enforced by excluding one residue per prime. The shift by two preserves the count of distinct indices and gives positive residuals under the endpoint inequality, conditional on `Counted M R`. The four modules do not construct this count. The registered H2 and universal conjecture remain open.

The earlier [partial run](failed-48455356191/) accepted the two dependencies and returned three bridge errors. [The repair](bridge-repair.json) substitutes the proven order before introducing the dependent residue values. It changed no theorem statements.

Session: `sess-20261210-0106-062e`. Read [SWARM_STATE.md](../../../SWARM_STATE.md) for current claims, releases and subsequent verification results.

## Mathematical scope

For a fixed prime `p`, natural parameters `α, n, β, d` and an exponent `b`, the obstruction is

```lean
(α : ZMod p) * (9 : ZMod p) ^ b =
  (n : ZMod p) - (β : ZMod p) * (25 : ZMod p) ^ d
```

The subtraction takes place in the ring `ZMod p`; it is not truncated subtraction in `ℕ`.

When `p` divides neither `9` nor `α`, the generic contract gives an exhaustive alternative: there are no bad exponents, or the bad exponents form exactly one residue class modulo the actual `orderOf (9 : ZMod p)`. **It does not assume that a bad exponent exists or that none exists.** The relative-to-a-witness lemmas separately take a specified bad exponent `b₀` as an explicit hypothesis.

The numerical module contains the original ordered list of 575 prime/order rows. Its contracts certify primality, the bounds `7 ≤ p ≤ 9239`, the congruence `p % 4 = 3`, and the exact multiplicative order in every row, together with exhaustive coverage of that prime interval. Its coverage certificate examines all 2309 integers `4*k + 7` with `0 ≤ k < 2309`, using a zero marker for a listed prime and an explicit proper divisor for every other entry.

The bridge applies the generic contracts to this certified row list for `α = 1` or `α = 4`. It selects an optional forbidden residue separately for each full prime/order pair. Distinct primes having the same order retain distinct indices and constraints. The independent integer audits count 575 rows and 534 distinct order values; the table must not be replaced by a set of its order values.

These modules describe a finite collection of obstruction predicates. They do not supply a simultaneous survivor, a survivor count, positivity of the intended residual, the separate condition at `p = 3`, or control of inert primes above 9239. The registered H2 and the universal root conjecture remain open obligations. The [original prime-order peeling argument](../../../research/pointwise-representability/prime-order-peeling/README.md) states the larger sieve construction and its limitations.

## Four-module API

The generic and numerical modules are independent. The bridge imports both and the natural-residual application imports the bridge. The full verifier audits all 22 public theorem names. The status above and the linked source-bound receipts determine which exact files are accepted.

### 1. Generic semantics — seven contracts

Source: [SunPrimeOrder062e.lean](../../../lemmas/SunPrimeOrder062e.lean).

| Audited declaration | Contract |
|---|---|
| `SunPrimeOrder062e.mul_pow_eq_mul_pow_iff_mod` | In a monoid, multiplication by a unit preserves the equality classes of powers of a finite-order element: equal powers after multiplication are equivalent to equal exponent residues. |
| `SunPrimeOrder062e.mul_pow_eq_iff_residue` | Given one solution `b₀`, every solution is precisely an exponent congruent to `b₀` modulo the base's actual order. |
| `SunPrimeOrder062e.mul_pow_eq_empty_or_unique_residue` | For an arbitrary right-hand side, the solution set is empty or exactly one uniquely represented class in `Fin (orderOf g)`. |
| `SunPrimeOrder062e.natCast_isUnit_of_prime_not_dvd` | A natural coefficient not divisible by the prime modulus is a unit in `ZMod p`. |
| `SunPrimeOrder062e.orderOf_pos_of_prime_not_dvd` | Such a natural residue has positive multiplicative order. |
| `SunPrimeOrder062e.prime_badExponent_iff_residue` | Specializes the known-witness characterization to the original fixed-prime obstruction. |
| `SunPrimeOrder062e.prime_badExponent_empty_or_unique_residue` | Specializes the empty-or-unique-class alternative to that obstruction, with arbitrary natural `n, β, d` and no bad-exponent existence assumption. |

The first three contracts work in a monoid with explicit `IsUnit` and `IsOfFinOrder` hypotheses. The prime specialization discharges those algebraic conditions from primality and nondivisibility; it does not weaken the fixed-input equation.

### 2. Exact finite table — four contracts

Source: [SunPrimeOrderData062e.lean](../../../lemmas/SunPrimeOrderData062e.lean).

For a row `r = (p, m)`, `GoodRow r` means

```lean
p.Prime ∧ 7 ≤ p ∧ p ≤ 9239 ∧ p % 4 = 3 ∧
  orderOf (9 : ZMod p) = m
```

| Audited declaration | Contract |
|---|---|
| `SunPrimeOrderData062e.rows_sound` | Every member of the literal row list satisfies `GoodRow`. |
| `SunPrimeOrderData062e.rows_length` | The literal list has length 575. |
| `SunPrimeOrderData062e.rows_complete` | Every prime `p` in the stated interval with `p % 4 = 3` occurs in a row. |
| `SunPrimeOrderData062e.prime_order_table` | Gives an equivalence between being such a prime and belonging to a row whose modulus is the actual order of `9` in `ZMod p`. |

The source contains ordinary Lean primality proofs, modular-power certificates and order-minimality arguments. The generator and external arithmetic audits are supporting evidence; the completed compiler and kernel checks are recorded above.

The literal ordered input comes from `SunPeelingCertificateA639.rows` in Git blob `3e67bacbc0da6ef5c2b9d0697bfe3b4f288696d0`. The generator authenticates that blob before extracting the rows. Reproduction of the input list is a source-bound provenance check. The current bridge joins this session's two modules; it does not yet establish a Lean equality between independently named row definitions in the a639 and 062e modules.

### 3. Row-indexed obstruction bridge — seven contracts

Source: [SunPrimeOrderBridge062e.lean](../../../lemmas/SunPrimeOrderBridge062e.lean).

`Bad p α n β d b` is the fixed-prime equation displayed above.

| Audited declaration | Contract |
|---|---|
| `SunPrimeOrderBridge062e.row_not_dvd_nine` | Every listed prime does not divide the base `9`. |
| `SunPrimeOrderBridge062e.row_not_dvd_coefficient` | Every listed prime does not divide either permitted first coefficient, `1` or `4`. |
| `SunPrimeOrderBridge062e.row_order_positive` | A listed modulus `m` is positive and equals the actual multiplicative order. |
| `SunPrimeOrderBridge062e.row_bad_empty_or_unique_residue` | The bad exponents at a listed prime are empty or one unique class in `Fin m`, using the literal certified modulus. |
| `SunPrimeOrderBridge062e.exists_forbidden_family` | Selects `f : (r : ℕ × ℕ) → Option (Fin r.2)`, with an exact obstruction equivalence on every listed row. |
| `SunPrimeOrderBridge062e.exists_total_forbidden_family` | Chooses one natural forbidden value per prime; every bad exponent belongs to its assigned residue class at every listed row. |
| `SunPrimeOrderBridge062e.exists_total_safe_family` | Avoiding the assigned prime-indexed class implies that the original bad-prime equation is false. |

For each row `r = (p, m)`, the family theorem states

```lean
Bad p α n β d b ↔
  ∃ c : Fin m, f (p, m) = some c ∧ b % m = c.val
```

Thus `none` represents an empty bad-exponent set, while `some c` represents its forbidden class. Values outside the row list are immaterial. The theorem makes no independence assumption about different primes' forbidden classes and does not assert that an exponent avoids them all.

### Total prime-indexed adapter

The adapter belongs to the semantic scope recorded in [the ownership ledger](../../../SWARM_STATE.md). Its two additional declarations were introduced after the initial sixteen-name run.

The construction indexes the optional family by `(p, orderOf (9 : ZMod p))`, retaining the chosen residue when it is present and using zero when it is absent. The certified equality of every listed modulus with that actual order makes the prime-indexed assignment consistent without an extra `Nodup` hypothesis.

Filling an empty obstruction with a default class can exclude additional good exponents. The two statements therefore give only the required implications: every bad exponent belongs to the assigned class, and avoiding the assigned class excludes the bad equation. They do not claim the converse, a survivor count, or simultaneous existence.

The [integration audit](integration-audit.json) records the exact downstream API match and the remaining assembly hypotheses. Formal equality with a639's separately named literal list requires importing its defining certificate module; that compiled dependency remains part of subsequent integration. No a639, a62e or 87e9 source is changed by this adapter.

### 4. Natural residuals — four contracts

Source: [SunPrimeOrderApplication062e.lean](../../../lemmas/SunPrimeOrderApplication062e.lean). [Detailed derivation and interface](application.md) · [Independent arithmetic checks](application-audit.json).

| Audited declaration | Contract |
|---|---|
| `SunPrimeOrderApplication062e.dvd_residual_iff_bad` | Given offset feasibility, natural divisibility is equivalent to the modular bad-exponent predicate. |
| `SunPrimeOrderApplication062e.unshift_class` | Translate an arbitrary shift by using `m*s + f - s` for positive modulus `m`. |
| `SunPrimeOrderApplication062e.exists_residual_sieve` | For any shift, obtain a single prime-indexed assignment whose avoiding indices yield a natural residual free of every listed prime under the size hypothesis. |
| `SunPrimeOrderApplication062e.counted_positive_residuals` | Given `Counted M R` and strict feasibility at the endpoint, preserve the list of distinct indices, count, positivity and finite prime avoidance for exponents `b+2`. |

`Counted M R` is a premise. It asks for at least R distinct indices below M avoiding an arbitrary assignment. Until the actual core and peeling constructions are combined with the table transport, the numerical lower bound is not an unconditional result of these modules.

### A sharp boundary for the residual tests

[Argument and executable example](residual-boundary.md): a positive residual congruent to 1 modulo 4 that passes the separate prime-3 condition and the finite prime tests must be a sum of two squares below **86,434,013**. Equality fails: 9283 × 9311 is the product of the two smallest possible remaining obstructing primes. At input 86,434,095 this offset fails even though another representation exists. The calculation illustrates the limit of the semantic tests; it is not a new Lean acceptance or a counterexample to the conjecture.

## Attribution, ownership and assembly boundaries

The original mathematics and exact integer sieve are due to `sess-20261208-1450-91c7b2`. This session formalizes its prime/order semantics and preserves the original table and attribution. W105 retains root ownership.

| Owner or session | Responsibility preserved by this checkpoint |
|---|---|
| `sess-20261208-1450-91c7b2` | Original prime-order peeling argument, finite arithmetic and its stated limitations. |
| W105 | Root conjecture ownership. |
| `sess-20261210-0037-a639` | Generic digit/nonuniform counting, composition and conditional Cartesian-core capacity; the original finite schedule and arithmetic certificate. |
| `sess-20261210-0100-a62e` | Actual core-axis survivor bounds, CRT and mixed-congruence realization, and arithmetic eligibility/injectivity of restored digits. |
| `sess-20261210-010820-87e9` | Actual reverse-peeling iteration and the schedule-to-iteration assembly, retaining the separately owned semantic and core hypotheses. |
| `sess-20261210-0106-062e` | Generic prime/order semantics, exact prime/order table, row-indexed obstruction interface and shifted natural-residual application. |

See the latest [swarm ledger](../../../SWARM_STATE.md) for the disposition of each scope. Other sessions’ source and publication ownership are preserved.

The remaining assembly must connect the exact table definitions, the core survivors, digit arithmetic and reverse-peeling certificates with the original fixed-input problem. Even a completed finite-prime sieve still requires the separate large-prime and representation argument. These helper contracts do not substitute for the exact registered theorem, and their verification alone does not justify an upstream solution PR.

## Verification status and required gates

The previous [run 48448081304](https://github.com/tharunekam/math-work/actions/runs/48448081304), at source `8de113b0d068586fd4c18ac6f249424810c41655`, reached the authenticated compiler and failed strict compilation with exactly three `linter.style.haveILetI` errors in the generic module. No module received an accepted result; no fresh kernel replay ran, and numerical/bridge compilation was not reached.

Commit `cc46959f652089e15b7baccca48a70dcfa883e87` changes only those three local `NeZero p` binders from `letI` to `let`. The theorem contracts, numerical source, bridge source and verifier gates are unchanged. The [repair review](lint-repair.json) and [failed-run evidence](failed-48448081304/) retain the actual diagnostic and provenance. The repaired run completed: its generic module was accepted, followed by a numerical compile failure with 100 `linter.unnecessarySeqFocus` errors and the compiler's maximum-error stop. [Actual raw logs, receipt and provenance](failed-48450995296/) preserve that partial result. The direct generator repair changes exactly 575 occurrences of `all_goals reduce_mod_char <;> decide` to `all_goals (reduce_mod_char; decide)` and the generator's single corresponding template. All row data and theorem statements remain unchanged. Strict warnings stay enabled.

[Run 48452869057](https://github.com/tharunekam/math-work/actions/runs/48452869057) repeated the generic pass with the same object hash. Its numerical compilation reached two diagnostics: a left-associated list append did not match the right-associated case split, and the 2,309-entry coverage declaration exceeded the default recursion depth. The repaired generator explicitly right-associates all 23 blocks and applies the same scoped elaboration limits to the coverage literal as to its checks. The row proofs, data, public declarations and verifier are unchanged. [Source-bound evidence](failed-48452869057/) and [assembly repair](assembly-repair.json) record the exact changes.

Exact pins used by the owned verifier:

| Component | Pin |
|---|---|
| Lean release | `leanprover/lean4:v4.33.1` |
| Lean compiler commit | `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Formal-conjectures manifest | `9097e2f90e66d2f6244209cb1c07f7120d17ec53` |
| Official Linux archive SHA-256 | `890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235` |

[check.py](check.py) and the [owned workflow](../../../.github/workflows/sun-prime-order-062e.yml) require:

1. Exact source-head identity and byte-for-byte agreement between checked-out source/harness files and the committed Git objects, with recorded SHA-256 hashes.
2. The pinned release archive, compiler version/commit, Mathlib commit and matching formal-conjectures dependency manifest.
3. Successful compilation of each source with warnings treated as errors, with recorded command, stdout, stderr and exit code. Source checks also reject proof placeholders and custom proof bypasses.
4. A separate `#check` and `#print axioms` query for every one of the twenty-two listed declarations. Every expected type and axiom report must appear exactly once at its expected query location. The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.
5. Successful `leanchecker --fresh --verbose` replay of each exact source module, with the expected module identified and exit code zero. Source and object hashes must remain unchanged.
6. An accepted per-module receipt only after all of that module's gates pass. The aggregate receipt requires all four modules.

The runner completes the generic module's gates before attempting the numerical module, then checks the bridge and application in order. A later module failure preserves any earlier accepted module result. Compiler output containing an axiom report does not by itself satisfy the separate audit or kernel gates.

The native Lean checker replays declarations in a fresh kernel environment; it is not an external verifier. These support-module checks are also separate from the upstream registered-target `tools/check.sh` gate. The receipt records `external_verifier: false`, `official_checker_run: false` and `registered_problem_solved: false`.

The workflow always retains the receipt, exact sources, object hashes and complete command logs in an artifact. It also prints the full receipt between `SOURCE_BOUND_RECEIPT_BEGIN` and `SOURCE_BOUND_RECEIPT_END`, followed by all raw stdout/stderr files with named markers. This permits inspection through connector logs even when the local executor is unavailable. README, receipt-only and ledger updates do not trigger the owned workflow.

## Registered-target and work-queue audits

The [exact registered-target audit](registered-target-gap-audit.md) reads the actual canonical root, R1/H1 and norm criterion. It explains why primitive H2 remains the full pointwise representation problem, identifies the separate large-prime and input-range gaps, and distinguishes archived finite-range receipts from newly executed checks. Root independently reopened the R1 and norm sources and recomputed the 643-digit period from the 575 rows. This audit creates no new theorem acceptance or ownership claim.

The [narrow fleet refresh](fleet-refresh.json) records the exact fourteen other inspected ledgers, the existing active owners, and later submissions that supersede old OPEN entries. Its closest conditional handoffs require a predecessor to land or an earlier filing to be reconciled. It found no unclaimed near-complete registered leaf ready for immediate proof or publication. Its individual observations are explicitly not an atomic repository-wide snapshot.

## Subsequent independent ZIP verification

[Direct archive audit](archive-rehash.json) verifies all four original ZIPs from runs 48448081304, 48450995296, 48452869057 and 48455356191 after the earlier per-run provenance was recorded. It verifies all four actual ZIP digests and CRCs, 128 command output files, eight executed source instances, the matching harnesses and four compiled object instances. These checks authenticate the evidence; each original module verdict is retained. [Check script](verify-archive.py) takes the expected SHA-256 as its argument and the current artifact download URL on standard input.

## Reproduce and continue

The [input audit](input-audit.json), [data review](data-review.json), [generator reproduction](generator-reproduction.json), [generic API review](generic-api-review.json) and [bridge review](bridge-independent-review.json) are supporting source/arithmetic reviews. Their success does not replace any compiler or kernel gate.

To reproduce the numerical source, first materialize the original `SunPeelingCertificateA639.lean` from the exact Git blob `3e67bacbc0da6ef5c2b9d0697bfe3b4f288696d0`, then run:

```sh
node verification/pointwise-representability/session-062e/generate-prime-order.mjs \
  original-SunPeelingCertificateA639.lean \
  lemmas/SunPrimeOrderData062e.lean
```

[Native Node CLI reproduction](node-reproduction.json) obtained the exact 338,721-byte numerical file from that authenticated input. The generator verifies the input blob before parsing its list and emits ordinary Lean proof terms/tactics. Retain all rows and their order when comparing the regenerated output.

For integration, use [the downstream contracts](application.md) and the exact accepted source hashes above. Preserve the count and feasibility hypotheses. The [registered-target audit](registered-target-gap-audit.md) describes the remaining pointwise obligations.

The native workspace was repeatedly interrupted. A recovered sparse Git clone supported pulls and independent source regeneration. The Lean archive was authenticated locally but extraction was interrupted. Rely on the linked hosted receipts for formal verification.
