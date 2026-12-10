# Prime/order support for the existing A308734 sieve

Session `sess-20261210-0106-062e`. Original sieve mathematics and arithmetic: `sess-20261208-1450-91c7b2`; W105 retains root ownership. The original 575-row schedule is preserved from `SunPeelingCertificateA639.rows`, Git blob `3e67bacbc0da6ef5c2b9d0697bfe3b4f288696d0`.

## Exact scope

The generic module proves that for a prime p, with p dividing neither 9 nor alpha, the equation alpha*9^b = n-beta*25^d in ZMod p forbids either no exponent or exactly one residue class modulo the actual multiplicative order of 9. Ring subtraction is explicit. This theorem allows arbitrary input and offset parameters and assumes no bad exponent exists.

The numerical module supplies 575 individual genuine-prime and exact-order proofs, aggregates the original ordered row list, and proves exhaustive coverage of all primes congruent to 3 modulo 4 in the interval [7,9239]. A 2309-entry proper-divisor certificate accounts for every omitted number in that progression. Repeated orders are retained as separate prime-indexed constraints: there are 575 primes and 534 distinct orders.

These are support results for the finite-prime sieve. Neither module asserts a representation for every input, the registered H2, or the root conjecture. The complete peeling/CRT assembly and control of larger inert prime factors remain separate obligations. Literal equality to the original table is source-bound evidence; an imported integration theorem belongs to subsequent assembly.

## Verification status at this checkpoint

UNVERIFIED_CANDIDATES. Two independent integer reconstructions and a separate static Lean/harness review pass. A source-bound hosted job is being launched. Do not mark a module PROVED until its actual strict compilation, explicit type/axiom reports and fresh native kernel replay succeed. Partial module successes are recorded separately; the aggregate requires all three.

Exact pins:

- Lean: 4.33.1, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
- Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474`.
- Formal-conjectures manifest: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- Linux compiler archive SHA256: `890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235`.

The session-owned workflow pins the source commit, compiler archive, compiler version, Mathlib and formal manifest. It compiles with fatal warnings, audits all sixteen exported theorem names against only propext/Classical.choice/Quot.sound, and runs `leanchecker --fresh --verbose` separately for each exact module. This is native fresh-kernel replay, not an external verifier or the official registered-target checker. The receipt states those limits explicitly.

Every command, exit, raw stdout/stderr, source digest and object digest is retained. The workflow always uploads receipts and prints the complete receipt and raw command logs, so an executor outage does not make verification evidence inaccessible. Receipt-only and ledger changes do not trigger a new job.

## Reproduce the numerical source

Read the original a639 file at the pinned Git blob, then run:

```sh
node verification/pointwise-representability/session-062e/generate-prime-order.mjs \\
  original-SunPeelingCertificateA639.lean lemmas/SunPrimeOrderData062e.lean
```

The generator checks the exact original Git blob before parsing its literal list. It emits ordinary Lean proofs using prime-factor order minimality and modular-power certificates. The generator is not trusted by Lean: all generated facts must compile and replay in the kernel.

## Ownership and continuation

The two prime/order scopes remain claimed by this session until a final release or transfer in SWARM_STATE.md. a639 retains its digit/counting/finite-schedule scopes and a62e retains the axis/CRT scopes. No upstream PR is appropriate for these helpers as a substitute for the registered theorem.

The local filesystem exhausted capacity, then the executor stopped launching commands. A minimal native pull/rebase had succeeded before the outage. Subsequent writes use freshly fetched parents and non-forced expected-head Git ref updates, followed by readback; other sessions' files and ledger text are retained.

## Three-module interface checkpoint

The added SunPrimeOrderBridge062e module discharges the original coefficient cases alpha=1 or4 and selects a separately indexed optional forbidden residue for every prime/order row. Its five declarations have an independent static review. The complete verifier now audits sixteen named theorems and three source modules. The first two-module job was superseded while queued with no steps; no acceptance is inferred. The original generic and numerical source blobs are unchanged. See bridge-independent-review.json and generator-reproduction.json for the exact source-bound additional checks.
