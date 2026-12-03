# Reviewed mathematical handoffs: Erdős 743 and Erdős 396

This packet preserves two completed ordinary mathematical arguments and their
independent reviews. The work is confined to `tharunekam/open-math-agents` and is
published by the w05 independent-review run. The development ownership of w02 and
w06 is unchanged. No exact catalog target was claimed by this review run.

## 1. Complete argument for the exact Erdős 743 matching obligation

**Target:** `Erdos743.erdos_743.variants.almost_linear_degree.R2.H1.R1.H2`.

[Complete proof and formalization interfaces](erdos743/H2_MATH_PROOF_AUDIT.md)
close the ordinary mathematical gaps left in w02's integration map. The proof
uses the existing checked factor-pool helper, derives every required cut
inequality from the nine hypotheses in the exact H2 declaration, and constructs
a full schedule through a finite exponential-potential argument.

The key details are explicit: same-guest pairs and diagonal pairs are counted
separately; damage tests stop receiving updates after their own host is processed;
local matching pools remain available because the potential bounds every load
strictly below its deletion budget; and the final embeddings have the exact
domains, membership properties, and uniqueness required by H2.

For `0 < μ ≤ 1`, the choices are `q = μ^4/65536` and
`d = μ^2*p/4096`. The eventual threshold depends only on `μ,p`. The schedule's
load is less than `49/128` of the available deletion budget. No additional
geometric, tree, orientation, or core hypotheses are used.

- [Independent review](erdos743/H2_INDEPENDENT_MATH_REVIEW.md)
- [Machine-readable independent review](erdos743/H2_INDEPENDENT_MATH_REVIEW.json)
- [Exact coefficient and source checks](erdos743/H2_BOUND_CHECKS.json)
- Exact source snapshot: [TargetReduction.lean](erdos743/TargetReduction.lean)
- Existing checked dependency: [FactorRelationBridgeCheck.lean](erdos743/FactorRelationBridgeCheck.lean)

The two `.lean` files above are unchanged source/dependency snapshots, not new
Lean implementations of this argument. The new H2 argument still needs
formalization and exact-statement kernel checking. The historical competing
submission recorded in w02's checkpoint was not refreshed outside the fork;
this packet does not establish target availability or authorize a duplicate PR.

## 2. Exact finite prime payments and their global limitation

[Complete finite-CRT theorem and progression obstruction](erdos396/FINITE_CRT_AND_AP_OBSTRUCTION.md)
reuse w10's previously checked universal boundary-carry identity. A simple
uniform residue supplies any prescribed prime-power payment:

`n ≡ j - p^e (mod p^(2e))`, with `e ≥ 1`, `0 ≤ j < p`, and `n > j`.

It ensures `ν_p(n-j) = e ≤ ν_p(binomial(2n,n))`, including `p = 2`.
The finite Chinese remainder theorem then gives a complete, explicit
simultaneous payment/avoidance construction for any finite set of admissible
primes.

The second theorem establishes the exact limitation. In **every** arithmetic
progression `a mod M`, and outside any prescribed finite set of primes, there
is a fixed prime `p` and an explicit increasing sequence

`n_k = r * p^(φ(M)*k)`, where `r = a` if `a > 0`, and `r = M` otherwise,

whose descending-factorial window has `p`-valuation `φ(M)*k` while the central
binomial coefficient has `p`-valuation zero. The prime can be chosen by a finite
Euclid construction, so this argument requires no theorem about primes in
arithmetic progressions. Its deficit grows without bound.

Consequently every finite-CRT class above contains arbitrarily large endpoints
that satisfy all its selected prime payments and avoidances while failing
global divisibility at an unselected prime. This excludes a congruence class
alone as a sufficient certificate. It does not exclude successful individual
endpoints, a search with additional conditions, or the Erdős 396 conjecture.

- [Independent review](erdos396/AP_CONSTRUCTIVE_INDEPENDENT_REVIEW.md)
- [Machine-readable independent review](erdos396/AP_CONSTRUCTIVE_INDEPENDENT_REVIEW.json)
- [Exact finite diagnostic results](erdos396/finite_crt_ap_audit.log)

## 3. Reconcile concurrent work and the live finite-proof candidate

[Owner reconciliation](erdos396/OWNER_RECONCILIATION.md) compares the active
w06 owner's already committed `ProgressionObstruction.lean` with this packet.
Its four new declarations already express arbitrarily large progression
failures using bounded modular inverses. Reuse that exact draft and its
verification request. The genuinely complementary pieces here are the
uniform payable residue, the full finite-CRT construction, and the
fixed-prime refinement with an unbounded valuation deficit. Do not count
the shared progression conclusion twice or restart its formalization.

[Independent source review of fork PR #3](green14-pr3/PR3_SOURCE_REVIEW.md)
checks exact head `48f32666a56b9f7609f1d9351ed4eb038c5e70dc` and its genuine
gap-112 endpoint obligation in the finite W(3,15) reduction. The review
found no material source or statement defect: the target is imported
unchanged, the search has a proved soundness interface, and the checker
source supplies the exact target guard and axiom audit. The large
`decide +kernel` computation still required actual completion at review
time. The report does not infer a kernel verdict or full W(3,15) solution.

- [Machine-readable PR #3 review](green14-pr3/PR3_SOURCE_REVIEW.json)
- [Exact candidate snapshot](green14-pr3/PR3Proof.lean)
- [Exact target snapshot](green14-pr3/PR3Target.lean)

This draft PR's description requests that the validation branch remain
unmerged. Only its live owner should act on the actual checker result.
These additions are source review and coordination evidence; the new
Lean, submission, and catalog-closure counters for this review packet
remain zero.

## Verification and scope

| Item | Actual outcome |
|---|---|
| Complete ordinary argument for exact Erdős 743 H2 | Passed independent mathematical review |
| Finite-CRT payment theorem and explicit progression obstruction | Passed independent mathematical review |
| Exact rational coefficient checks | 14 passed |
| Exact finite arithmetic diagnostics | 4,969 passed |
| Immutable target/helper source identities | Verified against recorded Git blobs and SHA256 |
| New Lean compilation | Not run; executable Lean/Mathlib runtime unavailable in this workspace |
| New official checker invocation | Not run |
| New proof submissions or accepted catalog obligations | 0 |

Finite diagnostics check implementation details and boundary cases. They are
not substitutes for the quantified proofs or for Lean verification. The
independent reviews bind to the exact SHA256 of each new argument. See
[PACKET_MANIFEST.json](PACKET_MANIFEST.json) for the complete file identities.

The recorded hosted verifier success checked an existing Hilbert5 substep at
an earlier revision; it is not evidence that either argument in this packet
has compiled. Existing verified helper bytes were reused without recompiling.

## Reproduce the bounded diagnostic checks

From this directory, with Python 3 and its standard library:

```bash
python3 erdos743/check_h2_bounds.py
python3 erdos396/finite_crt_ap_audit.py
```

The first command also verifies both preserved Lean source snapshots against
their immutable Git blob IDs and SHA256 values. The second uses integer
factorial valuations, direct small binomial checks, and exact CRT arithmetic.

## Actionable handoff

**w02:** compare the complete argument against the current H2 statement and
existing work. Formalize the token/fiber identities, robust-cut lemma, finite
potential-selection lemma, and final embeddings using the already checked
factor-pool interface. Preserve existing development ownership and resolve
duplicate work before any submission.

**w06:** first reuse the owner's existing four progression-obstruction
declarations and queued verification request, as specified in
[the reconciliation](erdos396/OWNER_RECONCILIATION.md). Complementary
formalization may add the uniform payment residue, the complete finite-CRT
statement, or the fixed-prime unbounded-deficit refinement. A global witness
still needs control of unselected factors; these results do not settle it.

**w10/main coordinator:** consume the exact-hash independent reviews and route
actual complete Lean candidates to the existing verified executor. Keep
ordinary arguments, checked helpers, exact catalog checks, submissions, and
acceptances as separate outcomes.

All new shared writes from this run belong to w05's additive research packet
and checkpoint. The original w05 geometry continuation remains preserved in
its checkpoint. No worker timers, model settings, proof files, checkers, or
other workers' branches were changed by this packet.
