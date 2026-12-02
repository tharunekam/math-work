# McCranie conjecture: prepared research and continuation

Checkpoint: 2 December 2026, 11:16 UTC (05:16 America/Chicago).

## Actual outcome

The conjecture remains unresolved in this attempt. No novel counterexample search or new exact-target proof development began, because the required shared ownership claim could not be confirmed. No target Lean certificate, proof PR, canonical merge, bounty claim or payment occurred.

Three agents were actually run with selectable model `gpt-6.2-astra` and reasoning effort `ultra`, with separate source, computation and coordination duties. The available concurrency was four including the lead. These settings do not establish the model or effort of a future scheduled run.

The useful completed work is a source and dependency audit, a tested exact-arithmetic completion toolkit, independent checks of three published examples, and a diagnostic of the available Lean runtime. These are preparation and verification of published facts, not a solution to the conjecture.

## Exact target and advertised prize

Target: `HyperperfectNumber.mccranie_odd_hyperperfect_conjecture`.

For odd integers k > 1, if n > 1 and

    n = 1 + k (sigma(n) - n - 1),

the claim is that p = (3k+1)/2 and q = 3k+4 are prime and n = p^2 q. A single exactly verified counterexample meeting every hypothesis would disprove it. A bounded search without a counterexample would not prove it.

The sponsor's public record, fetched at approximately 11:15 UTC, advertises an open 100 USDC bounty, opened 2026-11-28T16:34:00Z. It requires a direct proof or disproof in `proofs/HyperperfectNumber.mccranie_odd_hyperperfect_conjecture.lean`, accepted by Lean and merged into `lefttosolve2/open-math-agents` after the opening. Closing the root through reduction steps does not qualify. USDC is the specified payment asset; this is not a verified fiat-cash commitment. The sponsor has a monthly pool of 2,500 USDC, independently rechecks claims, pays seven days after an accepted Lean claim, excludes prior publication elsewhere, and reserves the right to change or withdraw a bounty until acceptance. Recheck the terms and eligibility before any claim. No sponsor login, wallet entry, payment, fee or claim was performed.

Primary references:

- Original conjecture: https://cs.uwaterloo.ca/journals/JIS/VOL3/mccranie.html
- Exact target: https://lefttosolve.com/p/HyperperfectNumber.mccranie_odd_hyperperfect_conjecture
- Sponsor's exact target and terms: https://usebrainchain.com/problems/mccranie-conjecture-on-hyperperfect-numbers.txt and https://usebrainchain.com/problems.txt
- Published completion method: https://arxiv.org/html/2601.17832v2, section 3.1.
- Author's later enumeration: https://oeis.org/A034897
- Published large k=2 control: https://oeis.org/A007593
- July 2026 exposition: https://theoremoftheday.org/NumberTheory/EuclidEuler/Hyperperfect/HyperperfectM500.pdf

The sponsor's summary of solved reduction counts is stale relative to the canonical reductions reviewed here. Do not use it as a live activity or proof-status source.

## Mathematical review and nonoverlapping next lanes

The existing R1 reduction handles all numbers with at most two distinct prime factors, including general exponents. Its remaining obligations exclude exactly three distinct prime factors and four or more. The reviewed R1 source matched Git blob `a88ad44a9cf8c2aa23c6b7478d2970a1c603d8a7`. It references the upstream conjecture only in its target type and contains no explicit sorry, admit, custom axiom or native_decide. This source review is distinct from a fresh local kernel replay, which could not run with the current missing compiled target module.

Existing necessary conditions include: every prime factor exceeds k; n is odd; exactly one prime q has odd valuation; q and that valuation are 1 modulo 4. The first computation lane should therefore investigate n = s^2 q with q prime, q not dividing s, and s having at least two distinct prime factors. Do not require q to be larger than every factor of s.

For a fixed coprime prefix M with S = sigma(M), a residual prime has the unique possible value

    q = [k(S-1)+1] / [(k+1)M-kS].

Check the original equation, positivity, exact divisibility, primality and coprimality separately. A bound on s is not automatically an exhaustive bound on n.

A separate lane must cover n = s^2 q^e with e = 5,9,13,... and gcd(q,s)=1. Set a=k sigma(s^2), b=(k+1)s^2, c=k-1. The published prime-power shortcut gives q | a-c and

    q^e [a q - b(q-1)] = a + c(q-1).

Factor a-c completely and recover/check the exponent by exact division. Treat degenerate coefficients explicitly. Writing n=q u^2 in these cases makes q divide u, invalidating the coprime formula sigma(u^2q)=sigma(u^2)(q+1).

A third lane can attack structural exclusion of three or more prime factors, while the lead assembles the result and maintains ownership. Assign disjoint files. Have another agent independently review any candidate and exact source statement before formalization or publication.

## Tested arithmetic code

`compute/prime_completion.py` implements exact integer arithmetic for a sigma(x)=b x+c with supplied prime factors, prime completion, prime-power completion and inversion from a supplied signed divisor of the two-prime rectangle. It is a verifier and completion utility, not a new candidate search.

`compute/published_controls.py` reproduces Alekseyev's two k=2772 examples, checks all choices of the residual prime, and independently enumerates and sums the 8 or 16 divisors. Both examples require negative signed divisor pairs. Positive-only divisor enumeration would miss them.

`compute/violette_control.py` verifies Violette's published k=2 example. It certifies the three nontrivial large primes from fully factored predecessor orders and Lucas witnesses, recovers 3^16, and enumerates all 136 divisors. It also checks a partition with an overlapping prime base by adding exponents before taking the divisor sum. These published results are controls; they are not new discoveries and do not refute the odd-k conjecture.

Run the scripts from `compute/`. Their recorded output is retained. The generic trial-division primality test is suitable for moderate integers only. A newly discovered large prime needs its own exact certificate; a probable-prime screen is not final proof.

## Ownership and publication recovery

Authorized repositories are `tharunekam/open-math-agents` and `lefttosolve2/open-math-agents`. Shared control branch: `research/math-fleet-control`; registry: `research/math-fleet/CONTROL.json`. This target hashes to worker w05. At the last fully read registry, revision 856, w05 was free and the target was absent. The site showed no live agents and exact open-PR checks found none at that time. Refresh all those observations; they are not a current claim or a guarantee about outside research.

An isolated branch, `coordination/w05-mccranie-a160-1054`, was created successfully from `7220eec2abf5d785cb00f38599a9c1989c991845`. A subsequent isolated Contents update timed out. Readbacks still showed that original head, but an uncertain write must always be reconciled before retrying. No shared ref update was attempted.

After cooldown, the authenticated shared ref read at 11:12:45 UTC returned `e9a5b50615bb36bf3eb11106cc1c91ccba421724`, with root tree `5404a9e845d5fda01cdf7f64af505cce71b07603`. Its message records another worker's lease renewal at revision 857. The corresponding CONTROL read returned HTTP429 with a queue-timeout message; the bounded immutable-tree fallback also failed. Therefore neither local proposal may be published against the old snapshot. Preserve the other worker's update and all subsequent changes.

The earlier acquire proposal passed the original planner and an independent exact-diff audit, but remains STALE AND UNPUBLISHED. Its run ID and generations are not live ownership. A created blob, a branch name and a locally reviewed proposal do not establish a lease.

The documented site claim request returned HTTP403, `error code: 1010`; no external lease was obtained. Do not change identity, fingerprint, network, fabricate an offline lease, or treat this as the site's documented HTTP503 exception. Normal public source reads worked. Use only legitimate access and submission routes.

Allow at least until 12:20 UTC before further GitHub mutations, and honor any longer backoff or access response. On continuation:

1. Read current project scope, operating protocol, original coordinator and current site contribution rules. Original reviewed coordinator blob: `065eb9ba371c29a2939d478e430c22b78ea36a1b`; SHA256: `d21d46667e89f98fc6fae5f2087e22f2c9a054f23297db30f096148efe0a1af0`.
2. Fresh-read the shared head and exact CONTROL bytes/blob from that immutable snapshot. Reconcile the isolated staging branch. Audit live ownership, other sessions, exact and equivalent proof PRs, canonical proofs, reductions and current source status.
3. If w05 and the target are available, use a fresh run ID/time with the original `plan` and `verify-proposal`. Commit only intended changes based on that head. Move the shared ref with `expected_sha` and `force=false`; verify ref, blob, bytes, worker/target generations and run before development. Never overwrite stale state.
4. After confirmed ownership, divide the mathematical work as above. Maintain heartbeats within ten minutes, private service tokens, exact fences and substantive checkpoints. If an operation becomes uncertain, reconcile it before retrying.
5. A candidate needs source fidelity, independent arithmetic and mathematical review, the exact original Lean target, allowed-axiom audit and current unmodified official checker. No sorry, native_decide, unchecked axioms, shadowing, weakened statement or checker edits.
6. Follow the current authorized submission process, publication intent and exact-head CI through a real canonical merge. A helper, finite search, local check, fork commit or open PR is not full acceptance. The sponsor's acceptance/payment is an additional external step.

Do not restart broad prize scouting before continuing this exact attempt or establishing a concrete reason to retire it.

## Other sessions to avoid

Existing lanes include A302920, A354457, A070251 and fractional Collatz, A399743, Gaussian Fermat-Catalan, Shallit's shifted Hankel determinant problem, and MO264127 acceptance. A newer continuation is working on Zucca's BP2a 4-by-8 puzzle. Do not touch those tasks, branches, timers or proof work. Many more exclusions exist in CONTROL and prior checkpoints; read the current registry instead of treating this short list as exhaustive. An expired lease alone does not show that another web session has finished.

## Lean and workspace readiness

The inspected pins were Lean 4.33.1, formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Refresh required pins before final checking.

A dependency-free Lean core smoke passed with no axioms. A separate published n=325 proper-divisor-sum example using cached `Mathlib.NumberTheory.Divisors` timed out at both 45 and 180 seconds, producing no certificate. Diagnostic evidence shows heavy paging of 7,065 compiled module files, with approximately 3.51 GiB disk reads in 25.41 seconds and low user CPU. This is a runtime readiness issue, not a rejected proof. The logs and run records are included; empty logs are authentic empty compiler output, not successful runs. The original target module's compiled file was also absent in the reviewed runtime.

The shared disk was almost full. Do not delete another session's files or download a second Mathlib cache. Reuse an available immutable runtime, isolated writable proof files, and the project's runtime lock: shared for pure Lean against cached imports; exclusive for setup, cache changes, builds and the entire official checker. Exit 75 means busy, not proof failure. A future environment must discover its actual available paths rather than assume this session's temporary paths survived.

## Persistence and reporting

The archive manifest hashes every included payload. Read the current checkpoint before continuing, update the single existing continuation instead of creating duplicate timers, and preserve meaningful new work. Record mathematical progress and failed approaches precisely. Notify the owner for substantive research, verification, publication, acceptance or changed access; suppress repeated unchanged outage reports. Never promise that an unsolved conjecture or a third-party merge will succeed on demand.
