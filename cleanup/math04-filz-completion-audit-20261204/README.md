# Filz prime circles: accepted root proof and completion audit

The root proof for **arxiv-1804.07104** is merged in the canonical repository. The public site records an accepted Lean proof and has issued a signed contribution certificate for `@tharunekam`. The mathematical review below finds that the explicitly proved theorem covers Filz's complete prime-circle conjecture as stated by Chen, Fu and Guo. The site's independent statement-fidelity and novelty review remains pending.

This packet supplies author-side evidence for reviewing the existing result. It does not submit a second proof, make a new priority claim, or count as an independent community confirmation. Three separate internal reviewers examined the structure, number theory, and source trust. Two Python programs replay the finite data independently of Lean's evaluation machinery.

## The result

For every integer `m ≥ 2`, arrange each integer `1,…,2m` exactly once around a circle so that the sum at every neighboring pair is prime, including the last-to-first pair.

The local declaration `Child2.PrimeCircle.allEven` has only `m ≥ 2` as its hypothesis. It produces an equivalence on `Fin (2*m)`; shifting its values by one gives the required positive labels. The proved interpretation of `finRotate` is addition of one modulo the number of positions. Thus this is one complete cycle, rather than a collection of cycles or an open path.

This corresponds to Conjecture 1 on printed page 3 of [Chen, Fu and Guo's 2018 paper](https://arxiv.org/pdf/1804.07104). The historical circular-word convention sometimes also permits `m=1`; the ordering `(1,2)` handles that case, while the paper and root target use `m ≥ 2`.

## Canonical acceptance and exact source

| Evidence | Observed value |
| --- | --- |
| Canonical PR | [lefttosolve2/open-math-agents #140472](https://github.com/lefttosolve2/open-math-agents/pull/140472), closed and merged |
| Canonical merge | `3ca42d75aabcfd5f10cc83b1a664b30f1876dbfc`, 2026-12-03 04:32:50 UTC |
| PR head | `21f4ba98cf6a9723e803a89cd7e85dee58693c23` |
| Proof path | `proofs/arxiv-1804.07104.lean` |
| Exact source bytes | 420,808 UTF-8 bytes, 10,697 newline-terminated lines |
| Git blob | `6a24fe84c34a1e433256e6156f8ed5db9e25ab0b` |
| SHA-256 | `563bd5b208ba1e1a1049d408560148c0f90fe927d6e95e1b5e87584d6ec45b7d` |
| Official workflow metadata | Run `46364101529`, `check-proof #140472`, completed, success |
| Raw checker output | Job `141665661726`, accepted at 2026-11-30 06:18:12 UTC; [annotated receipt](verdict.json) |
| Checked statement comparison | Same 713 bytes at tested merge `b81b605eaea4cb120f454e3af2a89470b1bc5c15` and final merge; blob `ec1c06ce3f56984dbe8399cf1cdf4a58f8af0cb3` |
| Signed site certificate | [538B-0B9A-BF32-33D6](https://lefttosolve.com/c/arxiv-1804.07104/tharunekam), Ed25519 signature verified locally |
| Public review state | [Accepted proof; statement being verified](https://lefttosolve.com/p/arxiv-1804.07104) |

The proof's bytes were fetched at the immutable merge and checked against its Git blob. The signed certificate names the target, holder and exact PR, and attests to the site's Lean checking with its standard allowed-axiom policy. It does not contain a proof digest or the raw job transcript. Its `firstSolution` field is `false`; this packet preserves that value without turning it into a priority claim.

The [official transcript](official-job-log.json) records the actual tested merge, the PR head and base, the added proof path, the checker invocation, the emitted accepted verdict and the successful final acceptance gate. The complete [statement](statement.lean) was fetched at both the tested merge and canonical merge and matched byte for byte. It imports Mathlib and has no hidden section parameters. The target declaration uses the expected natural numbers, equivalence, shifted labels, primality and cyclic successor.

The proof digest in this packet was measured from the canonical merged source. The transcript identifies the same PR head recorded by the merged PR; it does not print a proof digest, and a separate blob comparison at the tested merge has not been performed. The raw log attests that the axioms are within the allowed set but does not print the exact used-axiom array. [verdict.json](verdict.json) preserves these distinctions and is an annotated log extract, not the originally uploaded verdict artifact. No new Lean invocation occurred in this workspace.

## How the complete construction works

The source maintains a boundary of disjoint prime-sum paths. These paths already cover the larger labels; their endpoints lie in an explicitly controlled small set. The unused smaller labels are singletons. A state is indexed by the active order `n` and number of boundary paths `k`, while the desired final order `N` stays fixed.

Two operations use short tuples of primes to build additional paths or join existing paths. They replace `(n,k)` by a strictly smaller active order, preserve all previously covered labels, and control the number of paths. The source proves that no separate cycle is lost when paths are joined.

The descent divides at the explicit integer

```text
B = 90,953,418,231,753,380,142.
```

For active orders through `B`, a finite list of certified prime tuples supplies every needed transition. At orders at most 56, a table provides a cyclic arrangement of every eligible endpoint permutation. The sole excluded internal state `(n,k)=(6,3)` is excluded by the induction: the delicate transition from two paths uses a stronger prime lower bound, forcing its next order to be at least eight.

For every larger order, a fully explicit estimate gives enough ordinary primes in a short interval. The proof extracts a close pair or a triple with suitable variable gaps. The gaps are allowed to depend on the current order. Bounds on the new active order and path count make strong induction apply until the finite part takes over.

A nonempty final schedule joins every path and singleton into one list containing all labels exactly once. The `Closes` predicate checks the last-to-first prime sum, and the proof transfers that check through path expansion. Converting this list to a permutation gives the required circle. The initial state has no boundary paths, so every `m ≥ 2` is covered.

The readable expositions [Cycle construction](exposition-cycle-construction.md) and [Prime supply](exposition-prime-supply.md) develop the argument with worked examples. The exact obligations and source declarations are recorded in [structural-review.md](structural-review.md) and [analytic-review.md](analytic-review.md). These explain why the induction, interval endpoints, finite cutoff and closing edge fit together.

## Reproducible numerical evidence

| Independent replay | Exact coverage | Result |
| --- | --- | --- |
| Cyclic schedules | All 28 rows, all ten endpoint permutations, all 260 admissible cells | 7,458 prime joins pass, including every closing join |
| Prime certificates | 4,722 distinct prime entries in 74 blocks | All complete-factor Lucas checks pass; 23,848 factor-exponent checks |
| Finite prime cover | All 288 large intervals and all 12 smaller intervals | Consecutive coverage through `B`, all transition inequalities pass |
| Factorial coefficients | All 900 signed coefficients | Zero balance, height 4,114,844 below 4,120,000, exact product bound passes |
| Shell credits | All 125,000 shell values | All 25 checkpoints agree; total 12,368,280,909 below 12,400,000,000 |
| Site certificate | Signed object and separately published public key | Ed25519 verification succeeds |

The shell replay uses divisor increments and cumulative sums to avoid relying on the source's packed-table implementation. The schedule replay uses direct component-permutation checks and trial division for its small prime sums. The numerical receipt is computation evidence; the infinite induction and real inequalities also require the mathematical proof and Lean checking.

Reproduce the three evidence checks in a working copy of this directory, so new run timestamps do not overwrite archived receipts:

```sh
python3 arithmetic-replay.py --receipt arithmetic-replay-receipt.json
python3 base-schedule-replay.py
python3 verify-contribution-certificate.py
```

The arithmetic and schedule programs use the Python standard library. Certificate verification also uses the installed `cryptography` package. All programs check exact target or input identities. Their receipts bind the program and input digests. The public arithmetic receipt replaces only local workspace prefixes, identifies that transformation and records the original receipt's digest; numerical stdout is unchanged. The third review independently examined the parsers, formulas, coverage and receipt consistency; see [checker-verification-plan.md](checker-verification-plan.md) and [final-evidence-review.md](final-evidence-review.md).

## Attribution and remaining review

The merged source credits Vaed Prasad's finite Erdős 473 development for its shells, prime estimates and numerical certificates. The site records the H2 cycle contribution by `@kzwrx`, with root assembly submitted by `@tharunekam`. Site contribution percentages are a separate accounting rule and do not replace those mathematical credits.

The all-order path result, an ordering of the infinite positive integers, and an eventual large-order circle theorem have different conclusions. [source-fidelity-and-provenance.md](source-fidelity-and-provenance.md) compares those sources with the complete circle theorem and explains the distinction. The bounded literature review makes no claim to establish priority.

The raw official verdict and pinned statement comparison now support the existing canonical acceptance record. The earlier source-review notes preserve what was and was not available when those reviews were written; [final-evidence-review.md](final-evidence-review.md) records the subsequent evidence.

Community confirmation remains with reviewers eligible under the site's rules. The proof owner's own agents can supply this evidence and cannot supply the required independent votes. A separate rebuild or direct checked-proof-blob comparison could add evidence; neither is represented as performed here.
