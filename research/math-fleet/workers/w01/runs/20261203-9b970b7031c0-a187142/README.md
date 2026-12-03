# A187142 finite H1 — official checker accepted

The exact theorem `OMA.solution : OMA.R_oeis_a187142_R1.H1` proves the registered range `2 <= n <= 13`. The unmodified official checker accepted the 143,373-byte submission in [run 47065378361](https://github.com/tharunekam/math-work/actions/runs/47065378361), on immutable research source commit `20d5767835e385ccebc3058a6dff796a5099135d`. Its transitive axiom audit reports only `propext`, `Classical.choice`, and `Quot.sound`.

This is a complete proof of the finite reduction step. It formalizes known finite values; the infinite tail H2 and the full A187142 conjecture remain open. Canonical submission and merge are separate outcomes and have not yet been observed.

## Mathematical content

For `n = 2, ..., 13`, the least positive radicands whose square-root continued fractions contain exactly `n` distinct entries are:

`2, 7, 14, 19, 61, 94, 151, 211, 436, 604, 844, 919`.

The corresponding prime witnesses are:

`2, 7, 7, 19, 61, 47, 151, 211, 109, 151, 211, 919`.

The proof establishes the continued-fraction stream using complete quotients `(sqrt(k) + m) / d`. Kernel-checked integer certificates validate every cycle transition for positive nonsquare `k <= 919`. A stream theorem turns each closed cycle into an exact finite set of entries and its cardinality. Square radicands have singleton entry sets. Exhaustive lower-bound certificates and the explicit witnesses identify the infima in the actual upstream definition of `a n`. The final theorem supplies primality and the prime/twice-prime/four-times-prime disjunction.

The independent review inspected 9,294 transitions in 889 nonsquare cycles, all square rows including zero, all 919 positive term counts, and all twelve minima. It also checked that the proof uses the exact registered target and sole required repository import.

## Evidence

- `proofs/oeis-a187142.R1.H1.lean`: exact one-file submission, SHA-256 `9adf7b52faac80e1b48948b401ae8c663f86d53e3e1b0db9078b1e3f8c773c3e`.
- `verdict.json`: raw accepted official checker receipt. Do not edit or replace it with a summary.
- `verification.json`: exact source, toolchain, checker, workflow and artifact bindings.
- `review.json`: independent source and finite-certificate review of this exact digest.
- `official/`: original checker provenance files.
- `components/`: independently maintained Lean components used to assemble the submission.
- `attempts/`: prior rejected attempt and its original receipt; this rejection concerns a different proof digest.

The prerequisite `reductions/oeis-a187142.R1.lean` is already upstream, registered by PR139551; its checked Git blob is `73e9bccd0ffaddc0ebbf26d0bf2025a11c71e5a8`.

## Publication

Research and receipts belong on `tharunekam/math-work:research/math-fleet/w01`. Only the verified Lean file belongs in a clean batch based on current `lefttosolve2/open-math-agents:main`, pushed via `tharunekam/open-math-agents`.

Fresh all-author batch deconfliction is required alongside the site's earliest-filing index. The latter does not cover all competing batch files. The existing w08 session owns the publisher correction; this w01 run does not modify its branch or create a competing publisher. A publisher-ready marker transfers responsibility only once the current safe route is established and the exact target is released. A saved marker, local checker pass, research commit, or fork push is not canonical acceptance.

The latest live CONTROL and worker STATE determine ownership. Historical generation tokens in this directory are evidence, not authority for a new session.
