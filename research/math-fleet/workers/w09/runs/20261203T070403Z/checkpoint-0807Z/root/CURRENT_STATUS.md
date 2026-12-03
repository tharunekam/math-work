# MO121687 research status — 2026-12-03 08:07 UTC

## Completion boundary

The full original conjecture is **not solved**. This run has no exact-root
official-checker acceptance, solution PR, upstream merge, or cash-prize award.
The source itself lists no prize. This checkpoint preserves substantive research
and one verified general helper, without upgrading those to a full solution.

## Completed mathematical work

The scalar convex-order base is proved for every n >= 4. It establishes all
coefficients in both specializations with one input different and the other
n-1 inputs equal. The proof reduces to three stop-loss thresholds, uses a uniform
rational bound for n >= 13, and verifies the remaining 27 cases exactly.
See `combinatorial/scalar-base-proof.md`, its executable certificate and receipt.
Both root and the structural investigator independently audited the argument.
The minimum finite gap is 89/1024. This arithmetic receipt is not a Lean verdict.
A separate agent is formalizing the base in `scalar-lean/`; unfinished files
there must not be treated as accepted results.

The general coefficient-extraction recurrence
`MO121687.CoefficientKernel.coefficient_correct` has passed Lean 4.33.1.
Source SHA256: `836c70fd460874d4f4188b73300ebb29876b9b6defbd9b05900018f9354f94d8`.
The exact compiler receipt records exit0 and only `propext`, `Classical.choice`,
`Quot.sound`. Its source, logs, runtime pins and independent source/scope review
are under `root/CoefficientKernel.lean`, `search/runtime-debug/`, and
`structural/coefficient-kernel-independent-review.md`.
It computes coefficients in products of nested sums; it does not prove the
comparison needed for the original conjecture. No official OMA checker was run
for this helper.

## Exact computation

The Python evaluator uses integer dynamic programming and was independently
reviewed against the suffix-binomial formula. It passed independent symbolic
checks. Sampled original coefficients at n=32,50,100 (600 profiles each) were
positive; earlier multi-level samples were also positive. This is not an
exhaustive check of those dimensions. The proposed H2 polynomial has been fully
expanded through n=8 with no negative coefficient; arbitrary n is unresolved.

## Failed strengthenings to preserve

- Pure Muirhead transport and simple deterministic donor rules have exact
  obstructions. Minimum-translation coefficient cones pass finite tests, but
  there is no uniform donor construction.
- A two-chain derivative-quotient positivity lemma is false for every n >= 7.
  The exact negative family has exponent vector
  `(4,n,n,2n+2,...,2n+2)` and coefficient
  `-n^(2n-2)*choose(2n+2,n+1)*(n-1)*(n+1)*(n+2)/2` in the integer-scaled quotient.
  See the structural proof and direct independent n=7 subset calculation.
  This refutes an auxiliary lemma, not the original conjecture.
- Stepwise predictive/negative-dependence strengthenings of the rounded H2 law
  also fail; the fresh uniform investigator is preserving exact examples.

## Remaining full-proof routes

After imposing the full relative order of all inputs, every adjacent derivative
quotient coefficient passes complete small checks through n=5, including pairs
involving the smallest variable. Focused n=7,8,10,12 tests absorb the two-chain
obstruction. No uniform proof is known. The sum of these derivative terms gives
a weaker sufficient contraction inequality, which may be easier to prove.

An independent route compares products of stop-loss functions of the ordered
suffix totals of two exponent distributions. The scalar case is now proved;
the joint bridge comparison remains open. A fresh ultra-reasoning investigator
is also analyzing the rounded H2 occupancy distribution.

## Coordination and continuation

The sole exact fleet claim is w09 / mo-121687, worker generation13 and target
generation1, run `w09-20261203-2e5e7e862e5e-new-math`. Ownership was read back at
control commit `ce80a61a7d66865e05534fe25821deacae2c6698`, revision979,
heartbeat08:04:26UTC. Read live CONTROL rather than reusing these fences.
The public desk returned `queue_state_unavailable`; no external desk lease was
issued. Research is visible on the assigned worker branch. A private scoped
continuation has been configured to defer to any live foreground lease.

Next: prove a valid uniform comparison, finish the useful Lean base, and preserve
new exact counterexamples to proposed routes. Only a full guarded proof accepted
by the current unmodified official checker and independently reviewed bytes may
advance to a clean upstream batch submission.
