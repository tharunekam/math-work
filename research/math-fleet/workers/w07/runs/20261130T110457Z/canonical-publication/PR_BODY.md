## Exact obligation

This adds the canonical proof of `Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H2.R47.H1`.

The registered statement assumes a positive starting value and a finite balanced support of odd primes below the current bound, none dividing the destination. It requires the deterministic replay process to reach the destination after the support's cardinality and to stay strictly below it at every earlier step.

## Proof

The proof identifies the replay pivot with the largest support prime. That prime divides the current value and cannot divide the product of the support-prime successors. Removing it preserves the balance identity after the update `x + x / p`. Finite-set erasure induction then gives termination at the exact support length, strict inequality beforehand, and persistence at the destination afterward. All auxiliary lemmas used by the argument are proved in this file.

The PR changes exactly one proof file. It keeps the registered statement and its hypotheses unchanged. It proves this intermediate replay implication; the parent conditional one-large-prime bound H3 and the root Erdős problem are outside this PR's claim.

## Verification

The exact source SHA256 is `ab2bb4cb98b9e7388f2230ef9fdb80aa74775e20b1e0a88ad71319b89908991a`, Git blob `a53f23b2a8ce70db4646e2fd8c19fbc7a2df86ea`. The immutable publication head is `b91192d2a0f46937d7fd362c64c38182b3ade1ad`.

The exact clean head passed the unchanged official checker and the original target guard in [run 46409463567](https://github.com/tharunekam/open-math-agents/actions/runs/46409463567), requested by `8c4756b192fb9632ec9657a249bdf158d7caedd7`. Lint, build, checker and proof exits are all zero. `OMA.solution` depends only on `propext`, `Classical.choice` and `Quot.sound`.

The [independent actual receipt review](https://github.com/tharunekam/open-math-agents/blob/0985b8638a5f236efd5692489b49ff955eae08c2/research/math-fleet/workers/w07/runs/20261130T110457Z/native-46409463567/independent_review/TRIAGE_ACTUAL_W07_RECEIPT_REVIEW.json) verifies the request/source commit binding, exact source plus guard, all artifact checksums, pinned Lean/Lake and nine dependency revisions. [The evidence summary](https://github.com/tharunekam/open-math-agents/blob/0985b8638a5f236efd5692489b49ff955eae08c2/research/math-fleet/workers/w07/runs/20261130T110457Z/native-46409463567/VERIFIED_RESULT.md) records the pre-proof environment/cache qualifications and the newer Elan manager version.

The earlier accepted repair receipt remains separately bound to source `449ed3ebf58eaf5707718023031939a2887cfb79` and run46390774112. This PR uses the distinct actual check of clean head `b91192d2a0f46937d7fd362c64c38182b3ade1ad`. The repository's normal PR check remains a separate required gate.
