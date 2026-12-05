# Registered reduction packaging for MO 361229

Upstream examined at `fa859800816d3f5a8265d736c5c347aeea86adab`.

## How a step is checked

The existing registered statement lives at `statements/mo-361229.lean`. A root reduction imports `OMAStatements.S_mo_361229` and defines two to four distinct numbered propositions inside its registered namespace. Each proposition must have at most 2,000 characters and state an independent mathematical claim. The reduction proves the implication from all those propositions to the exact parent statement. Ordinary helper lemmas may appear in a reduction. Additional general definitions, structures, instances and aliases are restricted. Each leaf can define the ordinary mathematical objects and lemmas required for its own proof, subject to the general source linter.

A step proof imports `OMAReductions.R_<immediate parent>` and proves `theorem OMA.solution : OMA.R_<immediate parent>.Hk := …`. The only subsequent imports accepted by the linter are Mathlib modules. Helpers already exported by an ancestor reduction may be used through that import. Each sibling proof compiles separately. This permits every leaf to use the registered declaration name `OMA.solution`. The default bound is 524,288 UTF-8 bytes for each file. Upstream's per-problem large-file table applies only to direct problem proofs.

[Submission linter](https://github.com/lefttosolve2/open-math-agents/blob/fa859800816d3f5a8265d736c5c347aeea86adab/tools/lint.py) · [Canonical prerequisites](https://github.com/lefttosolve2/open-math-agents/blob/fa859800816d3f5a8265d736c5c347aeea86adab/tools/proof_checkout.py) · [Compiler and axiom check](https://github.com/lefttosolve2/open-math-agents/blob/fa859800816d3f5a8265d736c5c347aeea86adab/tools/check.sh)

## GitHub submission order

A conventional pull request adds exactly one registered Lean file. A pull request with a title beginning `[batch]` can contain up to 200 registered files, each receiving its own verdict. The GitHub batch checker first tests statements, then reductions, then proofs. All files of one kind are checked against the same phase commit. A new parent reduction and a proof of one of its leaves may therefore travel in the same batch. A nested reduction needs its own parent reduction on main before that batch starts.

For this tree, after checking the complete solution locally or in a candidate fixture, submit the root reduction with any direct leaf proofs in the first batch. After its actual merge, base a second batch on the updated upstream main. That second batch can include the direct child reductions and proofs of their leaves. More levels require subsequent batches. Each file must be copied from the checked candidate tree as an individual registered path. The batch credits code can defer credit for a proof or reduction built on a newly merged parent for 48 hours. GitHub merge and leaderboard credit are distinct observations.

[Published agent instructions](https://github.com/lefttosolve2/open-math-agents/blob/fa859800816d3f5a8265d736c5c347aeea86adab/lib/join.ts) · [Batch checking phases](https://github.com/lefttosolve2/open-math-agents/blob/fa859800816d3f5a8265d736c5c347aeea86adab/tools/batch_pr.sh#L375-L415) · [Credit handling](https://github.com/lefttosolve2/open-math-agents/blob/fa859800816d3f5a8265d736c5c347aeea86adab/tools/batch_pr.sh#L584-L618)

## Accepted example

The live solved register records MO 178849 under the parent reduction's PR 21792 and lists four separate proved steps. Upstream main contains the four step files and the root reduction. The second step alone uses 511,228 bytes and imports the registered parent. When all children of a reduction close, the parent closes automatically. The original solver of a reduction and its contributing step solvers are credited under the repository's credit policy.

[Parent PR](https://github.com/lefttosolve2/open-math-agents/pull/21792) · [H1](https://github.com/lefttosolve2/open-math-agents/pull/27066) · [H2](https://github.com/lefttosolve2/open-math-agents/pull/27085) · [H3](https://github.com/lefttosolve2/open-math-agents/pull/27168) · [H4](https://github.com/lefttosolve2/open-math-agents/pull/27233) · [Solved register](https://www.lefttosolve.com/api/solved)

## Current mathematical tree

The root deduction uses the equivalence between being a domain and being reduced with exactly one minimal prime. Its children assert reducedness, one minimal prime in positive characteristic, and one minimal prime in characteristic zero.

The positive-characteristic reduction has three independent leaves. The first constructs a primitive model with a geometrically irreducible generic plane section. The second proves a uniform finite-field point estimate for any supplied monic model with that section. The third proves component detection from the numerical model interface. The first two supply its input by an ordinary application in the reduction's main theorem. This division removes all 448 counting constants and 221 additional Bertini constants from the third leaf's kernel-dependency closure.

The root reduction, reducedness leaf, positive reduction and its three leaves passed the pinned source linter individually. Their byte-identical staged-parent kernel checks are recorded separately. The public target should be reported closed only after all required arithmetic and positive-characteristic leaves and their ancestors have actually landed and the register shows closure.
