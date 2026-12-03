# Independent checks and ordinary reviews for Erdős 30

The full conjecture remains unsolved. This directory records exact component identities, adversarial obstructions, finite diagnostics, and ordinary source reviews. No Lean compiler or shared runtime/cache write was performed by this checker agent.

## Mathematical results with ordinary proofs

| File | Exact scope |
|---|---|
| `triple-matrix-review.md` | Associativity of triple incidence; rectangular singular-value formula; failure of transferring that rank-one formula to a span cutoff; exact boundary trace `F3+4F4+4F5`. |
| `block-localizer-proof.md` | The original uniform-cut block distribution violates a degree-three Sidon localizer for every `t>=2`; exact partition counts and midpoint margin formula. |
| `cut-weight-repair-obstruction.md` | Arbitrary reweighting of partition offsets still fails in the same fixed-occupancy block family. Analytic three-localizer proof for every `t>=4`, with separate exact rational certificates for `t=2,3`. |

The last result excludes only offset reweighting with unchanged independent uniform sampling in each block. It does not exclude occupancy changes, selection-dependent conditioning, arbitrary third moments, or boundary-dependent pseudomoment models.

The uniform-cut midpoint violation is asymptotic to `t^-7` before conditioning, to `t^-5` after dividing by the one-point probability, and its adjacent-pair cap slack is asymptotic to `t^-6`. These scales are not deletion bounds. The cut-mixture separator is asymptotic to `2t^-7`.

## Exact finite diagnostics

| Script / result | What was checked |
|---|---|
| `exact_models.py` | Explicit finite-field trace-zero models, shifts, reflections, and interval truncations; all differences verified directly. No optimal-ruler enumeration. |
| `test_triple_constraints.py`, `triple-constraints-results.json` | 225 models; 702,814 nonzero associativity instances; 1,322 rectangular cutoff pairs. |
| `test_triangular_trace.py`, `triangular-trace-results.json` | 225 models and 1,547 span cutoffs for the exact triangular trace identity. |
| `test_block_localizer.py`, `block-localizer-results.json` | Exact rational classification of the prior block distribution at specified sites for `t=2,...,6`. |
| `block-localizer-symbolic.json` | Universal rational identities and positivity decomposition, independent of extrapolation from finite cases. |
| `test_cut_weight_repair.py`, `cut-weight-repair-t*-*.json` | Only probabilities on partition offsets are LP variables. Every reported infeasibility has a nonnegative rational separating combination verified at every offset. |
| `cut-weight-repair-symbolic.json` | Exact algebra for the analytic all-`t>=4` separator and its positive expansion after substituting `t=h+4`. |

The finite `t=4,6` cut tests are superseded by the analytic proof; the `t=2,3` adjacent-distance certificates are the two finite base cases used by the all-parameter statement. No further cut-only LP cases are needed for that statement.

## Ordinary reviews, separate from kernel verification

| Receipt | Reviewed content |
|---|---|
| `SidonTripleIncidence.ordinary-review.json` / `.md` | Root's exact incidence helper source, including allowed zero individual gaps. Current review verifies the later removal of the tactic import and explicit arithmetic replacements; prior reviewed versions are preserved separately. |
| `TensorSidon.ordinary-review.json` / `.md` | Tagged common-neighbor injections, finite/full-grid tag cardinality restrictions, and the exact untagged rectangle criterion. Explicit arithmetic replacements checked; previous reviewed versions preserved. |
| `conditional-localizer-certificate.ordinary-review.json` / `.md` | Upper agent's complete coefficient-flattening dual, coupled pair term, AP-zero allowance, and the finite/asymptotic limitation. This is not a barrier for the full hierarchy. |
| `singer-puncture-criterion.ordinary-review.json` | Lower agent's exact identities and conditional all-`N` deduction. The required residual-budget inequality is explicitly unproved. |

Every review identifies the precise source SHA-256. These ordinary reviews do not claim that Lean compiled the source or that an axiom audit passed. Root manages hosted kernel verification separately.

## Concrete counterexample worth retaining

For the Sidon set `{0,1,4,10,18}` and span cap `17`, the truncated middle block at mark `4` is `[[1,1],[1,0]]`. The full truncated matrix has rank `4`, exceeding `k-2=3`. It has `F3=7` and Gram-square trace `15`, so the tempting rank-based inequality `F3^2 <= (k-2)*trace` would read `49<=45` and is false. The exact boundary identity survives: `15=7+4*2+4*0`.

## Completed specified linear third-moment construction

`linear-third-moment-countermodel.ordinary-review.json` and `.md`, plus
`linear-third-moment-root-review.json`, bind to final source
`e7d690d93a1e633ec95ca65fd8ca540da7361b4233555201ce6a241f8db7be06`.
Both ordinary reviews pass the stated all-t>=10000 linear moment system.
Conditional PSD, degree-four collisions, actual Sidon sets, and the full
Erdos30 theorem are outside the claim. The theorem is not Lean-checked.
