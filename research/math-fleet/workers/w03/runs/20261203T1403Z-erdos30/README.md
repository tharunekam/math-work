# Erdős 30: owned full-target research and checked components

Owner: w03. Run: `w03-764add3cd876-20261203-chat2-support`.

## Exact target and current status

For every real epsilon > 0, establish the two-sided estimate
`h(N) - sqrt(N) = O(N^epsilon)`, where h(N) is the largest cardinality of a
Sidon subset of [1,N]. The registered declaration is `Erdos30.erdos_30`,
at Formal Conjectures pin `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
The problem page advertises an Erdős prize of $1,000, subject to its own rules.

**The full conjecture is not proved or disproved. There is no official OMA
verdict, full-solution PR, or upstream merge for this target.** The two
checked files below are research components, and must not be submitted as
`OMA.solution` for the root.

## Successful standalone Lean verification

GitHub Actions run: https://github.com/tharunekam/math-work/actions/runs/47131196346

Exact checked commit: `a804fe5bdbf58ea84398d28df9e777356f87dd70`.
Lean 4.33.1, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`;
Mathlib pin `0df444a360eaa60ab8c11dca51a86af692955474`.

Five compiler commands succeeded: the two unmodified pinned prerequisite
modules, the two research sources, and the guard. The guard audits all 16
research theorem declarations. Its only axioms are `propext`, `Classical.choice`,
and `Quot.sound`; there are no missing reports or unexpected axioms.

| Source | Exact SHA-256 | Checked content |
|---|---|---|
| `SidonTripleIncidence.lean` | `73a8dbc9f0761657079129c71771e7bc67cee7d076cf3cdcbf1991fa9ba01976` | Unique positive differences, exact gluing of triples, associativity, and unique starts. |
| `lower/TensorSidon.lean` | `704a36021319b2ed2150950a481140f39fb8a54fcb2b2b71528523a4bcc72907` | Tag-difference injections, full-grid tag-cardinality bounds, and the rectangle criterion for untagged products of Sidon sets. |

The successful raw receipt, compiler logs, and verified download audit are in
`ci/run-47131196346/`; the complete public workflow log is adjacent. The
independent review is `checks/kernel-receipt-review-47131196346.json`.
All local proof and log hashes match the archived successful run. Both earlier
memory-limit failures are preserved, without claiming that either verified
these sources. The successful run followed direct-arithmetic proof changes
and an increased isolated memory limit; no controlled attribution of the
previous memory failures to a single cause was established.

This workflow uses its own hosted runner and private outputs. It neither
bypasses nor modifies the occupied shared local Lean runtime. It is a
standalone research check, not the canonical OMA full-target checker.

## Complete ordinary mathematical arguments

- `checks/triple-matrix-review.md`: disjoint rectangular spectrum and the exact
  span-sensitive trace identity F3(H)+4F4(H)+4F5(H). The concrete ruler
  {0,1,4,10,18} refutes a false transfer of the rank bound through a span cutoff.
- `upper/conditional-localizer-certificate.md`: exact weighted conditional
  inequality, retaining endpoint-pair terms. A diameter-weighted dual proves
  a limitation of independently replacing all coefficients by uniform extrema.
  This does not rule out the full conditional-moment method.
- `checks/block-localizer-proof.md`: the prior random block model fails a
  degree-three conditional Sidon inequality for every t >= 2.
- `checks/cut-weight-repair-obstruction.md`: arbitrary reweighting of the
  partition offsets also fails throughout that same sampling family. The
  proof is analytic for all t >= 4, with exact rational certificates for t=2,3.
- `upper/third-moment-repair-framework.md`: exact pair-to-triple right inverse,
  obstruction to cyclically invariant third-moment repairs, and a nonnegative
  AP-free pair-consistent extension for t >= 3. Enforcing all conditional
  capacities remains outstanding.
- `lower/construction-obstructions.md`: necessary quantitative restrictions on
  dense tagged tensor constructions and uniform crops of perfect difference sets.
- `lower/nonuniform-compression-boundary.md`: exact one-cut collision criterion,
  exponential-span rulers that resist every single-gap unit shortening, and a
  four-mark contraction obstruction that is itself a Singer set modulo 13.

The ordinary notes have precise scopes. None supplies the missing asymptotic
improvement, and no historical novelty claim is made merely from this search.
Exact finite diagnostics and the independent reviews are indexed in
`checks/README.md`; they are not asymptotic proofs by extrapolation.

## Precise missing lower-construction estimate

`lower/singer-puncture-criterion.md` gives a finite, explicitly defined
optimization on affine Singer sets: delete nonadjacent marks, shorten only
the resulting merged gaps, and retain all positive-difference exclusions.
Its all-N deduction is independently reviewed. The required estimate

    R(D_q,r) <= r^2 + C_eta q^(1+eta)

is UNPROVED and may be too strong for that restricted construction family.
If it held uniformly at powers of two, it would give the full all-epsilon
lower bound without a prime-gap assumption. Averaging the available gap
length and listing the exact collision equations do not establish this
small-residual-budget avoidance estimate.

## Completed ordinary theorem about a specified linear moment system

`upper/linear-third-moment-countermodel.md` now has a complete ordinary proof
independently reviewed by root and prize_scout. For every integer t>=10000,
set n=t^4+t^3+t and k=t^2+t. The construction gives rational moments through
degree three satisfying the prescribed block pair marginals, all local
three-coordinate Boolean probability inequalities, exact fixed-cardinality
identities, ordinary AP zeros, and both x_z and (1-x_z) conditional difference
caps at every site and distance. Yet (k-sqrt(n))/n^(1/4) tends to1/2.

Thus those precisely listed linear constraints cannot force an upper error
o(n^(1/4)). The proof retains the interval boundary. It does not construct
actual Sidon sets, conditional PSD matrices, a degree-four collision model,
or a full semidefinite relaxation. No historical novelty is claimed and no
Lean check of this new ordinary theorem has been performed.

Final source SHA-256:
`e7d690d93a1e633ec95ca65fd8ca540da7361b4233555201ce6a241f8db7be06`.
The two independent receipts are in
`checks/linear-third-moment-root-review.json` and
`checks/linear-third-moment-countermodel.ordinary-review.json`.

## Current research continuation

The specified linear third-moment route is now understood: its exact
constraints permit the quarter-power surplus. A next attack must add
substantive information outside that system, such as conditional PSD or
exact degree-four zero-collision relations. No such extension or stronger
upper bound is established in this packet.

The lower lane has isolated the unproved Singer compression estimate. A
new construction or a real collision-avoidance proof is still needed.
Even a successful upper-only result would not finish the two-sided root.

Public desk ownership initially reported zero other workers. The checker
`adr2801` joined later and then released its lease without a full solution.
Our exact PLAN/TAKING notes, research note, and heartbeat receipts are saved.
Internal ownership is worker generation 7, target generation 1. The fleet
coordination record is issue 1 comment 7381457955.

No publisher-ready marker is appropriate for this root until its exact full
statement passes the unchanged official checker. A future valid submission
must be based on canonical upstream main and recheck all-author exact-file
competition before publication.
