# Verified counting and exchange packet

**The exact Erdős 159 root remains unproved.** Its proof skeleton still has
one `sorry`. This packet is research infrastructure and a restricted graph
theorem, not an official problem submission.

## Successful pinned run

- Source commit: `e5959b660477a6e1849824c7e3b6cad879440277`
- Workflow: https://github.com/tharunekam/math-work/actions/runs/47424429086
- Result: `helper_compile_signature_and_axiom_checks_passed`
- Sixteen source modules compiled with empty stdout and stderr.
- Sixteen independent guard modules passed, including complete theorem types.
- All sixty-three requested declaration reports occurred exactly once and
  contained only `propext`, `Classical.choice`, and `Quot.sound`.
- Every recorded command exited with status zero; no Lean warnings remain.
- Lean: `4.33.1`, compiler `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
- Formal Conjectures: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474`.
- Receipt SHA256: `768d73d9a98e698aa7e653acaa4ffdb78c60cfbe9483be86288b62fdb1b34f3e`.
- Downloaded artifact SHA256: `6dc67839dbd8437f38a31d51571625c86aeb8cae1a120e2f593c35315f7e83da`.

The complete original command list, source bytes, individual source hashes,
package revisions, stdout/stderr, runner, workflow, dependency manifest, and
checksum list are in `attempt-10`. The artifact and every contained checksum
were independently validated before this checkpoint.

The exact check entry command, from the pinned Formal Conjectures checkout,
is the workflow's `lake env python3 .../check_helpers.py --packet ...
--evidence ... --results ...`. The receipt stores its component Lean command
arguments and actual working directories without abbreviation. The workflow
contains the full entry command with environment paths.

## Principal restricted result

`C4AllPrivateBound.lean` proves that for a finite C4-free graph G, a maximum
independent set I, and an external private neighbor for every vertex of I,

```lean
(Fintype.card V) ^ 2 ≤ 16 * I.card ^ 3
```

The main version takes an explicit representative function. A convenience
version retains exactly `∀ v ∈ I, ∃ x, PrivateNeighbor G I v x` and derives
the selector. Both signatures, including expanded predicates, were checked.

The proof composes `N ≤ 3*a+e`, the equality between the literal representative
pair budget and a genuine graph edge count, `e^2 ≤ a^3`, and a natural-number
arithmetic bound. The hypothesis that every root has a private neighbor is
not established for arbitrary C4-free graphs and cannot be dropped.

## General verified infrastructure

The same packet contains the quadratic baseline, global maximum-set exchange,
endpoint deletion, private-neighbor charging, sharp small-anchor capacity,
uniform support counting and averaging, a C4-free edge bound, and the general
disjoint-neighbor-trace coupling. These may support continued research, but
do not supply the fixed positive exponent required by the exact root.

## Current mathematical gap

The separately reviewed private-optimality notes control mixed supports of
size two and record exact finite checks. Supports entirely in zero-private
roots and larger mixed supports remain unresolved. Edge-criticality supplies
exact alternating restrictions but, by itself, no quantitative gain. No
official checker acceptance, root proof, upstream PR, or merge is claimed.
