# Completion of the incidence searches for E64

Session `sess-20261210-0059-a615` on the claimed H2 reduction.

## Scope

The two search theorems work with a cubic 35 by 35 incidence relation
`R` satisfying `ValidInc 35 R`. The mathematical reduction to their
hypotheses and the classification of a distant five-clique are separate
theorems. The certificate generators supply numbers. The Lean kernel
checks the order, every inference, the branch coverage and the final
contradiction using ordinary definitions and `decide +kernel`.

## Binary product

`Cage70.Strip.replay_seven` rejects the four labelings of a seven-rung
strip when each entry of the distant-incidence product is at most one
on each side. Its hypotheses include all strip steps and the prescribed
distance marks between the rails two rungs apart.

Write G for mandatory incidences, U for their upper bound, A for mandatory
distant pairs and P for their upper bound. For a vertex x and an opposite
vertex z, each element of A[x] intersect G[z] contributes a distinct
witness to the product. There can be at most one. Balance identifies
the exact witness count with the count in the opposite product, whose
witnesses are contained in U[x] intersect P[z]. If the latter upper
bound consists of one label while the first lower bound is nonempty,
that label supplies both a forced edge and a forced distant pair.
A missing walk of length at most four is certified by disjoint upper
bounds on the two radius-two neighborhoods.

Each branch resets provisional deductions, retaining the original strip
constraints and selected edges. The checker folds all unused opposite
labels into one branch only after verifying that none occurs in either
table. The swap lemma carries any actual completion to that branch.
All other new incidences must be explicitly covered.

| Pattern | States | Terminal contradictions | Inference hints |
| --- | ---: | ---: | ---: |
| 10 | 20 | 1 | 5 |
| 01 | 20 | 1 | 5 |
| 11 | 55 | 12 | 84 |
| 00 | 1,504 | 568 | 4,623 |
| Total | 1,599 | 582 | 4,717 |

[Run 48468825059](https://github.com/tharunekam/math-work/actions/runs/48468825059)
compiled all four trees and the final theorem. The exact generated
sources and digests are in `../../perfect/review/verified/`.

## Nonbinary search

`Cage70.TwinSearch.replay` takes a valid incidence relation, a symmetric
partial table of forced edges, membership of the table in the ordered
list of 174 starts, and the absence of a distant five-clique on either
side. It derives false. It uses no binary bound on the product.

* The upper bound U[x] includes known neighbors. A new label must have
  remaining capacity, must avoid previously proved forbidden edges,
  and cannot be reached by a known odd walk of length at most seven.
* A proposed edge is excluded when inserting it makes the resulting
  upper bound at the same vertex have fewer than three labels.
  A member of an upper bound of size three is forced.
* At a branch, the opposite labels with identical current incidence
  rows are interchangeable, since exchanging them preserves the
  selected graph and absence of a distant five-clique. The checker
  inspects the entire rows before using this identification.
* A branch closes either by a degree shortage or by five labels with
  pairwise disjoint upper bounds on their radius-two neighborhoods.

The literal construction closes 14,999 search states over all 174
starts, including 26 five-clique leaves. [Run 48469877573](https://github.com/tharunekam/math-work/actions/runs/48469877573)
checked all thirteen blocks and the final assembly. The source files
and detailed receipt are in `checked/literal/`.

The compact construction ranks branch choices separately for each
starting table. It stores the same ordered starts through the Lean
function `Cage70.Twins.packedSeed`. Its 10,908 states comprise 5,123
forced edges, 2,796 forks, 2,969 degree shortages and 20 five-clique
leaves. The 7,322 additional pruning instructions are checked locally.
The generator independently decodes every packed integer and compares
the resulting proof tree to the original C++ transcript.

[Run 48470368827](https://github.com/tharunekam/math-work/actions/runs/48470368827)
checked the compact `TwinReplay.lean` in 692.68 seconds. The complete
receipt is in `../compact/checked.json`. Use the compact or the literal
version of the theorem in a given build. The two alternatives intentionally
use the same top-level names.

## Replay cost

The binary job compiled its ten new modules in 197.78 seconds. The
largest single tree took 134.49 seconds. The literal nonbinary job
compiled its modules in 456.81 seconds of wall time using two workers
for most independent blocks. The thirteen block compiler timings sum
to 696.40 seconds and the final assembly took 10.49 seconds. These
figures exclude runner setup and restoration of pinned dependencies.

Choosing branch rankings per seed reduced the nonbinary payload from
464,203 bits to 325,847 bits. It also reduced the largest tree from
1,698 to 1,197 search states. The compact 85,738-byte version computes
the initial tables and checks nine groups of certificates in one module,
so its 692.68-second timing includes the computed starts. These modular
timings do not measure a complete upstream submission.

## Verification

The recorded Lean version is 4.33.1, formal-conjectures commit
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib commit
`0df444a360eaa60ab8c11dca51a86af692955474`. The checked top-level
theorems use `propext`, `Classical.choice` and `Quot.sound`. Each
receipt gives the compiler command, source digest, object digest,
standard output, run, job and artifact digest. The generated files in
`checked/literal/` have also been regenerated from the original C++
solver and independently compared with the artifact source digests.

To repeat just the independent graph-distance audit against the concrete
tables from the repository root, run

```sh
python3 verification/session-a615/seven-distance/compact/audit.py
```

The audit reconstructs every decoder operation from the numeric literals
in the compact Lean file. Its output is separate from the Lean receipt.
