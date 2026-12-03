# Green14 H4: exact statement and finite obstruction

## Scope and verification status

This note explains the existing w04 candidate for
`Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H4`.
It concerns the first red point after a blue midpoint being **117 or 118**.
It does not assert the full Green14 conjecture.

The exact Lean source has SHA-256
`8fd743d6b97aa4e1c9a85f3a17219b579a653c91c74b922bcc36afcb34d6ff15`
and Git blob `17fb3d1b0eb42446be016e4d8a15c7d5342d22c2`.
It is an inherited w04 candidate, with the original attribution retained.
Its endpoint transfer and generic finite-checker foundation credit the
repository's canonical PR 118 and the earlier midpoint checker.

As of 2026-12-03 08:26 UTC, the independent source review and the complete
native geometric replay have passed. The four unchanged canonical Lean
prerequisites have compiled successfully. The unchanged official checker
is running on the candidate; **there is no full-source Lean verdict or
upstream acceptance yet**. This explanatory note is not a checker receipt.

## The endpoint transfer

Let the integers from 0 through 216 be colored red or blue. Suppose:

- 108 is blue;
- the first red point after 108 is `p`, where `p = 117` or `p = 118`;
- there is no red arithmetic progression of length 3;
- there is no blue arithmetic progression of length 15.

The registered goal is to find an integer `d` with `1 <= d <= 108` for
which both `217 - 2*d` and `217 - d` are red. In the Lean statement these
points and the bound on `d` are expressed using `Fin` types.

Extend the coloring by making point 217 red. The finite obstruction proved
for each of the two values of `p` says that this extended 218-point board
must contain a red 3-term or a blue 15-term arithmetic progression.

A blue progression cannot use the new point, because 217 is red. A blue
progression wholly within the old board is excluded by the hypothesis.
Likewise, a red triple wholly within the old board is excluded. Any new
red triple must end at 217, so it is
`217 - 2*d, 217 - d, 217` for a positive `d` with `2*d <= 217`.
Consequently `1 <= d <= 108`, and its first two entries prove the goal.
The Lean theorem `endpoint` handles the finite-index conversions and
natural-number subtraction explicitly.

## The two finite obstruction problems

For a fixed `p` in `{117,118}`, points `p` and 217 are red, and every point
from 108 through `p - 1` is blue. The remaining colors are unrestricted.
We rule out every extension with neither forbidden progression.

There are exactly 1,590 legal 15-term progressions on this board: for
each positive difference `d` from 1 through 15 there are `218 - 14*d`
possible starting points. Their sum is 1,590.

Represent a search state by the selected red points `R` and a set `A` of
points still allowed to be red. Every compatible coloring must make
points in `R` red and points outside `A` blue. Initially, `A` consists of
0 through 107 and `p` through 217. The two prescribed red points are then
selected, with the following propagation rule applied.

When a point `x` is selected red, each existing red point `r` forbids the
third points that would complete a red arithmetic triple: `2*r - x`,
`2*x - r`, and `(r+x)/2` when the latter is integral. Only board points
are relevant. For example, selecting 117 and 217 rules out 17 and 167.
Every such removal is justified by the prohibition on red triples.

Consider a 15-term progression containing no already selected red point.
Its intersection with `A` must contain a red point; otherwise it is
entirely blue. Three operations therefore preserve exhaustive coverage:

1. If the intersection is empty, the state is contradictory.
2. If it is a singleton `{x}`, select `x` red and propagate.
3. Otherwise, choose a point `x` in the intersection and cover both
   possibilities: select `x` red, or remove `x` from `A` (make it blue).

The choice heuristic uses the first shortest remaining progression and
then its smallest available point. The heuristic affects cost; the
soundness argument relies on the exhaustive branches and justified
propagation. In Lean, `Compatible`, `choose_compatible`,
`erase_compatible`, and `checkWith_sound` express these invariants and
prove that a successful Boolean check closes the state.

## Exact source decomposition and independent replay

The source explicitly decomposes the two initial states into smaller
residual searches. All state edges, root assemblies, and explicit
singleton forcing steps were checked against the exact source bytes.

| First red point | Explicit states | Split nodes | Forced nodes | Residual leaves | Residual search steps |
| --- | ---: | ---: | ---: | ---: | ---: |
| 117 | 1,336 | 660 | 15 | 661 | 28,472,016 |
| 118 | 1,869 | 923 | 22 | 924 | 41,368,311 |
| Total | 3,205 | 1,583 | 37 | 1,585 | 69,840,327 |

Every residual leaf in the Lean source invokes `check_sound` with fuel
218 and a `decide +kernel` equality proof. The independent replay used
ordinary geometric point sets, separately enumerated the progressions,
and traversed all 1,585 residual leaves. Every leaf closed. Maximum
residual action depth was 41 for `p = 117` and 40 for `p = 118`.
The replay's totals and largest-leaf counts agree with the frozen
construction manifest.

The source stores point and progression information in packed natural
numbers. The independent program checked the connection between those
constants and the geometric rows: row incidence, four-bit field bounds,
initial masks, and the index decoder. The native replay is additional
evidence; only a successful official Lean invocation establishes the
required formal acceptance.

The reproducible replay, complete per-leaf table, result, and archive
comparison are in `independent-leaf-replay/` in this run directory.
`evidence/independent-review.json` records the source-level review.
The official attempt and final verdict, when available, must be read
from their actual receipts rather than inferred from this note.
