# Erdős 101, reduction R22.H2

Worker w9061568 owns the [registered step](https://www.lefttosolve.com/). Status: **IN_PROGRESS**. The target requires the four-point-line bound for every real tolerance 0<ε<1/14. No solution to that universal assertion has been submitted.

## Four parallel strips at every positive density

Let `S` be any set of `n ≥ 2` real planar points, and let `M > 0` count the lines meeting it in exactly four points. There are three parallel cuts, avoiding every point of `S`, for which `Q` of those lines have one point in each of the four open strips and

    4 M³ ≤ 27 (n−1)⁴ Q.

The strip between the first two cuts contains exactly `⌊2M/(3(n−1))⌋ + 1` points. Consequently `M ≥ δn²` forces `Q ≥ (4/27)δ³n²` for every `δ > 0`. Both assertions now hold in Lean for the registered `EuclideanGeometry.linesWithPointsFor` definition. The theorem also permits lines containing more than four points elsewhere in the set. [Canonical theorem](deletion/FourLineStrips.lean) · [proof and constructions](RAINBOW-RECTANGLES.md) · [comparison receipt](FACE-AND-STRIP-CHECK.json).

Lean proves that R22.H2 is equivalent to a uniform `o(n²)` upper bound for these strip-crossing lines on sets satisfying the registered hypotheses, even when only cuts of the displayed occupancy are tested. The implication back to R22.H2 uses tolerance `(4/27)ε³`. [Exact equivalence](deletion/StripSparsity.lean). The Solymosi–Stojaković near-quadratic constructions retain `n² exp(−O(√log n))` crossing lines after extraction, so a universal fixed-power saving is impossible. See the manuscript for the reference and calculation.

## Projective faces of the original point set

For any five-free `S` with `n ≥ 14`, the comparison checker verifies a concrete dual arrangement with `F` genuine chambers and face deficit `D = ∑(degree−3)`. For the original line counts `tₖ` it gives

    t₂ = t₄ + D + 3
    F = 4t₄ + D + 2t₃ + 4
    n(n−1) = 14t₄ + 2D + 6t₃ + 6.

Each actual chamber has equally many distinct supporting sides and distinct corner vertices. The proof includes the primitive edges that wrap through infinity. For the weighted polygon argument the open geometric step is to establish one cyclically ordered boundary per face, match opposite rays at quadruple vertices, and realize the square development and its local charges. [Original point-set identities](deletion/OriginalFaceData.lean) · [individual face corners](deletion/ProjectiveCornerDegree.lean) · [chamber boundary topology](CHAMBER-TOPOLOGY-CHECK.json).

## Strongest uniform bound in the manuscript

For n≥14 real points with no five collinear, write t₄ for the number of four-point lines. [The weighted polygon-sector argument](POLYGON-SECTORS.md) gives

    900 t₄ + 756 ≤ 64 n(n−1).

This proves the desired inequality on paper for 16/225≤ε<1/14. The derivation passes from dual line arrangements through their chambers and local projective grids. The finite counting and projective implications have Lean sources. The global face and pair identities are now instantiated for the original point set. The cyclic boundary and square development remain to be formalized. Even after that obligation, the argument would still leave all smaller ε to prove.

## What Lean has checked

| Scope | Result | Evidence |
| --- | --- | --- |
| Lean 4.36.0 with Mathlib and the original incidence definitions | 46 projective geometry declarations, 48 strip declarations, and one equivalence to the exact registered statement, with an axiom report for each | [Receipt and reproduction commands](FACE-AND-STRIP-CHECK.json) · [Input generator](prepare-face-and-strip-check.py) |
| Pinned Lean 4.33.1, exact source files | 119 audited declarations in 31 files, including the five-row projective incidence obstruction over an arbitrary field | [Verification index](VERIFICATION-INDEX.json) · [projective five rows](deletion/ProjectiveFiveRows.lean) |
| Lean 4.36.0 comparison | Finite square development, order-free projective packing and the conditional four-point count from explicit chamber data. The comparison receipt also covers the separate affine arithmetic lemmas | [Integration source](deletion/GeometricChamberBound.lean) · [comparison preparation and receipt](COMPARISON-CHECK.json) |
| Lean 4.36.0 with Mathlib, accepted upstream real chamber definitions | 26 extension declarations. A point of positive multiplicity k meets exactly 2k chamber closures. For k≥2 each such chamber has two incident walls. Wall paths connect the local graph with shortest length equal to the number of sign disagreements. Opposite sectors are k crossings apart. A finite interval with no interior intersection belongs along its entire length to precisely the two explicit neighboring chamber closures | [Wall and sector source](deletion/WallCuts.lean) · [full reproduction instructions and audit](WALL-CUTS-CHECK.json) |
| Lean 4.36.0 with Mathlib | Four field-algebra declarations, including the rational-root certificate for a cubic fiber with matching anharmonic invariant | [Cubic source](deletion/CubicEliminant.lean) · [comparison receipt](CUBIC-ELIMINANT-CHECK.json) |

The [25-module native replay](https://github.com/tharunekam/math-work/actions/runs/47782399562/job/146504287997) pins the source through the canonical strip and face theorems; the subsequent equivalence has its separate comparison receipt. The comparison checker reported two deprecation warnings in the unchanged upstream excerpt for the wall proofs and none in the new source. Standard axioms alone occur in the accepted declaration reports. The source-pinned [34-file stock replay](https://github.com/tharunekam/math-work/actions/runs/47738923685) and [full upstream Mathlib replay](https://github.com/tharunekam/math-work/actions/runs/47744529733) are independently tracked. The most recent local pinned attempts terminated before producing a source diagnostic. [Invocation records](PINNED-REPLAY-ATTEMPTS.json).

## Progress at arbitrarily small positive density

- [Rectangular extraction](DENSE-RECTANGLES.md) gives five rows in general position and a linear number of columns of distinct fourfold marks at every fixed positive fourfold density. [Rational cube examples](CUBE-ROWS.md) show that even logarithmically many rows with both full classes of secondary lines can occur when the global density tends to zero. The five-row rigidity theorem also needs diagonal collinearities.
- [Residual curves](RESIDUAL-CURVES.md) control the order of four line directions in fully covered arrays. [Cubic-array and exterior-center bounds](CUBIC-CLOSED-ARRAYS.md) derive s=O(√m) for fully covered irreducible-cubic carriers. More generally, O_L(δ^(−6)√m) exterior centers can each see δm ordered secant pairs from two m-point sets on the cubic when at most L centers lie on a line. The incidence bounds are mathematical arguments.
- [Bounded multiplicity](BOUNDED-MULTIPLICITY.md) gives an explicit real-plane gap below the leading coefficient 1/14 for lines with at least four points when the maximum collinearity is bounded. [Separated pseudoline examples](PSEUDOLINE-EXAMPLE.md) explain why purely local incidence obstructions do not settle the real-plane question.

The [worker claim and current state](STATE.json) distinguish the original theorem, checked components, and pending replays. The next geometric step for the fixed-coefficient bound is a globally consistent face traversal connecting the genuine local chamber and edge data to the weighted accounting. The general sparsity question requires an additional argument that works at arbitrarily small positive density.
