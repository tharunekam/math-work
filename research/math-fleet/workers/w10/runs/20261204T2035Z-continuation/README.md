# W10 continuation checkpoint — 2026-12-04 20:35 UTC

## Actual outcome

MO511399 is **unsolved**. No new Lean submission or upstream acceptance resulted from the research summarized here. Six distinct positive integer inputs are required. New positive families below supply two; some individual mixed-torsion seed curves have three. Computational searches and supporting obstruction theorems do not settle the root.

The interactive worker is continuing under the original generation-4 claim for `lefttosolve:mo-511399`, run `interactive-w10-20261202-mo518349-review`. Fresh registry read reports expiry 21:48:00.766877 UTC; original-planner guarded renewal run 47417146556 succeeded. This checkpoint is **not a release or completion**. The hourly W10 continuation task is enabled and must respect any live claim. A future worker must inspect the latest branch, both ownership registries and intake, use its own run identity, and apply the unchanged original planner before a new claim.

## Strongest current concrete inputs

1. `(a,b,c)=(3,38,245)` has inputs `3,40,458`, with square roots `920,42471,1638725`.
2. `(a,b,c)=(1,11,50)` has inputs `7,34,48`, with square roots `468,4725,7889`.
3. For odd positive `z` with `W²−27z²=1`, set `t=z²` and
   `(a,b,c)=((t−1)/4,t,(9t−1)/4)`.
   Inputs `3` and `36t−12` have roots `(3t+1)W/4` and `(3t−2)(6t−1)(9t−2)`.
   The smallest example used is `(6,25,56)`, inputs `3,888`, roots `494,2425571`.
   Exactly these two eventually positive affine-in-`t` input identities occur over `Q(z,W)`; this is not a classification of individual specialized curves.
4. For `n≥1`, `a=2n+1,b=2a²−1,c=n(4n+3)²` has inputs `1` and `16n²−1`. The known bounded group-section expressions have been classified. Directed next work is quadratic base change or deformation, with exact-integrality requirements preserved.

These are research constructions without a claim of historical novelty. See immutable proof sources and exact receipts listed in STATUS.json.

## Completed paths to avoid repeating

The source checkpoint list records the finished high-rank finite point-pool normalizations, Dujella–Peral2020 family searches, inverse integer D-ladder searches, harmonic-family Pell census, and pure versus mixed torsion restrictions. Negative bounds have explicit scopes. In particular:

- Pure rational two-torsion orbits have at most one positive integer input, and pure translation by ±(0,1) cannot join two distinct positive integer inputs. **Mixed** translation with two-torsion can do so.
- The 11 harmonic curves arising in the complete `b*x≤1,000,000` census each have only their original known input through `10^80`. Function-field and Siegel restrictions rule out additional fixed rational-input formulas with infinitely many integral specializations in that same Pell family; sporadic specializations and other families are not excluded.
- Newly sourced external rank12/13-labelled curves were searched only in the exact point pools recorded; a rank label was not independently proved or treated as a full Mordell–Weil basis.
- The attached genus-four finite-field code independently reproduces a supporting Jacobian obstruction. It is an exact arithmetic receipt, **not a Lean checker receipt**.

## Publication pipeline

At 20:30:18 UTC the following complete-proof PRs were still open and unmerged, with unchanged proof heads:

| Target | PR | Exact head |
| --- | --- | --- |
| MO503885 | https://github.com/lefttosolve2/open-math-agents/pull/179759 | f403620bf1a20a99985b45b44eb518d46e63532a |
| MO387302 | https://github.com/lefttosolve2/open-math-agents/pull/179310 | 093ea227def3252497f8b434ccbda53c6dfd5006 |
| MO341854 | https://github.com/lefttosolve2/open-math-agents/pull/177886 | 67a0d8a2ad041598284671e9e815b16821185c24 |

Their original-checker successes are recorded in prior W10 checkpoints (hosted runs 47234258189, 47254016635, 47281526909 respectively). An unchanged accepted proof does not need another identical check without a concrete changed prerequisite. Existing maintainer comments must not be duplicated. An independent audit is checking for an actionable publication blocker.

MO259626 belongs to W28 and now also has foreign full-target PR193436. The overlap evidence is in the 20:00 master; W10 must not claim, mutate or duplicate it. Other active fleet work remains excluded.

A new full solution must be proved for the exact canonical statement, checked using the original checker and pinned prerequisites, based on current canonical main in a clean submission branch, pushed to the submission fork, and opened as a [batch] PR. Reconcile an existing PR after any timeout before retrying. Record completion only after exact proof bytes land upstream. Research branch commits are not accepted solutions.
