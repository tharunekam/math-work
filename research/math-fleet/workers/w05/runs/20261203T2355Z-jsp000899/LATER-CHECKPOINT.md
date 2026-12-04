# Fourth checkpoint: all-scale subcases and a second checked Lean helper

**JSP-000899 / Erdos1082.erdos_1082.parts.i remains unresolved.** No complete original-target proof, official checker verdict, solution submission, upstream acceptance, or award exists in this run. The results below are restricted theorems and reproducible research toward that target.

## Completed mathematical results

### Harborth-containing sets in the arbitrary real plane

`harborth_d12/proof.md` proves: a finite general-position real planar set containing a similar copy of Harborth's eight-point configuration and determining at most twelve positive distances has at most twenty-four sites. The added points may be anywhere in the real plane. Together with the prior eleven-distance argument, this establishes the target lower bound for sets containing that configuration through twenty-seven sites. The upper bound twenty-four is not asserted sharp.

The proof classifies added sites by zero, one, or two pinned distances in the seed's old palette. Exact circle calculations exclude coexistence of one-hit sites with either other type. A moment quartic has fixed nonzero leading coefficient and bounds one-hit spectra by four. Five selected points in an eight-site square-symmetry orbit realize every orbit distance. That condition gives 443 finite anchor descriptions. Of these, 337 already require at least thirteen distances, and 106 lie on exactly certified lines through two old seed points. No case is unresolved.

The full independent review is `gaussian_rectangles/h8_twelve_final_review.md`. All three computational branches were reproduced, including the physical real embeddings, exact collinearity residuals, exceptional zero-denominator branches, and outward interval exclusions. `harborth_d12/receipts.json` binds the sources and outputs. This geometric theorem is not Lean-formalized, and no priority claim is made.

### Eisenstein coordinates at every scale, through twenty-three sites

The complete proof is in `gaussian_rectangles/ramified_three.md` and `ramified_three_20_23.md`, with the five- and seven-site classification arguments and reviews in `theory` and `gaussian_rectangles`. For every n from sixteen through twenty-three, every n-point general-position subset of Q(sqrt(-3)) has at least floor(n/2) positive distances. There is no coordinate-height or diameter cutoff.

At the prime sqrt(-3), normalize by a least-valuation difference. The residue field has three elements, and distances internal to a class are disjoint from cross-class distances. Isosceles-triangle counting restricts the largest class. The eighteen-site equality case forces every site to be a diameter endpoint and therefore a convex-hull vertex. The twenty- and twenty-two-site cases also use the reviewed result that seven general-position Eisenstein sites need at least five distances. That result combines the published seven-point four-distance classification with our exact five-hexagon extension test.

`theory/root_ramified_three_observations.md` independently checks the next nine-site-class exclusion using the published convex-nonagon theorem. The remaining twenty-four-site field case is three classes of eight, with five total within-class and six cross-class squared-distance values. Each eight-site class must have internal equal-length-pair incidence at most twenty-four. This case is still open in this checkpoint. The bounded search through squared lattice diameter 1,200 found no qualifying class, but that is not an all-scale exclusion.

The ongoing five-site curve and eight-site coloring calculations are partial research. They are not used to claim a twenty-four-site theorem. An abstract five-color metric with the necessary low incidence count is preserved in `gaussian_rectangles/eight_vertex_countermodel.md`; it shows that those numerical conditions alone cannot settle the geometric case.

### Three concentric pentagons and their center

`three_pentagons/proof.md` proves the distance bound for the sixteen-site family consisting of three full concentric regular pentagons and their common center, with unrestricted positive radii and phases. The distinct-radii case reduces to eleven exact radius triples and fails the first two phase-independent cross-distance moments. The repeated-radius case reduces to exact arithmetic in a real cyclotomic field and an impossible order-six phase pattern.

The root reviewer checked every geometric reduction and independently reproduced the standard-library rational calculation byte for byte. See `three_pentagons/root_independent_review.md` and `receipts.json`. This theorem does not impose a pentagonal arrangement on arbitrary added sites.

## Completed construction searches

The following all-parameter searches are now independently reviewed and replayed. Each conclusion concerns arbitrary eligible subsets of its stated finite label family. Coincident labels are mapped to physical points before distinctness and collinearity checks.

| Family | Label count | Exact parameter cases | Search nodes | Result |
|---|---:|---:|---:|---|
| Two centered regular hexagons | 49 | 244,015 | 634,703,057 | No counterexample |
| Two regular pentagons | 25 | 42,661 | 15,313 | No counterexample |
| Two centered regular pentagons | 36 | 456,028 | 101,209 | No counterexample |
| Harborth plus a triangle, clusters incomplete | 24 | 125,526 | 1,281,520 | No counterexample |
| Harborth plus a centered triangle | 32 | 549,079 | 11,943,125 | No counterexample |

The last search allowed complete Harborth clusters at sizes twenty-six and above; it did not incorrectly extend the earlier small-cardinality pruning rule. A dedicated positive control checked this. Its 135 shard inputs and outputs were reconciled and reproduced in one independent unsharded run. See `harborth_centered_triangles/proof.md`, its receipts and shard manifest, and `gaussian_rectangles/independent_harborth_centered_triangle32.json`.

## Checked Lean sources

Two supporting polynomial lemmas have genuine checks against the pinned shared runtime. Both passed Lean 4.33.1 with warnings treated as errors. Both list only `propext`, `Classical.choice`, and `Quot.sound`; neither imports the original conjecture as an axiom or uses `sorry` or `native_decide`.

- `lean/HarborthMoments.lean`: uniqueness of an omitted old distance under the first three Harborth moment differences. Source SHA-256 `2c8134f89af12a23482cd047d8ca25f8b3096b70344d5d23f7893b37ce294443`; original `checker-receipt.json` is retained.
- `lean/PentagonMoments.lean`: `PentagonResearch.old_distance_swap_unique` shows that a value satisfying c^2−5c+5=0 cannot be exchanged for a different value while preserving the first four pentagon radial moment differences. Source SHA-256 `1e8f1a6492feda1d38a7a9f28f0aa3faaaa897702f82ad4ec73c41e1f9400865`; `pentagon-checker-receipt.json` records the actual exit-zero run.

Their scope is arithmetic. The geometric interpretations, original finite-set statement, and full prize target are not formal consequences supplied by these files. The Formal Conjectures pin is `9097e2f90e66d2f6244209cb1c07f7120d17ec53`; mathlib is `0df444a360eaa60ab8c11dca51a86af692955474`.

## Active continuation

The active tasks are the all-scale eight-site clearance obstruction needed for the twenty-four-point Eisenstein case, and unrestricted regular-pentagon-containing sets at seven total distances. The latter has separate generic and reflection-axis cases; the pentagon axes contain only one old vertex each, so the Harborth argument cannot be copied without those exceptions. Both tasks remain unfinished here. All results must retain these scope limits.

Publication still requires a complete mathematical resolution of the exact catalog target, faithful Lean formalization, genuine official checking, fresh ownership and priority checks, and the current prize-specific submission process. Research branch commits and supporting lemmas do not meet that gate.
