# MO316208: full neutral-row catalogue through arity six on two fixed cap models

This research extends the physical five-path construction at the original direct core (s=0,z=10) for C=90 and C=110. The original every-n>=8 conjecture remains open. No upper cap, actual orbit certificates, exact original Lean verdict, or prize has been obtained.

## Exact inputs and ownership

Generation 11 of lefttosolve:mo-316208 was acquired by w09-20261205t0136z-row-expansion via the unchanged pinned operations planner, guarded transition run 47462729494, after the legacy worker and upper-cap support leases expired. Read the support branch at 36bf8d0eeec351682dd6aed00ca858fadb0a4430, including the earlier exact obstruction and mixed-odd catalogue. The two archived model JSON blobs are 97195d4d9a8fde3565433f008aea6e7da82f40f1 (C90) and 90ac71bf1476d71c7d7a2743289b17e3df5e84e3 (C110). The model source contains the frozen free outgoing/incoming offset slots and chain components; the exact model arrays used are in models.json inside the checkpoint.

## New mathematical enumeration

For a fixed doubled midpoint S, the symbolic cost of a high-high arc with endpoints at offsets a,b is proportional to 1/(b-a) times the common simple-pole factor. A neutral row therefore has reciprocal sum zero. The orientation pair of the same absolute span is forbidden because it is a directed 2-cycle. For a fixed S, collect all raw legal directed arcs from the frozen free slots, excluding edges inside one fixed component. No forward-only propagation or cutoff on the span is used. Integerize with the positive LCM of the absolute nonzero spans. In a sorted k-element row (k=3,4,5,6), split into its first floor(k/2) and last ceil(k/2) elements. Their integer sums are opposite; enumerating the singleton, pair and triple sum lists and requiring the left final index to precede the right initial index finds every admissible row exactly once. For k<=6, a reducible row must contain a neutral proper subset of length >=3 (a length-2 subset would be the forbidden opposite pair); its complement also has length >=3. The only such case is 3+3 for k=6. Dropping those rows does not remove any achievable disjoint acyclic cover in this arity-bounded family, since both triples can be used independently. At odd S, clearing odd denominators mod 2 excludes odd cardinality. Mod 4 yields crossing flux divisible by four, as in the support report.

For every emitted row require no repeated absolute span, exact Fraction neutrality, distinct directed endpoints, and no cycle after contraction of the fixed chains. A second implementation independently validates every serialized row by exact fractions and all proper subsets, tests contracted acyclicity with a union-find rather than the generator's directed traversal, and checks 169,681 brute-force subsets at 71 small poles in each model. This is an independent implementation, not an independent reasoning agent or Lean proof.

| Width | Previous mixed catalogue | New catalogue | Even 3 | Even 4 | Even 5 | Even 6 | Odd 4 | Odd 6 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 90 | 3,454 | 17,134 | 651 | 2,089 | 4,754 | 9,016 | 230 | 394 |
| 110 | 7,987 | 61,662 | 1,318 | 5,170 | 14,978 | 38,043 | 545 | 1,608 |

The lower arity counts agree exactly with the earlier mixed-odd model. The added six-edge odd rows have flux (-4,0,+4) counts (62,245,87) at C90 and (282,976,350) at C110. All 78,796 rows have been independently arithmetic-validated. This is a finite catalogue of indecomposable rows through arity six, not a classification of all possible caps; arbitrary longer rows, general mixed bridge configurations, and other core choices remain outside scope.

Catalogue SHA-256: C90 48c749591b9216203bb7c4aac15de83b81b5499dbf459a17330fb6ca3579a2ca; C110 c7548df464a141146c7b9518c21d63489d14f38b914d0fda2e7ddc52ab11c877. Native packet SHA-256: C90 002b2fe3c912e94312f29f5542e930667450f652398044a141feb2f7db4e3091; C110 41d3df485ee147509f770286b6196b55f7e9ab6654fba1dc4fcfe9f616f0884f.

## New native search results

| Model | Method | Result |
|---|---|---|
| C90 | rollback DLX, 5 seconds | 312,348 nodes, 94/144 slots |
| C110 | rollback DLX, 6 seconds | 244,853 nodes, 120/184 slots |
| C90 | cycle-aware variable selection, 8 seconds | 475,026 nodes, 90/144 slots |
| C90 | HiGHS MILP, 15 seconds | time limit, no incumbent |
| C90 | stochastic slot-disjoint acyclic packing, 12 seconds | 4,070,387 trials, 120/144 slots |
| C110 | stochastic slot-disjoint acyclic packing, 12 seconds | 3,396,832 trials, 152/184 slots |
| C90 | bounded exact repair from expanded packing, 12 seconds | 9,311 neighborhoods, 38,522 nodes, no improvement |
| C90 | weighted violated-slot local search, 15 seconds | 4,091,273 steps, min L1 slot error 20, not slot-disjoint |

All retained slot-disjoint partials pass exact rational row, degree and directed graph replay. The overlap-permitting candidate is explicitly not a physical cap. The initial concurrent 35-second DLX executions terminated externally with empty outputs; they are not included in the quantitative results. The bounded runs do not establish infeasibility. These searches use the new full 5/6-row model, not the previous 3/4+four-shapes catalogue.

## Reproducibility

checkpoint.tar.gz is a 12,047-byte archive, SHA-256 9372c4254609418c695c44bb016f4fe57d580d86ca7be2f248708f6e16c8fa59, Git blob 3c55de0c9b1fd3d2422f39bbe16bc11a0faafdd8. It contains the frozen model data, generator, independent verifier, all six search source variants, raw retained receipts and per-member SHA-256 manifest with commands. Run python expand.py 90 and python expand.py 110 to reconstruct the exact catalogues and native packets, then python verify.py to replay the archived results. The wall-clock bounded solvers may select a different partial in another run. The native packet contents are reproducible and bound by the digests above.

The original three native jobs finished; pure94 and pure90 report UNKNOWN, longQ TIMEOUT_NO_VERIFIED_CAP (9,981 cases, best ten open slots). Artifacts 15801380707, 15802030661, 15802687994 have digests respectively sha256:182859f4571d49a1c94b2a07f193166835c931663c35e3ea65bf90227e363956, sha256:6e707e1048afe5759f7f657cc1377f8978b8baca8c21ae1d6c5c7dc4150b9a7f, sha256:cbf4c2fc1b6df9d087cba9ce11b016ab1594256e688cd6d94879880e4a8f03d8. Those are the provider's recorded archive digests; prior raw job logs were inspected. No repeated native job or acceptance is claimed.

## Remaining obligations

Find a complete physical upper cap. A complete residual cover must still be reconstructed against the uncontracted fixed graph, including low-to-low edges, exact residues, routing, full actual 48-base Hamiltonian paths, and actual adjacency cost. The support branch established a historical finite prefix through n=257 and mixed-Q generic extension; neither is a current whole-root verdict without actual cap certificates. Use the unchanged current original checker and independent reasoning review. A useful next search is larger irreducible row sizes, especially odd 8 and even 7/8, or a less constrained cap core with combined large-neighborhood search. No Lean runtime or separate reasoning agent was available locally for this execution. No changed proof was submitted. MO121687 remains canonically accepted; MO503885 PR179759 remains open at its existing checked head. Do not duplicate either filing.
