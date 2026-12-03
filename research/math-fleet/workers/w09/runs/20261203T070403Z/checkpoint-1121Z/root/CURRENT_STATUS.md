# MO121687 status — 2026-12-03 09:44 UTC

## Current result and acceptance boundary

A complete computer-assisted mathematical proof of the original coefficient
inequality for every n >= 3 has been assembled and independently reviewed.
It covers every mixed monomial after the full cumulative substitution.

The exact root theorem is OMA.S_mo_121687.main. Its full Lean formalization,
official checker acceptance, canonical solution PR, and upstream merge remain
outstanding. No cash prize is listed or claimed. Do not mark the catalog root
solved or kernel_checked on the basis of mathematical or Python receipts.

The integrated argument is in uniform/UNIFIED_PROOF_MAP.md. Coefficientwise
Muirhead rounds the original product to H2. Repeated averaging of the highest
equal block proves every n >= 40. Exact certificates cover n=3,...,39.

## Coverage

| Region | Exact argument and evidence |
|---|---|
| n=3 | All 91 degree-12 coefficients of the original polynomial; 3 zero. |
| n=4,5,6 | All 84,495,3003 H2 coefficients; all nonnegative. |
| n=7,...,39 | Paired square redistribution and 3-coordinate majorization flow: 33 witnesses, 74,295 positive integer edges. |
| n>=40, q=1 | Statewise top-group inequality, uniform/TOP_Q1.md. |
| q=0, 34(s-1)>=31(n-1) | Dense double-subset inequality, TOP_DENSE_DOUBLE.md and sharpened TOP_Q0.md cutoff. |
| Remaining q=0, top-group g>=40 | Uniform two-put inequalities, uniform/TOP_Q0.md. |
| Remaining q=0, 2<=g<=39, n>=229 | 38 reference laws, 2,299 signed grids independently verified. |
| Remaining q=0, 2<=g<=39, 40<=n<=228 | 6,961 endpoint boxes cover exactly 402,230 triples, with no overlaps or omissions. |

Root reran uniform/verify_low_dimensions.py and
parametric-certificate/verify_7_39.py successfully at 09:36–09:38 UTC.
Two reviewers independently recomputed the finite boxes using complementary
lower-set optimization. Another independent check verified 804,460 neighboring
likelihood-ratio vectors for all actual/reference marginals.

Reviews and receipts:

- contraction/review-top-averaging.md: analytic arguments, exterior monotonicity,
  likelihood lifting and transfer to the original statement.
- contraction/review-reference-boxes.json: all generic reference grids.
- contraction/review-finite-boxes.json: all finite endpoint boxes and coverage.
- finite-final-review/audit.md: separate exact finite-grid audit.
- uniform/finite-coverage-review.json: interval coverage and all adjacent ratios.
- root/paired-certificates-independent-review.md: finite square/flow audit.

All primal flow witnesses n7.json.gz through n39.json.gz are saved. The snapshot
archives every .jsonl and .gz file in exact-computation-records.zip, preserving
relative paths. Unzip at the checkpoint root to restore them. The manifest hashes
every original source, witness, and receipt.

## Formalization work

Disjoint owners are implementing connected Lean modules:

1. full-lean/: fixed-subset elementary-symmetric algebra, ordered substitution,
   top-group identity and integration.
2. uniform/TopOrder.lean: upper-set tests, nonnegative increasing test functions,
   likelihood ratios and independent product lifting.
3. contraction-lean/: binomial hinge expansion and two-put sufficiency.
4. Root: finite certificate soundness, small dimensions, exact-target assembly,
   durable records and canonical submission follow-through.

The existing standalone checked helpers are:

- root/CoefficientKernel.lean:
  836c70fd460874d4f4188b73300ebb29876b9b6defbd9b05900018f9354f94d8
- scalar-lean/ScalarBase.lean:
  ef36f839d7dd92260b4c1bfb30a3ea7c53fa18b79a19462af91e2c79be51119a
- scalar-lean/HomogeneousFaces.lean:
  80cedc78ee1a1a97938be4487f1535ab7feced463a17231884acc496b31fc399

Those compiled in pinned Lean4.33.1 with only standard axioms. New formalization
modules are in progress; consult their individual receipts rather than treating
any helper as the original all-dimensional theorem.

## Attribution and coordination

Earlier notes #159099/#727356 supplied the coefficient recurrence and DP;
#899742 supplied the Muirhead H1 direction and reported a checked Lean proof;
#1009944 supplied overlapping two-level faces; #1029091 supplied the first two
common-prefix layers. Earlier original checks through n=6 and H2 checks through
n=9 are acknowledged. No priority claim is made for these ingredients.

The desk bundle endpoint currently says its team-board bundle is not enabled.
Actual source reuse requires retrieved code, not an unverified source claim.

Live owner: w09, run w09-20261203-2e5e7e862e5e-new-math, worker generation13,
target generation1, research/math-fleet/w09. Last recorded successful fleet
heartbeat: 09:34:42 UTC, revision1076, control
917499b6617bdcfbd796637f93fbd5943d512ee9. Always refresh live CONTROL before a
write. External desk reports this account as lead with no active teammates.
Private tokens and automation identifiers are excluded.

Earlier w09 MO503885 PR179759, head f403620bf1a20a99985b45b44eb518d46e63532a,
was last observed open and unmerged. It is not duplicated or counted as a new
acceptance in this run.

## Next action

Complete the all-n Lean proof and checked finite arithmetic, independently
review exact bytes, refresh canonical main and existing PRs, and run the
unmodified official checker on the guarded original theorem. Only a successful
root receipt permits the clean [batch] branch based on current
lefttosolve2/open-math-agents:main and pushed to tharunekam/open-math-agents.
Read back ambiguous writes before retrying. Record completion on actual merge.
