# A267861 finite H1: explicit arithmetic certificate

## Exact registered obligation

This candidate proves exactly `oeis-a267861.R1.H1`:

```lean
∀ n : ℕ, 1 ≤ n → n ≤ 1000 →
  ∃ t u v w x y z : ℕ,
    t ≤ 1 ∧ u ≤ v ∧ 0 < v ∧
      n = 2 * t + u ^ 4 + v ^ 4 + 2 * w ^ 4 +
        3 * x ^ 4 + 4 * y ^ 4 + 6 * z ^ 4
```

The original lower and upper bounds, equality orientation, seven natural witnesses, and all three side conditions are retained literally. The submission is `proofs/oeis-a267861.R1.H1.lean`, declaring `OMA.solution : OMA.R_oeis_a267861_R1.H1` and importing only the existing reduction.

The frozen proof has 61,377 bytes, SHA-256 `ec766b9c6608b2346b7934db1af64f298faf56053679c0a325261043244e5cdd`, and Git blob `1c6f715ec85b7a8e9df0353e81bf1a86770363da`. Its 1,000 branches cover every n from 1 through 1000 in order.

## Ordinary finite proof

For each n in the stated range, the complete `witnesses.json` supplies one tuple (t,u,v,w,x,y,z). Direct integer evaluation checks that every tuple has t≤1, u≤v, v>0, and the displayed weighted fourth-power sum equal to n.

A complete search requires only t∈{0,1}, 0≤u≤v≤5 with v≥1, 0≤w,x≤4, and 0≤y,z≤3. All summands are nonnegative. The first excluded values already exceed 1000: 6⁴=1296 for v, 2·5⁴=1250 for w, 3·5⁴=1875 for x, 4·4⁴=1024 for y, and 6·4⁴=1536 for z. The ordering condition bounds u by v. The t bound is already an explicit part of H1.

There are 20 allowed ordered pairs (u,v); together with the other bounds this gives 2·20·5·5·4·4=16,000 tuples. The standalone generator traverses them in lexicographic order and keeps the first representation for each required n. Every input is represented. Completeness explains the enumeration, while correctness of the submitted certificate depends only on the explicit witnesses and their checked identities.

The endpoints are included:

- n=1 uses (0,0,1,0,0,0,0), contributing 1.
- n=1000 uses (0,0,5,2,3,1,2), contributing 625+32+243+4+96=1000.

Both tuples satisfy the ordering, t bound, and positive-v condition. Other coordinates are natural numbers and may be zero. The original premise excludes n=0, while its upper bound excludes n>1000.

In Lean, `intro n hmin hmax` keeps the original premises, and `interval_cases n` splits the exact finite range. Every branch supplies seven literal numerals; ordinary `norm_num` proves the three side conditions and the equality. The Python enumeration is not a trusted component of the Lean proof. There is no native evaluator, `sorry`, or added axiom in the candidate.

## Resource policy and static verification

Before selecting options, the unchanged original `tools/lint.py` was inspected. It permits numeric `maxHeartbeats`, `maxRecDepth`, and the listed synthesis-resource options only when scoped with `in`. The candidate uses finite, theorem-scoped `maxHeartbeats 4000000` and `maxRecDepth 4096`, providing headroom for the 1,000-case proof. These are resource budgets, not proof assumptions or changes to the statement. No unlimited setting is used, and their actual sufficiency still requires the hosted Lean run.

The original current static checker returned exit 0, `ok: true`, the exact step target and theorem, and no errors. `LINT.json` and `LINT_BINDING.json` preserve the result and exact input blobs. `run_static_lint.py` reproduces this unchanged-checker invocation using cached Git blobs with lazy fetching disabled. Complete data blobs are supplied through sealed memory files to avoid disk duplication; no checker or catalog bytes are modified. Temporary staging is removed afterward.

Independent review reconstructed the entire Lean file and literal guard, checked every supplied tuple, and confirmed the exact H1. A separate generating-polynomial convolution with reverse witness reconstruction covered all 1,000 inputs and produced 588 different valid witnesses. Its evidence is preserved under `../a267861_review/`.

## Source identity and prior work

The statement/reduction source pin is `928164636c735a5132ef08cec16ae0d8703d8386`. The controller verified that the bounded deltas from the admitted `a2e84e16313577c6f3c368337a65aff55477d991` add only four other accepted proof leaves and do not change this source or checking policy. The preserved reduction blob is `4d38beda0ec0541fc844319e9b2cdffd5c7787d3`; the parent statement blob is `538ae6dfd9aeca1d9673fa40b5088e7de5a2a5b8`. Both exact prerequisite byte sequences were also verified at the unchanged official-checker commit.

The existing reduction and its recorded earlier finite kernel-verification claim are credited to **@prathameshnium**. The parent statement formalization is credited to **@Interne52105110**. The earlier packed-table certificate was not recovered in the permitted owner-repository review. This explicit certificate fills the existing registered finite leaf and makes no mathematical novelty claim.

**Formal status: static lint and independent arithmetic/source review passed; actual hosted official Lean acceptance remains pending.** No local Lean runtime was installed or invoked. The controller owns proof/request commits, runtime verification, publication, and coordinator changes. Proof-source commit identity is kept separately from the statement/reduction pin. H2 for n>1000 and the unbounded parent remain separate obligations; the imported parent's existing placeholder is not invoked by this candidate.
