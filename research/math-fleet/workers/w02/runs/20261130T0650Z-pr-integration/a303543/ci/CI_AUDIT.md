# PR33: exact-head CI audit passed

**The unchanged check-proof workflow accepted the independently reviewed A303543 H1 proof.** The actual downloaded verdict is bound to the exact proof bytes, PR, head, CI checkout, prerequisite, checker, and library pin. No remote mutations were made by this reviewer.

## Accepted identity

| Field | Value |
| --- | --- |
| PR | 33 |
| Checked head | `bc6e24c9da95c40cd1653fab57a2726c878b015e` |
| Actual CI merge checkout | `e9a87cd67e4074576da355fd6156c66d70654c25` |
| First parent / validation base | `9b070864d45f608dd5f3a25c4c9df7e217fbebbe` |
| CI merge tree | `f9ee9187d2755876fb7350721be03d6d739f2fcd` |
| Run / attempt | `46373856024` / 1 |
| Job | `141696689312` |
| Verdict artifact | `15354954724` |
| Declaration | `OMA.solution` |
| Exact target | `OMA.R_oeis_a303543_R1.H1` |

Proof: `proofs/oeis-a303543.R1.H1.lean`, 21,594 UTF-8 bytes.

- SHA-256: `d7ba19286c061a51e5ef22f2a5d39023e72de7ec9dd1810bfadb2e23435dead5`.
- Git blob: `8cc64ba264829e65469624e8b5dd7094ba849a9f`.

The PR and actual merge diff add exactly this one file. The log identifies the checkout as the expected merge of this head into the validation base; the commit API confirms both parents. Run, job, and every job step completed successfully.

## Downloaded verdict and kernel evidence

The downloaded ZIP is 524 bytes, with SHA-256 `ff2d782c213c4ee0d58ff097b1a77a38e1f028fc0fb3f55c68d763d7d0999d99`. This matches both the artifact API digest and the upload log. The ZIP contains `pr.txt` with exactly `33`, and a verdict identifying the exact proof path and target, with `ok=true`, `verdict=accepted`, and `errors=[]`.

The retained compiler result is exactly:

```text
'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
```

There is no compiler warning or error in that verdict log and no forbidden axiom. Ordinary Node deprecation messages in the workflow setup/upload log are unrelated to the Lean proof result.

The unchanged checker appends the expected-target guard before compilation:

```lean
example : _root_.OMA.R_oeis_a303543_R1.H1 := _root_.OMA.solution
```

The inspected checker rejects a nonzero Lean exit and compiler error diagnostics before accepting. Compiler exit zero therefore follows from its accepted branch; the numeric return code is not separately printed in the job log. The final workflow gate also requires the verdict to be accepted.

## Bound sources and pinned execution

All six exact repository source files at the CI merge were downloaded and their Git blob hashes independently recomputed:

| Input | Git blob |
| --- | --- |
| Submitted proof | `8cc64ba264829e65469624e8b5dd7094ba849a9f` |
| A303543 reduction | `377e404bf71b6534defb898e76533f9f99d77e8c` |
| A303543 statement | `404f30346a3034207b9e91ee8c0615b72e4daaae` |
| `tools/check.sh` | `0863c4994bab16c572c45e96c10ce850144e9a47` |
| `tools/lint.py` | `914bb07844255fbc60d56444be5cb9542ddf0823` |
| `.github/workflows/check-proof.yml` | `4fae001ee37ca1939c5f26e07aab927b2a77c91f` |

The log records Lean v4.33.1 and formal-conjectures pin `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. That pin's manifest specifies Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The independent review downloaded and verified the exact pinned Catalan, central binomial, and natural binomial source files. The run reported a cache miss and installed the pinned toolchain.

## Independent mathematical review

The reviewed source hash is identical to the accepted proof. The independent parser accounts for all 301 branches: cases 0 and 1 are vacuous, and all 299 literal witnesses for 2 through 300 satisfy both positive-index conditions and the exact equation. Catalan values were computed by their convolution recurrence, independently of the author's generator and binomial formula. A separate Pascal-recursion check validates both private helper equalities, giving 70 / 5 = 14 and 252 / 6 = 42.

The source neither invokes the admitted parent theorem nor introduces an axiom, admission, native evaluation, custom tactic, or trust-changing option. The final kernel axiom report independently confirms that no admitted theorem enters the proof dependency closure.

Independent review SHA-256: `4aafeb2c8783e045fa223b5ffd0c1739af90ddbe0cd3fa3d48a9447fd907e441`.

## Integration review against newer main

Main at the integration review was `30af27d267d86e8f182232a920600d266c9f4037`. Although the overall tools, reductions, and .github trees had changed, direct reads confirmed byte identity for the exact A303543 reduction and statement, `tools/check.sh`, `tools/lint.py`, and `check-proof.yml`. The complete data and statement trees also match the accepted validation base.

The only changes between validation base and that main are the batch-check workflow, cache-warmer workflow, batch-check generator, and one unrelated Green14 reduction. These do not change this accepted ordinary check-proof execution or target dependency. The precise paths and source binding receipts are retained under `api/` and in the JSON audit.

Recommendation: retarget the same accepted head and integrate its one proof file while preserving main's newer files, after root's fresh conflict, check, and PR-state review. At this review snapshot PR33 remained an open draft against its validation base, with mergeability reported as clean. This audit does not claim the PR has already merged.

The result proves only finite H1 through 300. H2 and the unbounded parent remain open.

## Receipt hashes

- `CI_AUDIT.json`: `74fdcb248b67efc1766a6af3f5ea11cf9439660e18562b64c42fbda0f783c37a`.
- `SOURCE_MANIFEST.json`: `60ad5867f5a8bf652f8e6b42b1e63f0b56681579726a43c88d04e936c8ee384e`.
- `verdict.json`: `cc171b93f9786a1b84f302e18ef070298bf19731cee948ab7ebc8592d4a3f96e`.
- `job.log`: `fcfcc2eeb75d324e2450fd229f98f7975d4114c9d01a01792f2dcc2c80f770c1`.

The directory also preserves the original ZIP, exact proof and source snapshots, PR/run/job/artifact metadata, merge parents and trees, and the comparison against main.
