# Independent hosted verification review: A343387 finite H1

**Verdict: PASS.** The authenticated hosted run accepted the exact previously reviewed proof of `oeis-a343387.R1.H1` using the pinned, unmodified official checker. The downloaded archive binds the actual source, compiled submission, root-qualified statement guard, successful exits, and allowed transitive axioms. This review performed no additional Lean run and made no remote changes.

## Exact identities and scope

| Item | Exact identity |
|---|---|
| Workflow/request commit **W** | `976ae2509975fd507dd7bb7a1e9e404aa06d4092` |
| Proof-source commit **S** | `d1ce5feac691bc05027cac9f436f42ef19c527b9` |
| Proof SHA256, 15,149 bytes | `c57dbc9255ef9d6ee8562e415fd8ed78a59a00c1e1b775c18d994ff757045d40` |
| Proof Git blob | `898bcb569f63deecf78acc8f0b36d67ced8046d0` |
| Compiled submission SHA256, 15,242 bytes | `b2ae7df93c6105fb073f0bc6d892902f3ab45cd234ad57dd0c863913e791e976` |
| Actual run / job / attempt | `46388473429` / `141744675050` / `1` |
| Artifact / archive size | `15360759586` / 17,408 bytes |
| Authenticated archive SHA256 | `5cd343c4bff951f5378d93db513c4fe3733eca436a696b7a1fd468e357f9b2ed` |

The [actual run](https://github.com/tharunekam/open-math-agents/actions/runs/46388473429), its job, and artifact metadata independently retrieved through the authenticated connector all identify **W** and successful completion. The archived request and source validation identify **S**. These commits have distinct roles: W supplies the workflow, adapter and request; S supplies `proofs/oeis-a343387.R1.H1.lean`. The mathematical artifact's source identity is S.

The literal obligation is

```lean
∀ n : ℕ, n ≤ 300 → ∃ x y z : ℕ,
  0 < y ∧ 0 < z ∧ x ^ 2 + y ^ 2 / 2 + z ^ 4 / 8 = n
```

The archived proof is byte-identical to the candidate independently reviewed in `REVIEW.md` and `REVIEW.json`. That earlier review checked all 301 witnesses, positivity of y and z, both endpoints, natural-number division, and a distinct enumeration. The checked reduction's Git blob remains `9563861c5338558bef8a9c225fdb885f276fcfc4`.

## Actual archive and kernel evidence

The archive's size and SHA256 match the authenticated artifact metadata. Its 23 files exactly match the extraction, without duplicate file names or paths escaping the evidence directory. All 22 entries in `SHA256SUMS` match their actual bytes and cover every other archived file.

Official lint identifies `OMA.solution`, target `OMA.R_oeis_a343387_R1.H1`, the exact reduction import, and no skipped axiom declaration. Lint, import build, proof invocation, and official checker all record exit code **0**. The official verdict and final adapter result both say **`accepted`**, and `guard_bytes_verified` is true.

The archived guard is exactly:

```lean
example : _root_.OMA.R_oeis_a343387_R1.H1 := _root_.OMA.solution
```

Independent byte reconstruction confirms that the file actually passed to `lake env lean` consists of the reviewed source followed only by a newline, that guard, and `#print axioms OMA.solution`. Its SHA256 matches the logger's recorded compiled hash. The entire proof log is one complete report:

```text
'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The independent parse agrees with `axioms.json`, the official verdict and the final result. There is no `sorryAx` or compiler error in the proof log.

The import build does contain the expected warning that the unfinished **parent statement** uses `sorry`. This was inspected explicitly. The actual transitive axiom report for the proved H1 theorem excludes `sorryAx`; H1 does not inherit that parent placeholder.

## Checker and environment binding

The official checker is pinned at `e191f84ed55c2358d609a1160837cbc1397e06bd`. Independently retrieved immutable Git blobs match the local references, whose hashes match the actual provenance:

| Official file | SHA256 |
|---|---|
| `tools/check.sh` | `566f63c7c34f4541181ffa8a3a7bd2705dd59641b08555f93875abc3300124a6` |
| `tools/lint.py` | `6dcf3edf50353063d982d6f9b54bdfa86bb8ef4772e8df2d0a86ec09302348ee` |
| `tools/oma_audit.lean` | `a02f308e18dd140361e4a3f32d2f115dea2b9bcc8d699811cf9dcb8da32b506c` |

The frozen verifier commit is `e7ef1b98250fda5d75b8dfbcb111e063e2d31bf8`; verifier SHA256 is `dc5fc0993d8c14ca58102f4202ea66a728d58436cc58730fa5a1b44be3d5772c`. The actual forwarding logger matches the frozen reference exactly, SHA256 `5f57b54f98fddf9fa4134c471725fe25e171b8826d1c49c30646940f96d0b8ac`. A redundant live logger retrieval encountered HTTP 429; it was not retried or routed around. Its established immutable reference and archived bytes still agree by full bytes, SHA256 and Git blob.

The actual environment reports Lean **4.33.1**, full compiler commit **`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`**. Formal-conjectures is pinned at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`; actual Mathlib is `0df444a360eaa60ab8c11dca51a86af692955474`. All nine recorded package revisions and tool versions match the independently audited pinned environment. The archived bootstrap script matches its pin, and build/proof/provenance all record `LEAN_NUM_THREADS=1`.

## Decision and limits

No material issue remains in this exact proof's source or hosted verification evidence. The structured companion `HOSTED_INDEPENDENT_REVIEW.json` records the complete artifact hashes and 152 passing local assertions; `ACTUAL_RETRIEVAL_BINDINGS.json` records the independently retrieved live metadata and immutable file identities.

This establishes actual official-checker acceptance of **the finite H1 obligation for every natural n from 0 through 300**. It does not prove H2 or the unbounded parent conjecture. Catalog publication, coordinator reconciliation and any proof-PR acceptance are separate owner actions; this review does not claim they have occurred.
