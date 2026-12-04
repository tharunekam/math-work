# C90 finite degree-cover checker

This is an inert checker package for a single research lemma in `tharunekam/math-work`. The intended declaration is `ExactTileC90.noDegreeCover`. Its type is `∀ chosen : ExactTileC90.Tile → Prop, ¬ ExactTileC90.DegreeCover chosen`. The author specified one `import Std`, kernel-reduced finite incidence checks, and no native evaluation. The frozen input is the original 5,993-byte file, SHA-256 `a3be2a2ca4826ce1624763b7047974e0dfdbb5d65316330555c9ea4e6b313f81`. No Lean invocation or hosted job was run while preparing this package.

## Exact inputs and provenance

| Item | Identity |
|---|---|
| Isolated branch | `verification/mo316208-c90-exact-tile-e88d2515-20261204` |
| Installed workflow path, if authorized | `.github/workflows/mo316208-c90-exact-tile.yml` |
| Sole watched path | `cleanup/mo316208-upper-cap-support-998114cb/verification-cap/request.json` |
| Fixed candidate path | `cleanup/mo316208-upper-cap-support-998114cb/cap-review/ExactTileC90.lean` |
| Fixed runner path | `cleanup/mo316208-upper-cap-support-998114cb/verification-cap/verify_c90.py` |
| Toolchain | Lean 4.33.1, revision `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` |
| Official Linux archive | GitHub release asset `523687465`, `lean-4.33.1-linux.tar.zst`, 570,405,234 bytes, SHA-256 `890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235` |
| Runner SHA-256 | `2586cbf95beb9f29c20adaeaa9bc83ed9910b5a4f28ab153db8d30c9156624fc` |

The template uses the exact checkout and artifact action revisions from W09’s successful public math-work workflow. The job has `contents: read`, no secret references, no publisher command, no fork trigger, and no persisted checkout credential. Its only compile inputs are the reviewed proof blob, fixed audit source, and SHA-256-verified official Lean distribution. Both compiler processes get a private working directory and a small environment containing the compiler path, private home, locale, and job-local `LEAN_PATH`. The official release metadata reports the same asset URL, length and SHA-256 as W09’s verified download. The new runner checks the actual downloaded file before extraction. Logs are available on failed checks. [W09 precedent](https://github.com/tharunekam/math-work/blob/d8f81c5124cccdac3a86e97250cb9a4eaec3e429/.github/workflows/mo503885-current-check.yml) · [Official release](https://github.com/leanprover/lean4/releases/tag/v4.33.1)

## Branch-only request

When authorized, the coordinator can install the reviewed YAML and runner on the isolated branch based on current math-work main, alongside the exact source at the fixed path. The frozen SHA-256 literals in the YAML bind both the reviewed proof and the driver. The input commit is bound directly to the push event, avoiding any self-reference in the request. Verify the branch head and actual workflow, runner and proof Git blobs before requesting a job. The template remains inert outside `.github/workflows/`. The root mathematical owner and publisher retain their existing assignments.

The coordinator requests the one proof check by adding or changing this exact three-field JSON on that branch. An unknown field, unexpected theorem or digest mismatch fails the check. The local `request.json` contains the frozen request bytes. No remote request has been made.

```json
{
  "schema": 1,
  "verify": "ExactTileC90.noDegreeCover",
  "proof_sha256": "a3be2a2ca4826ce1624763b7047974e0dfdbb5d65316330555c9ea4e6b313f81"
}
```

The workflow checks out the push SHA, verifies the runner digest before executing it, and the runner independently verifies the workflow, request, runner and proof against their Git blobs. The job has a 45-minute timeout. Toolchain download and extraction have separate finite limits. The original proof compile has a 20-minute limit and the type/axiom audit a 2-minute limit. A bootstrap error or absent verifier receipt produces a failure record when the artifact step can run. A cancelled job or unavailable artifact supplies no passing evidence.

## Receipt and review

The first compiler invocation is `lean --json -o ExactTileC90.olean ExactTileC90.lean`. The second compiles the runner's fixed `Audit.lean` against that newly generated object. It checks the exact type above and issues `#print axioms _root_.ExactTileC90.noDegreeCover`. The verifier identifies exactly one information message at that command's file, line, and column, and accepts only the actual listed subset of `propext`, `Classical.choice`, and `Quot.sound`. An empty dependency report is also accepted. It preserves the source and object hashes, raw stdout and stderr for both Lean processes, exact exits and wall times, the audited axiom set and the research verdict.

For a real run, compare GitHub's event SHA, attempt, job conclusion and ZIP SHA-256 to the archived evidence. Download the artifact `mo316208-c90-exact-tile-<event SHA>-<attempt>` from the run, verify the archive digest, then check each member against `SHA256SUMS`. The raw `research-verdict.json` can report success only after both compiler exits are zero and the independent audit succeeds. Its `canonical_mo316208_checked` and `publication_ready` fields stay false. The mathematics of the link between the finite degree-cover instance and the physical tile model still requires source review.

A source repair receives a new SHA-256, explicitly revised workflow pin and matching new request. Preserve the first run and its raw diagnostics under their original event and attempt.
