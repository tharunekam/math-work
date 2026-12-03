# Erdős 1052 H3 publication handoff

The stock checker accepted parker-spec’s original proof at `c70e934a2b4605746b8c467079ff16b3a13d48e2` in 8.44 seconds. The exact target is `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H3.R1.H2.R1.H3`. The accepted proof is an intermediate H3 obligation. Its SHA-256 is `c1b93e13b996fa2ab6e5442e7478d5fcfad9d9d500759775fd67fa9137f20360`. The original proof appeared in [PR #108944](https://github.com/lefttosolve2/open-math-agents/pull/108944). [Manual publication handoff](https://github.com/tharunekam/math-work/issues/43)

## Restore the checked commit offline

The bundle requires parent `fc3b32490b13830828225e2c908b8b77b3d5c074` and the corresponding base tree objects. From a Git checkout containing that parent, run `bash /path/to/codespace-import.sh`. The script decodes its embedded bundle, verifies the bytes and the one-file delta, and imports the objects locally. Ref names and remote state are preserved. The independent replay is in `bundle-verification.json`. A separate ASCII copy of the same bundle is in `C2.bundle.b64`.

## Inspect the fenced CLI

The original CLI files are in `research/math-fleet/workers/w04/runs/20261203T145744Z-erdos1052-h3-recovery/local-candidate-v2/cli-handoff` at math-work commit `6314a207c541cbcfdac77a4fcccdab95fac321ca`. Copy that directory to a scratch directory. Place `publish-rebound-11-2.py` next to its original `publish.py`, and run `python3 publish-rebound-11-2.py inspect` there. This default action verifies the pinned proof, original author, and terminal verdict locally. The new file binds W04 worker generation 11 and target generation 2. The activation template remains disabled. A successor with different fences needs a freshly bound and reviewed publisher.

## Status at the checkpoint

The exact target remained at `official_checked`. No publication intent, confirmed fork proof ref, upstream PR, or merge was recorded. The signed-in browser reached the small math-work handoff issue. The submission fork returned a timeout page and the Codespaces create form failed. The current PR filing delta and broader-ancestor source closure remained incomplete. Both foreign OEIS exact-file holds remained in effect. See `gate-observation.json`, `transport-blocker.json`, and `checkpoint-note.json` for the observations and boundaries. The bundle and publisher reviews establish local restoration and guarded transport only.

Check live CONTROL first. When a supported authenticated native Git transport or the recovered signed-in fork interface can preserve the exact C2, reconcile the deterministic fork branch and existing PRs. Complete the current all-author filing delta, broader-ancestor source closure and site priority checks. Under live worker/target fences, use a distinct durable publication intent before create-only staging and a credited upstream [batch] PR. Rebind the publisher if ownership changes. Confirm fork tip, actual PR head, exact-file result and upstream merge separately.
