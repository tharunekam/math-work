# Erdős 1052 H2 in tharunekam/open-math-agents

The exact goal is H2 on the reduction branch 17 → 31 → 43, beginning at `W 46 43 0 8388608 {5,13,17,31,43}`. The 128-row kernel calibration and the complete native replay are recorded. The complete root still needs a kernel verdict and the unchanged official checker. The final proof would establish this one intermediate catalog step.

All GitHub project reads, writes, workflow reviews, branches, and PRs for this handoff use **tharunekam/open-math-agents**. The controller owns publication mutations. The current project scope is recorded on its control branch. [Current user scope](https://github.com/tharunekam/open-math-agents/blob/c904d6d76bec62dd5df5778bb03fd39028646576/research/math-fleet/docs/CURRENT_USER_SCOPE.md)

```sh
REPO=tharunekam/open-math-agents
TARGET='Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H1.R1.H2'
PROOF_PATH="proofs/$TARGET.lean"
BRANCH='math-fleet/proof/1fb21ab7ee73eb44c5af1b5936a1da7c44e5ee4b6d578aa224fcfff43acf7384'
HANDOFF='progress/resume-20261130T0402/new-targets-20261130T0529-w05/review/publication-handoff'
```

## Verify the mathematics locally

1. Freeze the final proof bytes and their SHA-256. The file has one actual parent-module import and exposes `OMA.solution` at the exact H2 in `PINS.json`. The source limit is 524,288 bytes. The checker appends its own statement guard and axiom audit. [Project linter](https://github.com/tharunekam/open-math-agents/blob/da3218741bea753c4f0299dbcda039d780d23a24/tools/lint.py)
2. The proof, local checker and dependency closure can be tested before a publication base is prepared. The checker scripts and four catalog data blobs match current project main at `da3218741bea753c4f0299dbcda039d780d23a24`. The complete dependency tree at `7063d4ba1a1921940fc6edf4ea5ff3d2503629d2` is accessible through the authorized repository. The retained source for the immediate parent is byte-identical to the 68,791-byte blob `10ddafaf0e5e54fba768abc5f9d6787fda938f4c` at that reference. Full branch membership and commit comparison are in `FORK-PREFLIGHT.json`. [Exact project reference](https://github.com/tharunekam/open-math-agents/commit/7063d4ba1a1921940fc6edf4ea5ff3d2503629d2)
3. Run the pinned checker in a new evidence directory. The command copies the candidate into an isolated stage and uses the exclusive runtime lock. It verifies the staged policy, data, import blobs and toolchain pins. If an immutable candidate head has already been prepared in the authorized repository and the file bytes read back, additionally pass `--head "$CANDIDATE_HEAD" --head-blob "$CANDIDATE_BLOB"`. With those arguments absent, the report records a local result with a null candidate head. Use `--lint-only` for source preflight without starting Lean.

```sh
python3 "$HANDOFF/run_official.py" \
  --proof "$FINAL_PROOF" --sha256 "$FINAL_SHA256" \
  --pins "$HANDOFF/PINS.json" --out "$NEW_EVIDENCE_DIR"
```

A successful local outcome requires exit zero and an actual `accepted` verdict identifying the exact H2, `OMA.solution`, and `type=step`. Preserve the verdict, source digest, statement guard and actual axiom audit. The checker provides up to 1,200 seconds for the imports and 1,800 seconds for the proof. [Project checker](https://github.com/tharunekam/open-math-agents/blob/da3218741bea753c4f0299dbcda039d780d23a24/tools/check.sh)

## Establish a clean fork-main base

At the inspected main, nine import ancestors were present at their exact known blobs. The single immediate parent path and exact proof path both returned 404. The exact-title open-PR search was complete with zero matches. The canonical same-repository head had zero PRs across all states and the branch was absent. These observations are time-specific.

The reference commit and project main have diverged. The reference is 8,228 commits ahead and 31 behind at common ancestor `528f38f78a24a16b211dc1bb4b27fe3e1b376221`. A main-based proof PR needs that missing reduction first. The original source commit `de2120259e03560d3b25d35d4671f7e463040d5b`, accessible through this project, added exactly the single required reduction blob. If the controller elects to prepare this prerequisite after the proof is reviewable, preserve that commit's authorship, parent input and exact bytes in a separately reviewed, single-reduction change based on the project's current main. Confirm its own check, recorded provenance and merge. A subsequent proof PR can have the freshly updated main as its sole parent and an allowlist consisting only of `$PROOF_PATH`. [Original one-file change](https://github.com/tharunekam/open-math-agents/commit/de2120259e03560d3b25d35d4671f7e463040d5b)

Immediately before preparing the proof commit, query this repository's current main, exact proof path, prerequisite and import chain. Search all open `base:main` PRs by the full ID and verify the changed files of all matches. Query the canonical branch and all-state PRs for `tharunekam:$BRANCH`. Recheck every direct and alternative ancestor against the actual publication base. The saved 430-node witness describes the named reference object. This project’s main requires its own fresh eligibility verdict.

Create the proof candidate on the selected same-repository base. Read back its SHA and Git blob, verify the byte digest, and compare it to its sole parent. Require exactly one ordinary added file at `$PROOF_PATH`. Preserve the original attribution for any independently authored input. An independent reviewer should examine these final bytes and the actual accepted verdict.

## Apply the fleet fence

At controller revision 397, the publication repository field still selected a historical destination outside the active scope. The pinned validator requires both the PR URL and the CI run URL to match that field. The currently supported action list has no repository-retarget action. As a result the controller cannot record a real in-scope submission or acceptance under this configuration. The finite mathematics and local checker remain available. Before issuing any publish intent, the controller needs a reviewed, scope-consistent correction on this project's control branch and a fresh readback that the original full controller accepts `https://github.com/tharunekam/open-math-agents/` PR and workflow URLs. [Pinned controller](https://github.com/tharunekam/open-math-agents/blob/c904d6d76bec62dd5df5778bb03fd39028646576/research/math-fleet/tools/coordination.py)

Once the mathematical, base and controller conditions all hold, use live worker and target generation fences. Supply the exact candidate-head artifact, kernel evidence, accepted official verdict and independent review for the same file hash as `record_official_checked`. Use `CONTROL-ACTIONS.template.json` with authentic values. Read the latest `research/math-fleet-control` ref and the exact `research/math-fleet/CONTROL.json` blob. Plan each action against these values, verify the proposal locally, commit only its returned CONTROL content on its captured parent, update the ref by CAS with `force=false`, and verify the new head and record. A CAS conflict requires a fresh snapshot.

```sh
python3 parallel-system/tools/coordination.py plan \
  --state "$SNAPSHOT" --action "$ACTION" --blob-sha "$CONTROL_BLOB" \
  --head-sha "$CONTROL_HEAD" --output "$PROPOSAL"
python3 parallel-system/tools/coordination.py verify-proposal \
  --state "$SNAPSHOT" --proposal "$PROPOSAL" --blob-sha "$CONTROL_BLOB" \
  --head-sha "$CONTROL_HEAD"
```

Use `authorize_publish` with a fresh nonce, commit the action and read back its path, hash, exact candidate head, worker and target generations and expiry. After this readback recheck same-repository availability and create the canonical ref at the verified head. An existing matching branch or PR should be reconciled under the current intent. Store the nonce and live leases only where the protocol requires them.

## Create and observe the same-repository PR

The publication command below is for the controller after the gates above. Fill `PR_BODY.template.md` with the authentic accepted file, candidate head and evidence reference. For this same-repository operation the unqualified head branch is sufficient.

```sh
gh pr create --repo "$REPO" --base main \
  --head "$BRANCH" --title "$TARGET" --body-file "$FILLED_BODY"
```

Read back the base and head repository names, head SHA, PR URL and single added file. Both repository names must equal `tharunekam/open-math-agents`. Record the actual PR with the verified intent and exact artifact. Monitor this project's `check-proof` or configured batch checker for the exact candidate, the trusted verdict and the actual merge. The project's `verdict` workflow also reports hand merges. A successful workflow's presence does not establish reception by a leaderboard service. Enter `observe_acceptance` only with this project’s confirmed exact-head CI run and merged PR. Record credited score separately only if independently established within scope. Any further publication destination would require a new user authorization after the reviewable result exists. [Project check workflow](https://github.com/tharunekam/open-math-agents/blob/da3218741bea753c4f0299dbcda039d780d23a24/.github/workflows/check-proof.yml) · [Project verdict workflow](https://github.com/tharunekam/open-math-agents/blob/da3218741bea753c4f0299dbcda039d780d23a24/.github/workflows/verdict.yml)
