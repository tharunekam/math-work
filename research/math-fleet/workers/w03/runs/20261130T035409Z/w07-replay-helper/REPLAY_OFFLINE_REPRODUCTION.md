# Reproducing the frozen replay adapter tests

The archived `native-replay-candidate/test_replay_adapter.py` is unchanged, SHA-256 `ffc7f3301514887ae58d097c43905b5810f82448caa4d8d1dcace78fa81e041b`. It contains 13 synthetic adapter test methods. It does not launch Lean, Git, network operations, or CI, and its fixture verdicts do not establish a native proof result.

## Restore the original relative layout in a separate working directory

The harness sets its workspace root from its own location. A checkout of this archive's published run path alone does not have the original layout. Choose an empty reproduction directory R and materialize the following exact paths within it; do not edit the frozen harness to redirect its inputs.

| Path relative to R | Exact input source |
| --- | --- |
| `w03-helper-review/w07-replay-failure-46382073872/native-replay-candidate/` | Copy the complete archived directory from this run's `w07-replay-helper/native-replay-candidate/`, including `.github/workflows/` and the nested driver path. Verify its frozen `MANIFEST.json`, SHA-256 `ddb5b75e2ffff392652889a763fd2c0154837b793e78e5ee9c139ac711d86a26`. |
| `w03-helper-review/w07-replay-failure-46382073872/candidate/Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H2.R47.H1.lean` | Repository `tharunekam/open-math-agents`, commit `449ed3ebf58eaf5707718023031939a2887cfb79`, canonical path `proofs/Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H2.R47.H1.lean`. |
| `w03-helper-review/w07-replay-failure-46382073872/original/verdict.json` | The byte-identical small fixture archived at this run's `w07-replay-helper/original/verdict.json`. It is the rejected verdict from original run `46382073872`, not an accepted native receipt. |
| `lean-execution-plan/evidence/verify.py` | Repository `tharunekam/open-math-agents`, commit `e7ef1b98250fda5d75b8dfbcb111e063e2d31bf8`, path `research/math-fleet/verifier/verify.py`. |

Required input hashes and sizes:

| Input | Bytes | SHA-256 |
| --- | ---: | --- |
| Repaired candidate | 8,176 | `ab2bb4cb98b9e7388f2230ef9fdb80aa74775e20b1e0a88ad71319b89908991a` |
| Original rejected verdict fixture | 2,691 | `3b27155aeef3449c8c92ef071d9eb2e96f5f68ce082cef71885bf5bf59514aa0` |
| Unchanged common verifier | 17,059 | `dc5fc0993d8c14ca58102f4202ea66a728d58436cc58730fa5a1b44be3d5772c` |

The original verdict's SHA is also present in the failed artifact's `SHA256SUMS`; its registered lint fields are the fixture input. The test replaces the rejected verdict with a clearly synthetic acceptance record in a temporary fixture directory to exercise success and failure gates. It does not reuse the old failed compilation as evidence for the repair.

After retrieving the exact same-repository files and verifying their hashes, run from R with a standard Python 3 interpreter:

```sh
python3 -B w03-helper-review/w07-replay-failure-46382073872/native-replay-candidate/test_replay_adapter.py
```

No third-party Python packages are required by this harness. It creates and removes small temporary directories under the copied packet, and rewrites `OFFLINE_TEST_RESULT.json` in that working copy. The recorded successful result has SHA-256 `70b05d6e86bf30a4a5c12762664471eecde8751fc4a4838e72040e2382e8ad88`. Keep the repository archive immutable; run on the separate reproduction copy.

The separate `STRUCTURE_CHECK_RESULT.json` records the author's Python AST, YAML structure, and shell syntax checks. Those are distinct from the 13-method standard-library harness. Neither receipt substitutes for the actual hosted Lean artifact.

## Exact hosted runtime and ownership boundary

The live workflow and driver are the exact root-level repository paths at request commit `2700c76c5ded8e66c39e099b84f487c02fd0311a`, as recorded in the frozen source binding and checkpoint summary. The archived copies preserve those bytes and are inert under the run directory. No re-dispatch or rerun is needed to reproduce these offline adapter checks.

The registered parent reduction comes from the immutable official-checker checkout, not the candidate's source tree. Its commit/path/blob gate and all toolchain/guard constraints remain in the frozen execution plan. The public compilation dependencies are needed only for the separately authorized native workflow; they are not fetched by this reproduction procedure.
