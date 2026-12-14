# Clean-fork conditional Root R2 stock-artifact reader

This is a local, read-only adaptation of the executed and independently reviewed original stock reader (`01d77d7ee89d7a17cf6d6088d5f2b5fb55ddcab3462966ea4329c0d9fac5d491`). It runs no Lean, checker, archived script, workflow, or Git write.

## Fixed actual execution

- Source freeze: `69758f65827b3de66a1ff645d89bbf7db4d6d4c1`; request was disabled.
- Activation: `a5048e09cfbc04271d7d4f4b91392da7940edabd`.
- Actual native run: `49263667370`, job `151563773253`, workflow `453366313`, attempt `1`.
- Candidate fork: `tharunekam/open-math-agents@aa3bd4f4085cc9a9f50e91672a4357655a1dd5d2`.
- Checked canonical snapshot: `lefttosolve2/open-math-agents@f5696590b986f2ff6dedc72c8b3c08a62df20462`.
- Workflow SHA-256: `0fb1e363f1203971b8b113d99026003d387b483e8eca71e8050200212175b027`.
- Active request SHA-256: `c07f918e5605179b1403004798b85663a92aeaed35c96b00f4959e1e7f59c368`.

The observed run is real; a successful terminal verdict and its artifact have not been inferred. `expected-metadata.run-observed.json` therefore retains `observed_complete_success_metadata: false` and null terminal artifact fields. It cannot authorize successful authentication. Preserve it and write a separate actual metadata document after genuine terminal API observations. Fill only the actual artifact ID, complete archive size/SHA-256, observed UTC timestamp, and success-observed flag; all other fields must match the fixed identities above. A retry at a different head or run requires a separately reviewed reader binding.

## Inputs and command

Use actual raw REST `run.json`, `jobs.json`, and `artifacts.json` in the run directory; normalized arrays that omit `total_count` are insufficient. Both artifact entries must be present. The reader binds the full artifact to its actual GitHub digest and verifies every byte/member/CRC, index entry, committed control, copied input, and original command stream.

```sh
python -I /workspace/scratch/448e01ac7b0a/e107-026b/contract-review/fork-stock-auth-v2/authenticate_fork_stock.py \
  --run-directory /ABSOLUTE/ACTUAL/RUN/DIRECTORY \
  --repository /workspace/scratch/448e01ac7b0a/math-work \
  --source-repository /workspace/scratch/448e01ac7b0a/e107-026b/clean-fork-native \
  --expected-metadata /ABSOLUTE/OBSERVED/expected-metadata.actual.json \
  --output /ABSOLUTE/NEW/authentication-attempt1.json
```

The default archive is `full.zip` inside the run directory. `--archive /absolute/path/to/archive.zip` selects another local path. The separate source repository is necessary: the fork source commit is not assumed to exist in the math-work object store. All Git source reads disable lazy network fetching and replacement objects. Required immutable objects must already be available; missing inputs cause rejection, never a fabricated acceptance.

Do not point the reader at mutable local preparation files in place of committed controls. Its baseline inputs have hard SHA-256 pins; every `reviewed-controls/` payload must equal the actual activation commit's Git bytes. The exact ZIP member set is the original 279 non-control members plus all paths under the actual committed control prefix. Thus the later local PR-footer edit is irrelevant to the archived source cohort.

## Optional memory-backed path adapter

If disk space is insufficient, an already downloaded full archive can be held in a Linux `memfd`. Create it with `os.MFD_ALLOW_SEALING`, write the complete original ZIP, then apply `F_SEAL_WRITE | F_SEAL_GROW | F_SEAL_SHRINK | F_SEAL_SEAL`. Invoke the same reader with `--archive-fd FD`, passing the descriptor through `subprocess.run(..., pass_fds=(FD,))`. Do not also pass `--archive`.

This option only resolves `/proc/self/fd/FD` as the input path. It requires the actual complete size and all four seals; every existing outer-digest, ZIP/CRC, member, and proof-receipt check then runs unchanged. It does not download, reconstruct, alter, or execute the artifact. Prefer the ordinary path when space permits. Record the actual invocation, stdout/stderr and exit status. This optional IO adapter has been source-reviewed here but has not been executed against an artifact.

## Preserved acceptance boundary

All 65 original `authenticate()` guard sites are retained. After identity normalization, 63 predicates are AST-identical. The member-count predicate is strengthened to exact current-source-derived set equality; the warning predicate preserves the entire unchanged text with the actual numeric `OMASubmission_<pid>.lean` filename. The unique genuine guard/audit nonce and final named standard-axiom report remain unchanged. The reader preserves all 25 bootstrap commands, 22 stock commands, their exact argv/cwd/timeouts/raw streams/resources, all 109 before/after input byte pins, the source cap, literal four hypotheses and canonical target.

Success authenticates only this unchanged conditional Root R2 reduction. The standard runtime and its pinned import/cache archive remain a trusted-runtime boundary: the stock artifact contains no native `.olean` payloads and does not constitute fresh replay of the full standard object forest. No child-quadrant stock acceptance, original Erdős107 solution, upstream PR or merge is inferred. The nonfatal module-docstring warning and nonempty timing stderr must remain present.

No artifact authentication has been executed during preparation. Peer review and genuine terminal metadata are still required before using a success report.

## V2 portability correction

The v1 packet remains intact in `fork-stock-auth/` (reader SHA-256 `583584ce712da34f283568ffe81d122fd50dac7cf77a58725d7c85e8624f86d8`). This Python build omits the named seal constants. V2 adds only the reviewed Linux fallback values (GET_SEALS1034 and seal bits1/2/4/8), an explicit Linux check and a regular-file check in the optional descriptor adapter. Ordinary-path handling and every original verification predicate remain unchanged. `v1-to-v2-io-only.patch` preserves the exact delta.
