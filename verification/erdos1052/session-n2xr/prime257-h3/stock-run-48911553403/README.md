# Accepted actual-fork replay: E1052 prime-257 H3

Session: `sess-20261211-2304-n2xr`.

The unchanged stock checker accepted this exact actual submission commit with exit code 0. This packet records verification; it does not claim an upstream PR or merge.

- Run: https://github.com/tharunekam/math-work/actions/runs/48911553403
- Job: `150427938749`; worker: `a90eaf9eb355db41393119c7538172b518f79de0`.
- Actual tested fork commit: `6a6d3d1d93fc7a393fe97909566cda9f65c7c318`.
- Actual tested tree: `a798fd94cea1e297b361482539845abccbb7979d`.
- Sole canonical parent: `aed6d05bc9a371117f7e354194ef9cb0a144dc64`.
- Exact target: `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3`.
- Source: 513219 bytes; SHA-256 `e71cfa755d362e278209908737b4e7b0f898c4578082cd1e188545a8e541ce66`; Git blob `eec33e8d4a11b916da9e65d0aeae141d4a0f6e8f`.
- Official verdict: `accepted`; stock duration: 1471.335984196 seconds; no prebuild retry.
- Diagnostics: zero errors, one nonfatal module-docstring warning at submitted line 4, three informational messages. The warning is preserved in the official accepted verdict.
- Exact signature guard passed. The nonce-bound axiom report lists exactly `Classical.choice`, `Quot.sound`, and `propext`.
- Lean 4.33.1 commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`; Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`; Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

## Complete raw artifact and readable copies

`artifact.zip` is the original, unmodified GitHub artifact `16590048123`: 186307 bytes, SHA-256 `766b78beca022052984aea0c6404118515e61a2cd519eac464ea84c9873ffaf6`, Git blob `1b3e39ad7c546f960a5a29e070ccf1d96237642e`. It contains 25 regular members. Its `SHA256SUMS.json` binds all 24 other members, including the complete submitted source and every raw checker stdout/stderr stream.

Selected small files are also tracked under `archive/` for immediate review. The ZIP retains all omitted expanded files without loss. Run the following from this packet directory to authenticate the GitHub digest, check every member and safely reconstruct the entire `archive/` directory. Existing readable copies must match exactly; the authenticator refuses conflicting files.

```sh
python3 audit/authenticate_h3_replay_artifact.py artifact.zip artifact-metadata.json archive > archive-authentication.reproduced.json
python3 audit/parse_stock_diagnostics.py archive --expected-source-sha256 e71cfa755d362e278209908737b4e7b0f898c4578082cd1e188545a8e541ce66 > stock-parsed.reproduced.json
```

The original `archive-authentication.json` and `stock-parsed.json` are retained. The diagnostic parser reads one Bash `MSGS` capture as data and does not execute the trace. The stock verdict remains authoritative.

## Independent provenance review

`independent-review.json` records successful execution of the unchanged `audit/review_h3_replay.py`. It binds the archived manifest to the immutable worker, before/after submission identities to the actual fork commit and canonical parent, canonical checker/catalog Git objects to direct API readbacks, source bytes to the initial accepted run, command streams to their recorded digests, and the raw job-log receipt to the archived receipt. It also checks exact source positions for the guard, nonce and axiom report.

`REVIEW_SHA256SUMS.json` is the frozen index produced at that review. It includes every expanded artifact and review input present at the time; extract the ZIP before checking those expanded entries. This README, the later copy of the parser, later root review, and the archive publication inventory are subsequent additions and are bound by their Git commit. The original review index is preserved unchanged.

`audit/` also contains immutable workflow/driver/manifest readbacks, the exact canonical import readback, canonical Git tree evidence, and fork commit/tree evidence. `isolated-audit-checkpoint.json` records the earlier eight-file support checkpoint. `job.log` preserves the full decoded job log; completed run/job/artifact metadata and the coarse observation history are also retained.
