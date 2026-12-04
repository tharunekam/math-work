# Official upstream H1 checker for worker w35

This read-only Actions job runs on GitHub's Ubuntu 24.04 image. Its four detached checkouts preserve the immutable proof commit, workflow commit, upstream main snapshot and Formal Conjectures commit separately. The proof remains tracked at worker commit `9c2742ec6d8fc1607fb8e6fc896b6086d9a3047c`. Its 175,013 bytes have SHA-256 `552563c2a5f9d3b62f95531c38c10bb7cb08e8f88d8d56d24052f52dc6bbf8e0` and Git blob `8051d57f78017acee440ffdb93f5b04b6ac73cf2`. The upstream main snapshot is `28137309a673f0c99b37932e5d846b5be4ae59dc`.

The packet preloads nine exact Git objects from a reproducible archive. Its prewarmer verifies each object against the pinned upstream tree before adding it to the local Git object database. The unchanged upstream `tools/proof_checkout.py` restores the full prerequisite chain from that same tree. The submitted checkout then differs from upstream at precisely one new proof path. The runner verifies the upstream checker tools, catalog runtime pin, dependency revisions, Lean release, compiler commit and proof bytes.

From the upstream checkout the runner executes this command. The verdict argument expands to an absolute path outside that checkout.

```bash
bash tools/check.sh proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R3.H1.R1.H2.R1.H1.lean "$GITHUB_WORKSPACE/results/verdict.json"
```

The stock script controls its compilation options, import staging, timeouts, statement guard and axiom audit. The receipt preserves the complete standard output and standard error emitted by that script, its raw JSON verdict and its exit code. The script itself retains the final 6,000 characters of its internal compiler log in its verdict. The outer workflow has no access to the omitted internal diagnostics. Normal step failures still upload artifacts and stage outcomes. A hard runner shutdown can prevent an upload, so the preflight evidence is uploaded separately before installing Lean.

`result.json` records acceptance only when the actual checker exits successfully, its official verdict accepts the exact expected statement and proof, its standard-axiom report is present and the pinned source identities still agree. The workflow has read-only repository permissions. A check result here does not create an upstream PR or establish a merge.

The author-specific license statement in Mason Hargrave's Zenodo v6 archive (DOI 10.5281/zenodo.24734755, STATEMENT.md line 383) assigns Apache-2.0 to Lean and Python sources and CC BY 4.0 to prose. The assembly corrected the adapted Lean headers and includes the Apache license. The precise source hashes and original wording are in primary-source-license.json.
