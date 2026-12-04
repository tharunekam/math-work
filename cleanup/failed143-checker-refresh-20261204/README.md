# Runner-shutdown PR checker refresh

Three exact existing submission proofs are archived here for fresh official verification at `lefttosolve2/open-math-agents@0e855529584aeb73a12d11028f40aefcec2613b0`. Formal Conjectures remains pinned to `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Lean 4.33.1, and the nine package revisions recorded in each request.

| Packet | Existing PR | Scope | Canonical prerequisites |
|---|---:|---|---:|
| `pr176278` | 176278 | Eight-runner prime-151 residue sieve, H4 range | 4 |
| `pr176270` | 176270 | Eight-runner prime-157 residue sieve, H4 range | 4 |
| `pr133246` | 133246 | Erdős1 least-N-9 reduction, exact maximum 153 | 3 |

All three source preflights passed. This means exact source identity, complete canonical import closure, full-tree normalized module uniqueness, canonical target absence, and unmodified official lint. **Official kernel compilation and final axiom acceptance remain pending.** These are leaf statements of existing reductions, not proofs of the full Lonely Runner or Erdős1 roots.

The parent resumed the existing `cleanup:w15-shutdown-pr-retries-20261204` operation at generation 2 with run ID `w13-cleanup-20261204t0712z`, preserving its blocked checkpoint and original source authorship. `OWNERSHIP_REVIEW.json` records bounded current family-ownership evidence; it must be refreshed before submission-head writes. The packet preparer made no source ref or PR changes.

The workflow `.github/workflows/failed143-checker-refresh.yml` should run the three `pr*` values as independent matrix jobs. Each job uses its own byte-identical verifier, isolated pinned checker/formal checkouts, and a fresh results directory. The verifier invokes the official checker with a 3,150-second subprocess timeout, so the job budget must also allow runtime installation and cache setup. Watch only requests, verifier code, and input files to avoid retriggering on archived results.

Machine-readable inputs and hashes are in `PACKET_INDEX.json`, each `request.json`, and `provenance/canonical-preflight.json`. Raw lint stdout/stderr are preserved. `FILE_MANIFEST.json` lists all packet bytes except itself, including the byte-identical verifier and archived installer.
