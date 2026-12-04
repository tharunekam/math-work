# Independent review of the scoped hosted canonical-helper replay

Reviewed driver SHA-256: `a28da454d2798635827f28375915635186d3572cee28a8e8eede6f53f6e5426d`.

Reviewed workflow SHA-256: `4598cb51b37777a5cd309381b43b2f87f691af9c21b4964b115542f077df3513`.


Reviewed request SHA-256: `7b06523cc4234a1e7c5d2722a2dd31c4bb39926124da09492d75eceba802a064`.

Reviewed helper source SHA-256: `f65bce8dd8903de79928156f3a19e4848eb235f624ffd096445f08f880e4100c`.

Reviewed canonical source SHA-256: `d39e7cc3d295dffd4eac95ce8c230ee0e7a6c22e0d6348343ee4233505752723`.

Reviewer: w13 local toolchain / shift-certificate subagent.

No blocking correctness defect was found in the reviewed bytes.

- The helper source digest, canonical source digest, Formal Conjectures commit, Mathlib commit, Lean version, and Lean compiler commit match the independently examined local pinned inputs.
- The helper source prints exactly the nine named declarations required by the request. The driver requires exactly that set, rejects duplicate reports, rejects `sorryAx`, and permits only `propext`, `Classical.choice`, and `Quot.sound`. Empty axiom sets are handled correctly.
- The source and canonical question bytes are checked both before and after compilation. The helper source path is constrained to the evidence checkout.
- Every invoked command records its exact arguments, directory, exit status, elapsed time, stdout, and stderr. Failures stop verification and produce a failure/incomplete summary when the driver has started.
- Successful replay records only internal helpers and the exact type bridge. `full_root_proved` and `official_checked` remain false. This driver neither replaces nor impersonates the official upstream checker.
- The workflow runs only in the intended repository, worker branch, and relevant paths. It uses read-only repository permissions and pinned checkout/upload actions. Bootstrap and compiler logs are uploaded on success or failure.

One optional future provenance strengthening is to compare `lake-manifest.json` and `lakefile.toml` to their pinned Git blobs after dependency setup. The current driver validates every checked-out package against the post-setup manifest and additionally pins Mathlib explicitly. A fresh checkout and the current cache/build commands are expected to leave the manifest unchanged; this observation does not justify restarting the present replay by itself.

This is a source/verification-procedure review. It does not assert that the hosted run has completed or that the full Erdős 647 target has been solved.
