# Erdős 1052 verification checkpoint

Session: `sess-20261209-2323-e6b4`. Observations: 2026-12-09 23:26–23:33 UTC.

## Completed hosted alignment replay

[Run 48239222430](https://github.com/tharunekam/math-work/actions/runs/48239222430) completed successfully at research head `6c85224d403b3c85a68abc567bec925d74055c91`. Its final `registered-table-assembly` artifact is ID `16333059411`, 930345 bytes, ZIP SHA-256 `147e3053fca7cf2c30a3a85b5707fca4d1788541f535c3d2f9d84a51e375b5b3`.

The downloaded assembly contains 994 module receipts, including all 922 row alignments and 1988 successful strict compiler / independent kernel commands. All dependency receipt references and recorded object hashes agree; all printed axiom reports use the standard allowed axioms. The final source, object, receipt, and assembly hashes were independently recomputed and match. Non-root source/object bytes are supplied by the separate lane artifacts; this final-archive audit does not assert a fresh byte rehash of every dependency object. The archived JSON records that distinction.

This closes the hosted replay of the registered-table alignment and its conditional transfer. It does not close the numerical `RowsClosed` premise or Erdős 1052.

## Existing numerical verifier

[Run 48225247907](https://github.com/tharunekam/math-work/actions/runs/48225247907) compiled, independently kernel-checked, and audited the seven-prime preflight. Its runner shut down at 17:12:55 UTC with exit 143 while the full stock checker was active. There was no full accepted verdict and no Lean rejection of the candidate in that run.

The registered numerical H3 candidate remains the original 497371-byte file, Git blob `9e292f19a977978d8dc4a9fc75222d7b44f4ad1a`, SHA-256 `8e984a2af4d0084d948e0f84116ab1bfb4a1c58355e25a8b3e4fd8b9fa8b3399`. All nine imported reduction files match current canonical commit `679604ac18d66967a381c1e89c5b0d2c67712bf9`. The current stock checker is used in full, including its current trusted statement guard. The local preflight compiled with strict flags, passed independent kernel replay, and printed only the standard three axioms. The clean one-file candidate passes stock lint. Full verification remains running; no accepted receipt or publication is claimed here.

## Repair scopes

The compact harness failure in run 48374278048 occurred before compilation. The exception text said "not unique," but examination of the frozen source establishes **zero matches**: the old patch expected adjacent q=2 and q=53 fragments, whereas `BinaryCanonicalEndpoints` puts them in different theorems. The derived patch now uses two independently unique theorem-local anchors, keeps the original tarball and manifest immutable, and retains the intended q=2 equality transport and q=53 modulo contradiction. The full strict replay is running.

The original cofactor replay from run 48266073497 stopped at a second module documentation block. Its derived repair deletes only the `!` in the second `/-!`, preserving all declarations and the immutable original source. Integrated strict replay is running with the original pinned dependencies.

## Fleet and submission audit

The audit covered 34 upstream open PRs and three fork review PRs. Review threads and review submissions were empty at the recorded snapshot. Real Git merge commits were present for all 34 upstream PRs. The connector's normalized `mergeable=false` field is not treated as proof of a conflict. The newer PRs #234295, #234667, and #234766 have real merge commits, unchanged proposed files, and no executed Lean failure; their proof jobs were skipped. Three older workflow startup failures had no jobs and are recorded as infrastructure observations.

Another active owner continues direct semantic verification in run 48180152540. Ownership and author credit remain with that work. This checkpoint does not start a duplicate numerical-row verification or claim publishing rights. The three scoped repairs/replays remain owned by this session until a later completion or release entry.
