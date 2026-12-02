# Reproduce the A070251 standalone checks

This handoff has exact copies of the combined certificate, guards, independent audit and original canonical statement. The original packet contains component modules, assembler, original license, full receipts and all other historical logs. See ../ARTIFACTS.md. Run the restore script before redistribution to preserve the full original license and notices. The project upstream statement contains a sorry placeholder; it is not a premise of any positive certificate theorem.

From this directory on an isolated machine with elan and Git:
```sh
sha256sum -c SHA256SUMS
elan toolchain install leanprover/lean4:v4.33.1
lake update
lake env lean --version
git -C .lake/packages/mathlib rev-parse HEAD
lake exe cache get
lake build A070251 OMAStatements.S_oeis_a070251
lake env lean PositiveGuards.lean
lake env lean verification/independent/Audit.lean
```
Verify compiler and Mathlib pins against the handoff. Run under the real runtime lock if using the shared runtime, not an unrelated installation. Require all audited theorem types, exact unchanged definition, and only propext, Classical.choice, Quot.sound, no sorryAx. Historical outputs are in verification/; do not overwrite them or call a new replay successful without new exit-0 records. Current canonical checker must be run anew for actual registered positive statement/proof submission. The archived compatibility wrapper only refutes the already refuted old conjunction; do not submit as a new result.
