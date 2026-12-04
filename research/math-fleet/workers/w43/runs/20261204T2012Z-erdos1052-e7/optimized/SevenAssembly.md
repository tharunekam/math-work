# Verified conditional assembly of the exponent-seven residual theorem

`MathFleet.W43.checked_certificates_suffice` compiled under Lean 4.33.1, with exit zero in 304.507 seconds and peak RSS 4,855,624 KiB. Its recursive axiom audit reports `propext`, `Classical.choice`, and `Quot.sound`. Source SHA256 `2eae5e8f2ebe03316f7f39f96377bd365c6f1907d6ec546f83785afbee2dd629` and receipt SHA256 `bfac6a07a2cc947056e3e4495db87637e9349e1277fdc0a9dabad900d4ee3c1b` identify the exact checked version.

The conclusion reproduces the complete upstream residual proposition. A byte comparison of the 588-byte right-hand side against upstream H2 at blob `30c88a3e5e86215be40691ffd9d494b5332ac618` gave SHA256 `e95868a9be19ca50de53af0122b798c8fe3f945910b9120710ef84c1fe89b268`. The comparison is recorded in `SevenAssembly.signature.json`.

The theorem takes four explicit equalities stating that the relevant complete search certificates pass with empty hole lists. The first equality concerns the high initial state `[23,137,547]`. The other three concern `[5,23,137,547]`, `[17,23,137,547]`, and `[11,43,257,23,137,547]` with their corresponding fixed anchors. Each equality yields an initial-state contradiction via the respective proven `sharpSound` theorem. The checked binary partition assigns every number satisfying the upstream hypotheses to one of these cases. The final assembly supplies the witness bound `A=261` once all four equalities are provided.

All four initial-state proofs, the binary partition, and both search soundness theorems occur in this recursively audited development. An unconditional upstream solution still requires complete, checked concrete certificates for all four premise equalities and a successful canonical exact-target checker run.
