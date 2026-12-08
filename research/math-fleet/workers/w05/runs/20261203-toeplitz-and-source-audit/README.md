# Reviewed research checkpoint

This is an archival research contribution. A374068 and the full MO479341 conjecture remain open. No original open problem is marked solved or accepted by this archive.

## A374068

Exact enumeration tested all 4,037,913 weight arrangements at matrix orders 2 through 11. Increasing order was the unique minimum. All transpositions and three-cycles from increasing order were checked through order 20. No counterexample was found.

The written partial results include global minimization for all nonnegative weights through order 7, two all-order special families, and a bound on weight spread. A separate assignment-duality argument proves minimization of the largest derangement product for every order and every positive weight list. The full permanent sums those products, and that comparison remains unproved. The independent review explicitly checks this distinction.

The Lean helper proves Ryser's finite subset formula and its natural-number specialization. It compiles with Lean 4.33.1 (compiler commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6), formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53, and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Both named theorems use only propext, Classical.choice and Quot.sound. This is a helper verification, not an official accepted verdict for A374068. The separate unreviewed two-color derivation is excluded.

## Other preserved work

The preceding 38-file archive is copied byte for byte from the already published research commit 3b03fa20efcb0fd838f929f63abd801ffccb166c. It preserves the earlier simplex constructions with their prior-art corrections, the order-five and order-six meander certificates, and the retired birthday-inequality notes. The added meander notes give necessary conditions and a counterexample to an attempted proof method; they do not refute the actual meander conjecture.

The source screen and sanitized PR ledger explain why several tempting targets were excluded. The 1,091-ID index comes from canonical source snapshot 5fc19e6d50d87fb8801b87c49e46f7755deec21b. It is a historical screening inventory, not a list of currently unclaimed problems. A203529 research began subsequently and is not reported solved here.

The independent-w07 directory preserves the exact supplied three residue lemmas and a separate compilation receipt with raw output. Each uses no axioms. These are small arithmetic helpers, not a proof of the McCranie conjecture. Public command receipts replace the original sandbox directory with the documented ${WORKSPACE} placeholder; proof and output bytes and hashes are unchanged. The source-handoff directory preserves the requested A018188 canonical conditional statement and its provenance. That statement does not assert the existence of Grantham's special subproduct.

The archive contains source files, result logs, mathematical reviews and hash manifests. It adds no workflow or executable binaries and changes no coordinator, proof target, active lease or submission-fork branch.
