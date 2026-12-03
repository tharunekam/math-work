# Conditional eight-red exclusion

`ChunkedEightAudit.lean` states `GreenHitting.eight_excluded`. For every model of `Green17Bridge.counterexampleCNF`, at least one of the zero-based cells 261, 248, 229, 165, 190, 203, 204 and 169 is blue. The exact H4 goal requires exclusion of every model. This certificate covers one red assignment to eight cells.

The isolated full-source kernel run ended with exit 137 after 350.69 seconds. Its log was empty and the final axiom report was unavailable. The generic soundness and original-CNF bridge compiled, and the kernel checked a 272-node sample. The complete eight-red exclusion remains unverified in Lean.

## Proof and certificate

The counterexample formula supplies a red cell in every 17-term progression and in 261 through 275. It also excludes monochromatic red triples and includes the endpoint pairs and two terminal blue units. `extend` adds a red sentinel at index 278 and colors every greater index blue. The endpoint-pair clauses then exclude every red triple ending at the sentinel.

The checker chooses a positive clause and enumerates its possible first red cell. Earlier candidates in the clause receive blue bits. Each new red cell and each earlier red cell force every distinct completion of a three-term progression blue. A branch ends when a positive clause consists entirely of blue cells. Lean proves the branching and propagation rules sound for every valuation satisfying the original formula.

The untrusted generator `partition.py` reads the solver's binary preorder and divides it into 221 chunks. Each cut references an already proved subtree and checks equality of its complete red list and blue bitset. Each chunk contains at most 400 certificate words. A 13-bit word names a geometric progression, the 15-cell suffix clause or a child cut. The 61,860 original nodes require another 220 cut references. All words and concrete states are included in the Lean source. `check_partition.py` independently decodes and replays these serialized chunks. Its receipt is `partition-data-audit.json`.

The source imports Mathlib and includes the original-counterexample reduction, the checker soundness proof and the certificate. Each arithmetic certificate check uses `decide +kernel`. The final command prints the axioms of the named theorem. The generator and Python replayer supply data and diagnostics. The Lean source has no runtime dependency on them.

## Verification record

`full-receipt.json` binds the isolated check to the source hash and records the exact command. The run uses the fleet's exclusive runtime lock, a single Lean worker, a 30-minute timeout and a 7 GiB aggregate RSS guard. `full.log` contains combined standard output and standard error. The endpoint theorem requires a separate global certificate.

The pinned toolchain is Lean 4.33.1, revision `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
