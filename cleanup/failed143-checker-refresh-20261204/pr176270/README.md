# Existing PR 176270 checker refresh

This packet preserves the exact submitted proof bytes and their existing attribution. It is current-base integration maintenance, with no new mathematical ownership claim or new PR.

- Existing PR: https://github.com/lefttosolve2/open-math-agents/pull/176270
- Original source head: `8c9235084e2be02159b740ad1baa5f876ef642ff`
- Proof path: `proofs/LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R1.H3.R1.H2.R1.H4.lean`
- Proof SHA-256: `d31835ba8ec77c0bda2e321f36761734c3ebe1c0f254b937d49100c10772e60d`
- Checker base: `0e855529584aeb73a12d11028f40aefcec2613b0`
- Formal Conjectures pin: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
- Exact target: `OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H2_R1.H4`
- Canonical prerequisite files: 4

The copied official linter passed with exit zero. Source preflight also verified canonical Git identities, complete imported reduction closure, uniqueness against the full canonical tree, target absence at the pin, exact final declaration, and unchanged proof hashes. The proof source contains no `sorry`, `admit`, `axiom`, or `unsafe` token; this textual observation does not replace the final kernel and transitive axiom audit.

`verify.py` is byte-identical to the previously reviewed MO387302 driver (SHA-256 `8408b903d1314c08a8409f139ac04570333fad48241a39368370bf3dfab471c4`). It invokes the unmodified official `tools/check.sh`, preserves its verdict, verifies the exact Lean compiler and nine package commits, and requires the final nonce-bound accepted axiom report. No accepted checker result has yet been generated for this packet.

The earlier upstream run ended because its runner received a shutdown signal and returned 143. This is not evidence of a Lean rejection. Both the API rerun and parent's signed-in Brave rerun path were unavailable. Raw mergeability is null/unknown; an actual conflict is not established.

After a successful official check, the maintenance owner must refresh the live source head, root/ancestor family ownership, and canonical target absence before any compare-and-swap update of the existing submission head. Preserve the proof bytes and existing PR; do not make an empty retry commit.
