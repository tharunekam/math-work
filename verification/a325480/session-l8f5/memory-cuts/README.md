# A325480 kernel-memory fallback design

Session: `sess-20261211-2248-l8f5`. This is a source-reviewed candidate and a proposed bounded experiment, not a Lean acceptance or a replacement for the original certificate archive.

## Observed boundary

The original seed-25 group-0 Result contains four separately checked offset proofs. Offset 2 already occupies its own `decide +kernel`, so smaller Result files or splitting the group at offset boundaries will not divide the failed conversion. The uncaught diagnostic on run 48904150511 reported `(kernel) excessive memory consumption detected` with compiler `-M12000` after 41.465 seconds. Its separate computation returned `true`; that computation does not establish the theorem. The parent's unchanged-proof `-M24000` attempt remains a separate resource experiment.

The original `checkBlock` unfolds a recursive `checkUnder` tree and `chkKids` traversal in one conversion. A resource increase may accept this offset, but there is no measured linear relation between node count and memory. Nine already authenticated decoder inventories contain 108,805 nodes across 639 later offsets; 45 offsets have more than 400 nodes. The maximum is seed 34, offset 11, at 965 nodes, followed by seed 33, offset 56, at 927. These are historical certificate dimensions, not new kernel measurements.

There is an existing successful model for this approach in the unchanged G00 Data module: its authentic dictionary proof is already split into 9 field batches, 8 normalization batches, and 41 row batches, then combined by named span lemmas. That exact module passed both compiler and independent kernel replay. This establishes that its present dictionary evidence is usable; it does not predict the cost of a recursive-node proof.

## Minimal compositional cut

`Owner36KernelCutsL8f5.lean` imports the existing repaired Lookup module and refers to its original private semantic declarations through Lean's `open private` facility. It does not change a checker or a dictionary. Its candidate lemmas reuse `projected_sound`, `empty_of_sub`, `expandUnder`, and `checkUnder_sound` to expose these operations:

1. Prove a single concrete `projected N state rem upper token = 0` equality in the kernel and close that node.
2. Prove one concrete projected-bound equality and supply the existing semantic invariant for every valid child. The original `expandUnder` then closes the parent.
3. Establish coverage through an exactly checked filtered child list, preventing omitted, duplicate-as-substitute, or invalid child assumptions from establishing the conclusion.
4. Obtain a child invariant by checking only its original `checkUnder ... = some tail` subtree with literal state, upper bound, and stream endpoints.
5. Lift the completed invariant to the unchanged public `Covered i lo (lo+1)` type. Existing `combineBlocks` and `seed_of` remain the final assembly mechanisms.

Named theorem constants retain the arithmetic evidence without requiring parent proofs to normalize each child's original computation again. Every closed projected-bound equality or subtree equality still requires a genuine kernel proof; an incorrect trace or guessed mask cannot satisfy these premises. The node invariants contain no LookupSource assumption. The projection lemmas use exactly the original authentic lookup instance.

## First experiment if the resource retry fails

Start with one cut at offset 2's first recursive node. Its state is `[(23,-33),(3,-10),(2,0)]`, remaining primes are `[11,13,5,7,17,19,29,31]`, and initial upper mask is `2^47-1`. The original word's first token is 7 by its existing decoder. A source-level integer calculation yields 35 valid first children. These concrete facts are recorded in `source-analysis.json`; the experiment must recheck them in Lean.

Use a separately recorded, computation-only trace of the original `projected`, `choice`, `advance`, and `checkUnder` functions to obtain the first bound and each child's exact stream inputs/outputs. Treat this trace strictly as candidate data. Independently prove the first bound, the exact filtered list, and each child subtree result; compose them with the candidate helper. Preserve the original large word and show how every child stream was recovered, even though the semantic composition itself needs no new certificate-word hypothesis.

If a particular child still exceeds the cap, split that child recursively. A single-node projected equality is the smallest planned arithmetic unit. Only if that unit itself fails would a second, separately reviewed split of the `sparsePivots` fold be justified. Do not pre-generate thousands of node modules before the one-cut experiment produces real measurements.

## Publication and verification boundary

The helper is currently uncompiled. Its exact private-name resolution, list-filter interface, proof terms, and final fresh-kernel replay remain pending. Full semantic composition must be checked against the unchanged canonical parents and the exact authentic Data module. No source archive is modified. If this route is adopted, the owned replacement Result and helper need explicit new source pins, source-change provenance, exact Covered/seed interface audits, recursive axiom checks, and genuine compiler/kernel receipts. Earlier failed Result objects remain excluded from every reuse inventory. The earlier author's exact H2 PR retains filing priority.
