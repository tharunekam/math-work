# Canonical chunk equality proposal

**Status: UNCOMPILED / UNVERIFIED. No activation. No concrete E107 chunk or full-target acceptance is claimed.**

Session: `sess-20261210-0027-b95b`.

## Bound input

The proposal targets the exact 521,109-byte hosted proof at event `faac925786c21ad2c677c98ba980833204c4a055`, SHA-256 `19b2e597fd1218a13de26c5414e6a6bebcc30d0552c229e07403411889816335`, Git blob `72c76732a8ca4425c3a714d7e4bf1a58173b2833`. The running hosted source and workflow are unchanged by this proposal.

## Files and insertion locations

- `draft-fragments.lean` preserves the exact six-section, 8,678-byte design. It is an insertion draft, not a standalone module. It has not been elaborated.
- `draft-sections.json` maps its six sections to line ranges. Insert the selection lemmas inside the existing `E107VerifiedSelection` context where the original private `chooseFrom` is available; insert generator helpers and factorization in `OMA.E107ReachCNF`; insert certificate machinery, individual blocks and assembly in `OMA.E107CompactProof` after `packedClause`, replacing the existing equality block. Private-name access, placement and proof scripts must be checked during integration.
- `boundaries.json` and `boundaries.csv` contain all 49 blocks, including ten empty blocks. Counts and offsets are untrusted JavaScript observations until their local kernel proofs pass.
- `GenericLemmas.lean` is a separate Init-only generic proposal, with no concrete E107 data or target. It includes axiom-report commands. It is uncompiled in this publication and requires independent exact-toolchain verification.
- `manifest.json` binds inputs, files, estimated size and verification status.

## Design

Factor each existing outer-a row generator into a helper retaining its inner body exactly: Q, C, F; central rows form Z. Symbolically expand only the 16-element outer point list. Prove chooseFrom/map and chooseFrom/append identities generically. Each separate block theorem checks its original length and equality of its selected encoded rows to one consecutive packed interval, using explicit numeric original/packed offsets. Compose the 49 certified blocks with the generic join lemma.

There is no `rows.drop`, full-prefix length computation, global conjunction `decide`, or unproved replacement of the original canonical generator. Selection precedes clause encoding after a generic proof. Never replace the 49 independent proof declarations by a single computation over all blocks without new resource evidence.

All 26,849 original rows and 9,538 selected rows are covered. The largest block has 4,550 original rows; no block has more than 675 selected rows. These are structural sizes, not proven runtime or memory guarantees.

## Source-size limit

The preserved draft is 8,678 UTF-8 bytes. Replacing the current 217-byte equality block adds 8,461 bytes to the 521,109-byte input, projecting **529,570 bytes**, or **5,282 bytes above** the 524,288-byte stock limit. Namespace integration or edits may change the final size. This is not a fitting candidate. Any separate choice-table packing, whitespace or comment savings must be measured on the eventual exact file; no fitting or accepted file is asserted.

## Verification status

No Lean compilation, concrete chunk computation, stock checker, workflow activation, new job, registry claim, or submission was performed for this publication. Generic helper verification, if later obtained, will not establish any concrete chunk or full-target theorem. Existing official time, memory policy, lint, signature and axiom gates remain required.

Pinned core lemma references used while designing:
- Lean 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Init/Data/Array/Basic.lean: List.toList_toArray is rfl.
- Same commit, Init/Data/List/Range.lean: List.range'_append_1.
