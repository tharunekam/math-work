# Outer61 source checkpoint

Session: `sess-20261211-2304-n2xr`.
Ownership: shared claim `83aa8be71749acf751e945b651c651b00fc86bf9`.

## Status

SOURCE_REPAIR_COMPLETE_AWAITING_EXACT_STOCK. This packet records a two-space lexical repair and its provenance. It does not claim a proved registered theorem, stock acceptance, submission, or merge. No checker is launched by this checkpoint.

## Frozen source

- Candidate: `lemmas/E1052Outer61N2xr/Outer61Subset.lean`.
- Candidate: 457496 bytes, SHA256 `e53c986afef19239a5c29ade6802535c1e3abec88aee1d09c8c41badac09f978`, Git blob `89999144a3303ebbb0bb440a00663fa657407a03`.
- Original: 457494 bytes, SHA256 `2b09476db38312d3d2919c0f444b5205c4c10165fa9211e4e1a46447f8440d52`, Git blob `1018955de219b5e505dde4a9f782dcdc01ff3a71`. The unchanged original is included as `original-source.lean`.
- The only change is `j<i` to `j < i` in the row schedule at line648. Reversing that change restores every original byte.
- All2926 certificate rows, record arrays, dictionaries, imports, resource options, credits, hypotheses and the final registered signature remain unchanged. See `source-audit.json` and `source.patch`.

TheBarLab introduced the registered recurrence; W43 and W36 supplied the search; W114 supplied the original priced forest; W406 supplied the finer dyadic prices, proper factors, independent row checks and assembled source. This session changes only the lexical spacing.

## Why the repair is new

Pinned Mathlib registers `<i` as the principal-segment notation token. The unspaced source consumes that token before the following conjunction. The immutable RowsProbe reports the matching parser error and a failed dOk definition. Three pinned Lean4.33.1 lexical probes demonstrate: original syntax without the token passes, the same syntax with the token fails at column32, and inserting only the two spaces passes. This is a lexical demonstration, not a full Mathlib or candidate compile.

The original full stock run47860483246 rejected this exact source. Its receipt retains only the last6000 diagnostic characters, so the original full-file first error is not directly observed. The parser repair must still be verified through the complete exact stock checker; further diagnostics or resource failure are possible. Do not weaken any gate or change certificate data to obtain acceptance.

## Original failed evidence

`provenance/failed-stock-47860483246/artifact.zip` is the original66431-byte artifact16166696568, independently matched to GitHub SHA256 `78b3d59c6b4b37061869ded19fd5836fe577f05567713a1b0e6ba5783e3ff441`. The complete47-member archive is retained with a hash index. Selected readable receipt, command, source bindings, output and metadata copies are included. The ZIP retains all original import logs; repeated large expanded import logs are intentionally omitted from this packet. The original full job log is included.

The separate old diagnostic and its full job log are preserved under `provenance/row-diagnostic-47783638318/`. Its errors remain failures and have not been relabeled as acceptance.

## Selection and concurrency

`selection/findings.json` records the precise diagnosis, registered parent and ownership scope. `selection/priority/` records the finite all-author current PR window and its immutable-head fallback for the oversized PR261717. No exact or ancestor filing was observed within that coverage. Older unseen batches, cache age and later arrivals remain explicit limitations. Refresh priority before publication.

This isolated checkpoint changes neither the shared ledger nor any workflow. The separate inert harness preparation owns its own files. Root integrates the frozen source packet after independent review, then controls exact stock activation.
