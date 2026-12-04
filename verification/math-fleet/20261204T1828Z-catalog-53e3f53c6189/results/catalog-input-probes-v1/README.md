# Exact input probes v1: actual failed run

Run: https://github.com/tharunekam/math-work/actions/runs/47411501474
Source: 7044b387a5f85a22cf7d50e7b1167f85bde3b1ea

The real hosted helper request failed. Eleven modules compiled, including CornerIncidenceReview (21 allowed reports) and CatalogInput35. CornerPrefixRowReview failed with two Boolean precedence/type errors at lines 53 and 57. The three concrete probe modules were skipped because their dependency failed. The successful-module audit produced 95 of the required 119 reports. This is not whole-request acceptance.

The raw 45,037-byte receipt has SHA256 ea86b06f6be55fa0c3cefb6de4e30eb7cfa8f5062fe1663a121eb7a2bb3075c5. The downloaded 32,161,964-byte artifact ZIP has SHA256 3fb51b71293e497287b8fb6c3fe203b0290f28115d53ff7aac3b7c25ad4ccc4c. Independent artifact verification passed: exact console receipt, request/driver/shell, ledger, source/log/object hashes and failed/skipped object absence all match. The acceptance reader correctly reports failure.

Exact retained records and per-member hashes are committed here. The large ZIP is available as Actions artifact 15882686022 through 2027-03-04; generated data and objects are reproducible from the pinned sources. The archive itself is not duplicated in Git.

The artifact reader consumed the downloaded ZIP bytes in memory after a local disk-space failure. Its identity, hash, inventory, and compiled-object checks are unchanged; the exact executed reader is retained. No Lean compiler was run by the evidence reader.

Input-probes v2 changes only two parentheses in the row annotation, plus request hashes/revision metadata and packet paths. All other module hashes and resource limits remain unchanged. It must pass its own actual hosted run before acceptance.

official_checked: false
full_root_accepted: false
publication_ready: false
