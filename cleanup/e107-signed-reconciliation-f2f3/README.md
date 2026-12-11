# E107 signed-receipt reconciliation

Session: `sess-20261211-2242-f2f3`. Metadata only.

W840 receipts **45151, 45152 and 45153 are landed**, and their exact canonical source bytes match the signed Git blobs and SHA256 values. The reduction and its two supporting proofs retain W840 authorship and the original signed publication history. The operations scalar digest represents the reduction; this packet separately binds all three files and landing commits.

W852/W9061599 receipt **62866 was rejected because the exact target was already proved**. The current canonical proof has different source hashes. The rejected filing is not credited as a merge; no new filing or proof repair is requested. Its registry record should be blocked with this terminal filing disposition and no retained lease. Original publication and source digests are preserved.

`reconciliation.json` records the current exact dispositions and source-bound evidence. `canonical-source-bindings.json` records the raw Git read commands, successful exit codes, lengths, SHA256 values and Git blobs. `raw/` contains the unchanged public signed envelopes and their request metadata. `ownership-before.json` preserves original worker records and the narrow ownership claims. The legacy human-readable queued reasons in completed operations entries are historical and are superseded by these current receipt outcomes and checkpoint.

No Lean file, checker, theorem, active do6v assembly/packaging claim, or 82f0 independent-review scope is changed. The active H2 and full Erdős107 problem are not declared solved.
