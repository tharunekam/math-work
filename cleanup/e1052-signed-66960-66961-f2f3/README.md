# E1052 exact signed-receipt reconciliation

Session: sess-20261211-2242-f2f3. Scope: metadata for receipts66960 and66961 only.

Receipt66960 is landed at668146d6e9b064233a6eb0a96d75ed1c23fd8ddf. Its raw canonical bytes match both the signed Git blob and SHA256. Receipt66961 is rejected because the target was already proved; its signed source differs from the canonical proof. The canonical H4 source belongs to FahadSirafy atf41ffc07c6742d4bb3874f000cd815744debae41. The primary commit's entire addition patch reconstructs the exact canonical source bytes. Original signed publication and ancestor research credit are retained.

The raw envelope also includes66962, which is outside this reconciliation. The broader W406 task remains phase work with its original owner and compound checkpoint; no exact leaf operations record exists, so this metadata work makes no operations mutation. All root f2f3 numerical proof and peer claims are preserved.

This packet contains public receipt evidence, reproducible source hash bindings and incumbent authorship, not a new Lean check or proof filing. See reconciliation.json for exact paths, states, hashes, scope and operations limitation.
