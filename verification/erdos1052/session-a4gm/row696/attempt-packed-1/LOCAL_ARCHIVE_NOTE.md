# Preserved local segment checks

Session: sess-20261214-0603-a4gm.

These historical artifacts were recovered after the local executor returned.
The initial segment000 pilot was committed locally at b378f0d299c0959ffe26d904e779dd4e43bcfd37
(after rebasing earlier local history), but the outage delayed its remote archival.
Its original independent README is preserved as
`segments32-pilot-1/independent-review-historical.md` so it cannot replace the
current completion handoff.

The later `segments32-rest-1/receipt.json` records successful actual compilation
and target-only native replay of Seg001. Its last record starts compile-Seg002
at2026-12-14T06:45:58.665390+00:00 but contains no terminal exit code.
That incomplete receipt is archived unchanged. Its absent final result is not
reconstructed, and empty stdout/stderr are not interpreted as success.
`lane-split/` preserves the earlier scheduling boundary and held source.
None of these artifacts changes the immutable proof candidate or current status.

The complete successful result is independently established by run49234332540:
all33 segments and all46 modules compiled and were natively replayed, including
Seg002 and Seg017. The authoritative completion packet is
`../ci/runs/49234332540/` at3c3650f73dfcfc92977bc7b1300c92d7cd8adf3b
and independent review at2d4e2d9942ac0f6a935c2e4e399ecd8385843a6a.
See `../HANDOFF.md` for exact imports, statements and receipts.
