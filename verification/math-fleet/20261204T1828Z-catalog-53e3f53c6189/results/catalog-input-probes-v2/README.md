# Exact input probes v2: row, exterior and boundary checks passed; mixed first-row batch OOM

Run: https://github.com/tharunekam/math-work/actions/runs/47413708386
Source: 69d76461375a19c93fabb6d5529271821392335a

The repaired generic row soundness theorem passed in 3.20 seconds. The three exterior-overlap probes passed in 3.81 seconds and four boundary probes passed in 6.21 seconds. In total 14 of 15 modules compiled and the successful-module audit produced 103 allowed reports. The mixed first-16-row FirstProbe module (2 covers, 10 conflicts and 4 tile-hole clauses) was OOM-killed with exit -9 after 48.68 seconds; its cgroup oom/oom_kill counters increased from zero to one. No compiler error or timeout was reported. The whole 119-report request therefore remains failed.

The exact 46,765-byte receipt has SHA256 97c2c84ace632527157ec3be2985d5a6caa76a0bc304d26541c5c7d9a7646089. Independent integrity verification passed for the actual 32,200,907-byte ZIP, SHA256 fc6ad61304933d67b110c23bba5827d37458cef5b2b4c8cca6137ffd4e8043dc. Exact request/driver/shell, console receipt, ledger, source/log/object hashes and the missing failed object all match. The acceptance reader correctly reports failure.

These per-module results do not turn the failed request into an accepted request. Any reuse of an individually audited object must pin its source, object and prior audit identity and explicitly retain this failed-packet provenance.

The successor cover pilot uses an equivalent arithmetic catalog lookup and smaller separate measurements. The exterior-only collision and boundary semantics remain the actual proved full-footprint semantics.

Exact retained records and all artifact-member hashes are committed here. Actions artifact 15883359356 expires 2027-03-04; reproducible compiled objects are not duplicated in Git.

official_checked: false
full_root_accepted: false
publication_ready: false
