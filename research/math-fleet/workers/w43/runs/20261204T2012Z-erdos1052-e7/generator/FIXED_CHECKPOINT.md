# Incomplete fixed-case search checkpoint

The five, seventeen, and Fermat-257 cases each reached 20,000 visited nodes and were paused. None is complete. These Python computations do not establish a Lean theorem.

The three deterministic gzip archives preserve every sealed node chunk, progress record, and complete pending stack from the immutable manifest. Restore each archive from this run directory and verify the SHA-256 and byte size of every restored file against `fixed_cases_20000.manifest.json`. Use the frozen `durable_sharp_v1.py` and the recorded source snapshots for exact resumption. The archived data have not been replayed in Lean.

The initial explicit-child variable-length encoding would exceed the 512 KiB upstream submission cap before all three cases finish. The next experiments compare tighter windows and implicit-child encoding. No file-size exception or completed-proof status is assumed.
