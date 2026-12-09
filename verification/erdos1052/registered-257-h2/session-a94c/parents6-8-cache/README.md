# Native registered parent cache for levels six through eight

These three original source builds ran in dependency order during the single pinned Lake command recorded in `build-receipt.json`. Each numbered receipt identifies its upstream source blob, compiler and project, original Lake completion line, independently recomputed native hashes, and the SHA-256 of all seven portable outputs. The archive payloads were decompressed and compared with the original output bytes. `zstd -dc build.log.zst` reproduces the complete combined console log.

Use the pinned 64-bit Linux environment and canonical root specified by the fifth-parent packet. Restore and validate the four original registered parents, then restore and validate the fifth parent. With the same verified release first on PATH and both arguments specified as absolute paths, run the unchanged registered cache restorer from this packet.

```bash
python3 restore.py /path/to/pinned/formal /path/to/upstream-checkout
```

The restorer checks the canonical source and revisions, verifies archives and each member, installs into the private project and runs Lake with `--no-build` across all three targets. An unsuccessful Lake validation is a cache miss. Registered leaf submissions require their own stock checks.
