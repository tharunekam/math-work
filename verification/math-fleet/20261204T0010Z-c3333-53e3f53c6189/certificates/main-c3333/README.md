# Exact main C3333 certificate

This directory contains the actual checked compact positive-RUP proof, its exact
full input formula, and the unmodified checker source. It does not depend on
the retention period of a hosted Actions artifact.

The 64,367,174-byte binary DRAT proof is losslessly gzip-compressed to
20,314,001 bytes and split into five ordinary Git blobs of at most four MiB.
These are transport parts of one gzip stream, not individual gzip archives.
The exact 7,799,876-byte CNF is compressed separately. All part hashes, combined
compressed hashes, decoded hashes and byte sizes are in
`certificate-manifest.json`.

```sh
python restore_certificate.py --verify-only
python restore_certificate.py
gcc drat-trim.c -D_DEFAULT_SOURCE -std=c99 -O2 -o drat-trim
./drat-trim complete-c3333.cnf addition-only.drat -i -U -t 600
```

The restore helper checks every hash before writing, bounds decompression,
rejects trailing gzip data and unsafe paths, and refuses differing existing
outputs. It makes no network requests and runs no checker. The checker command
above is a separate actual proof verification; the retained local success
receipt is `external-check-receipt.json`.

Checker source: unmodified
[`marijnheule/drat-trim@2e3b2dc0ecf938addbd779d42877b6ed69d9a985`](https://github.com/marijnheule/drat-trim/tree/2e3b2dc0ecf938addbd779d42877b6ed69d9a985),
SHA-256 `d834b649f437e091597f5347f259b9f681087f89ca0844d0cee250a1a1a0c2ee`.
Defining `_DEFAULT_SOURCE` declares glibc's `getc_unlocked` under C99; no
checker algorithm or source modification is involved.

The checked input has 18,642 variables and 352,737 clauses. Its SHA-256 is
`83be4fa72fd7888a6969e7b51327f42ec8f9a302f2052955ad7c01e83268871a`.
The decoded compact proof SHA-256 is
`5ea3a4cc31f834b9f7b0d08085c5423f951d781f4505062802b30da10172badf`.

**Scope:** an external contradiction certificate for the saved strengthened
C3333X3 formula. The strengthening premises, physical encoding and normalization
still require their formal connections. The certificate does not cover the
other 39 budget orbits. No full-target official acceptance, Lean kernel trace
acceptance or publisher-ready status is asserted by these files.
