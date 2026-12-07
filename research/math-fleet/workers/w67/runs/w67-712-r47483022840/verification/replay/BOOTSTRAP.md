# Fresh x86-64 executor replay

The hosted worker can start from a shell without a preinstalled Lean or Lake. This bootstrap downloads the official Lean 4.33.1 release through curl's configured network route, verifies its full SHA-256, checks the compiler Git commit, fetches the immutable W67 Git commit, independently verifies all module blobs, and invokes check-core.py. Use a single persistent shell or a single command on executors with separate per-process filesystems. The temporary directory lives in the requested work directory.

```sh
python3 bootstrap-core.py --commit 7cece7804499158a64d06e52ba088ad4337e8306 --workdir workspace/w67-official --receipt workspace/w67-official/receipt.json --emit-receipt
```

The December 7 recovery fetched the Git commit and verified the complete 570,405,234-byte release, including the compiler version and commit. The first attempt detected a zero-length file while a concurrent Git restore was still staging files. The bootstrap uses a single source writer for each pinned path. Only the runner's final VERIFIED receipt counts as the pinned compilation and axiom audit.
