# Diagnostic data archives

The complete mass rows and smooth-endpoint rows are stored as deterministic .json.gz archives, with decompressed SHA-256 and Git blob hashes in ARCHIVE_MANIFEST.json. They are exploratory computational records, not accepted Lean statements.

Reproduce the uncompressed inputs with `gzip -dk mass_diagnostics.json.gz smooth_mass_endpoint_rows.json.gz` from this directory before running scripts that expect .json. The independent runtime/review_packing_certificates.py also supports transparent gzip reading. The computation scripts reconstruct and validate the factorization records; finite sampling makes no uniform or root-exclusion claim.
