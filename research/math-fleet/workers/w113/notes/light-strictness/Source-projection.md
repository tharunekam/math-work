# Reconstructing the original broad light-cell equality inputs

The original C00, C04 and C08 endpoint trees give 14,562 disjoint affine leaves and 219,082 selector policies. The independent extraction verified each original normalized SHA256 before discarding any information from the equality projection. All three projections use unmodified, positive generator data and preserve the original indices and order. The numerical identities establishing the weak sparse-half conclusions have their own original kernel and integer receipts.

| Cell | Normalized bytes | Leaves | Positive products | Positive squares | Positive density terms |
|---|---:|---:|---:|---:|---:|
| C00 | 55,864,017 | 9,428 | 971,798 | 20,849 | 0 |
| C04 | 12,192,727 | 2,000 | 226,041 | 5,251 | 0 |
| C08 | 19,560,779 | 3,134 | 345,167 | 8,263 | 0 |

For C00 the 39 individually hashed multipart blobs yield the exact 15,166,940-byte XZ archive at registry 05bd98fb1aea37d8b88a1d98b19e7c7428d79f2c. Its decompressed source has SHA256 e5cd30cbe11f21d576a0ebf41bf4ed7047aeb3fafa85028e0418bae7a064c1bb. C04 and C08 share the 500,704-byte frozen baseline archive at Git blob 2662b6085689e8da82be13a57125259176af5751. Each has four disjoint additional shards. The original branch, Git IDs, raw normalization and independent complete-tree projection digests are preserved in source-projection-receipts.json.

The serialized compact projection has keys base, splits, leaves, in that order. Both arrays follow original tree preorder, visiting the negative child (0) first. Each split stores the pair [path, original mask]. Each leaf stores [path, {pairs, squares, density, policies}]. A pair encodes the two original linear-row indices as (i shifted left eight bits) plus j. Integer square vectors are retained as written. Rows first equal the original base, then the signed split vectors in path order; a bit 1 uses vᵢ=2·bit(mask,i)−1 and bit 0 uses −v. Every product index was checked against the actual path's row count. There were zero zero-coefficient terms.

Run the adjacent Python 3.11+ verifier with one of the following commands from a W113 checkout containing the registered source objects or with the standalone downloaded normalized source. Each run handles one of the three physical cells.

    python -S verify_broad_source_projection.py --repo /path/to/math-work --cell 4
    python -S verify_broad_source_projection.py --normalized /path/to/normalized-source.json.xz --cell 0
    python -S verify_broad_source_projection.py --repo /path/to/math-work --cell 8 --prove-cores

The first two commands authenticate the original data and recompute the entire compact projection digest. Add `--project-to /new/path.json` to retain exactly the bytes being hashed. The final option `--prove-cores` additionally runs the exact original rational equality-elimination algorithm on all nineteen mandatory nine-vertex support cores. At a surviving leaf it tests every named positive support containing a surviving core. It outputs the actual remaining path/exact-support arrays and independently requires their set equality with the original 128-branch list in commit 2ba887e959b9c15cca0b38ef65849fe839db01e4. The 88-branch source handoff at cbbbee94ce41812cf608e543fc0e3e2b54c19fbe contains the actual selected original endpoint policies, terms and signed ancestors. Exact endpoint interpolation on these surviving equality branches is a separate argument.

The Python path uses a temporary SQLite table to canonicalize the C04/C08 sources without retaining all their policy arrays at once. It then memory-maps the raw normalized JSON, reads each numerical leaf in isolation, and incrementally hashes the projected output. This allows the model-independent byte comparison and the optional exact elimination to execute in the same pass through terminal nodes.
