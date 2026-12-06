# Independent original W842 artifact audit

On 2026-12-06 a native Python audit authenticated five original GitHub Actions archives, including the accepted 517018-byte H2 and the two new failed suite receipts. The exact audit source and stdout here have Git blobs a2d03e0a41be615c1cac165adbd63f1f435b6388 and bce0bc305bf9b6b289231f15c1cdb7c9a869b021 respectively. Native audit exit 0, elapsed 0.84 s. The first audit iteration incorrectly expected a source_sha256 field on dependency-blocked rows; the final script checks the staged source bytes against the input manifest for every row and the recorded compiler source hash for every nonblocked row.

Original archive URLs (authenticate against report.json before replay):
- https://github.com/tharunekam/math-work/actions/runs/47616227444/artifacts/15980883300 — twenty native run, 7.77 s
- https://github.com/tharunekam/math-work/actions/runs/47616227444/artifacts/15980551369 — partial-intervals native run, 112.27 s
- https://github.com/tharunekam/math-work/actions/runs/47616324269/artifacts/15980470172 — accepted uniform H2 with retained original parent
- https://github.com/tharunekam/math-work/actions/runs/47608080025/artifacts/15978289286 — 432-target suite, 118 pass / 1 fail / 3 blocked
- https://github.com/tharunekam/math-work/actions/runs/47615019710/artifacts/15979642213 — 21-target suite, 16 pass / 1 fail / 5 blocked

Run python3 -I audit.py DIRECTORY_WITH_ORIGINAL_ZIPS, naming the five files github-actions-artifact-<id>.zip. The original matrix actual.json files were byte-identical to the expected output at 8501bd09836d50619a2831b63a706f0c329337e1; the actual stdout and expected copies below reuse precisely those Git blobs, not a reconstructed verdict. The original entrypoint copies are retained for provenance; invoke at their original paths in a complete checkout of that source commit (including all original data/imports), not from this evidence folder. The reported SHA256 source bindings are in the original matrix manifests; the two script Git blobs and two expected JSON Git blobs were independently retrieved at the pinned commit and match the original source-tree inventories.

The H2 original accepted verdict is preserved unchanged. Owner's PR357 already merged 2026-12-06 09:33:45 UTC at 0e3faa474474fe1fd3384a08540a34e3e82dff85, with an existing separate archive recovery on verification/w842-upper-two-child-repair. The priority response included in the H2 archive is historical (08:58 UTC), not a new all-author observation. Do not duplicate the publication.

The remaining suite diagnostics are FourSixGraph's small_layout (omega after unfolding triangle) and SmallBlocks' chained array lookup. Both owners already advanced their own repair refs (5df931fc890312d578e822bd3e5080e48ea857ec and bf5a133967685be85f6f95cfb5bdb97862208606). No source patch or new workflow dispatch here. The two incomplete suites are not fully accepted.

This is an independent audit of actual original checker artifacts and two successful hosted native computations, not a new Lean run or a new mathematical threshold. Credit remains with the original authors and constructions, including Stacey–Weidl, Ranđelović, ordinarybob, Air-crypto, i-qedaudit, and the assigned W842 owners. No new official statement review, lease, submission or merge is asserted.
