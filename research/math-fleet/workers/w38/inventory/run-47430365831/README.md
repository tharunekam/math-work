# Complete public pending-PR inventory

Read-only cursor traversal: https://github.com/tharunekam/math-work/actions/runs/47430365831
Exact audit source: `ea63cbf8efa097c4b6b9715d358c1398b3b1ad9f`.

The upstream open scan traversed 503 pages and observed 50,294 distinct PRs between 21:37:20Z and 21:56:52Z on 2026-12-04. The final page reported 50,230 currently open; concurrent merges and closures account for the difference during this non-atomic traversal. The fork had zero open PRs. A further 58 pages traversed 5,800 recently merged PRs, stopping at the 24-hour updated-time cutoff. No duplicate rows or broken cursors were observed.

The artifact contains the selected public PR metadata, the full 74,016-target index, and 562 page receipts. Root verified the ZIP digest, every output digest, complete cursor chains, row states and counts, and cutoff/end termination. `ROOT_VERIFIED_PR_INVENTORY.json` records exact hashes and provenance. `PAGES.json.gz` is the complete cursor receipt, deterministically compressed. `excluded-root-ids.json.gz` contains 31,101 conservative root exclusions from explicit proof paths, problem URLs, text mentions, and additional title/body/head normalization. Generic text mentions only exclude candidates; they never establish a proof or claim ownership. The filtered stated pool contains 3,962 candidates before fresh ownership, status, and signature checks.

Before claiming a surviving candidate, re-fetch canonical upstream, relevant live claims and worker/fork branches, exact open PR files, and its live problem page. Neither this audit nor a merged statement or reduction is a completed mathematical proof.

The raw archive SHA256 is `092bd439e9dd0e1a48dcf03a7c0b2e96d2ffc297063ed3d6bb29ce83fe42340d` (artifact 15895366454, 18,002,235 bytes). The archive contains no tokens or private credentials. `verify_inventory.py` reproduces independent hash/cursor validation and candidate filtering from the preserved archive and previously verified source catalogs.

No root was claimed or solved by this audit. Erdős 30 remains open, with 42 research lemmas verified and zero sorry in those checked modules.
