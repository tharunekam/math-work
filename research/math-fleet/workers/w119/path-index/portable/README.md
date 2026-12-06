# Immutable upstream pull-request path index

The frozen dataset covers 5,983 head records for 5,979 distinct upstream pull requests, through PR 195982. Four PRs have two observed head commits. The 12 original ZIP archives are identified by size and SHA-256 in `source-shards.json`. The index records additions and modifications relative to each source archive's canonical comparison trees. The 61,098 unique path/blob pairs cover Lean files under `proofs/` and `reductions/`. The 11,751 distinct membership bitmaps map each pair to immutable PR heads. Run a current upstream, pending, signed, and desk check separately when selecting work.

```sh
python pack_index.py source-shards.json shards
python combine.py source-shards.json shards actual-paths.json.xz
python query.py actual-paths.json.xz oeis-a332242.R1.H1 --exact
python query.py actual-paths.json.xz oeis-a332242
```

The expected compressed output has SHA-256 `b40a36cc11c9f45efed5d185251247233f390ede146ca18751598db5877c0fd5` and size 2,356,192 bytes. The family query in this example returns one alternate R1 reduction at b77c2652cdba68054e5ec1464cf407c3c6c291a9 in PR 178558. The exact H1 query returns zero entries within the frozen coverage. The local reconstruction was checked against 55 separate family/shard extracts.

A separate hosted implementation built a SQLite inventory directly from the same 12 archives. The completed GitHub Actions run is [47520778792](https://github.com/tharunekam/math-work/actions/runs/47520778792). Its archive ID is 15935467578, size 1,194,024,988 bytes, and reported SHA-256 is `0660883f50cb944eb0128412f1b5e4f27eef3c6a074924f1589906e9231fa64e`. GitHub lists expiry on 2027-03-05.

`live_compact.py` supports supplemental checks against a caller-supplied manifest of advertised immutable heads. It records the exact baseline and source trees per batch to support new comparisons. Use the union of all observed heads before interpreting an empty result.


## Later immutable revisions

`supplemental-paths.json.xz` uses the same query format. It contains 1,681 immutable PR revisions from 1,674 distinct pull requests and one baseline control, observed through December 5, 2026 at 14:08:40 UTC. Each set bit in a path/blob entry identifies a row in its own head table. The baseline control is listed as `main`. Run `python verify_supplemental.py supplemental-paths.json.xz supplemental-receipt.json` to validate the digest and all internal references. The historical file has 5,983 archived head records. A PR number can occur in both snapshots. Query them independently and deduplicate by the pair of PR number and commit.

The Actions check rebuilds the historical index from all 12 input archives, compares every output byte against the committed file and validates the supplemental index. The committed copies are also available directly when an Actions runner is unavailable.
