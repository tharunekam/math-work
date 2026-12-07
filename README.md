# Searchable historical W28 theorem inventory

The snapshot is commit fff70e3b8ad43320eddba49260d6d7f9dcffd266 of tharunekam/math-work, directory research/math-fleet/workers/w28. All 466 Markdown paths are included, with 465 distinct Git blob identifiers and a total of 3,016,937 bytes counted by path. The single proof-development run 20261205T1649Z-derivative-gauge contains 309 files. The earlier 20261204T0657Z-erdos50 and 20261204T1832Z-resume runs supply another 49 and 47 files; both top-level papers and their dedicated subdirectories matter. The remaining Markdown files also appear to prevent omissions. The immutable Markdown source tree is fc11e642b56951aa7ff1756e373c14e0f0388365.

For a new proof idea, begin with PRIORITY.md. Search synonyms and the statistic's closest prior formulation across the full source. Use the case-insensitive command `node audit.cjs "point process" "prime"`. It searches both full texts and paths. `node audit.cjs --id 100` returns a numbered document's metadata and verbatim passages. Consult its complete text in sources before drawing a novelty conclusion. This is a snapshot. Changes after the pinned commit need a new search.

all-paths.tsv contains every Markdown name, exact blob SHA-1 and byte length. The 30 JSON-lines files in statements contain a deterministic opening passage and additional theorem, corollary, scope and limitation passages with inclusive original line numbers. All headings and their line numbers are indexed. A manuscript without explicit theorem labels still has its opening passage and full text available. Some papers state a decisive implication only in a proof; the verbatim passages serve as an entry point, and the search reads every line. Historical files are retained even if a newer version supersedes them. This is source indexing and a focused mathematical priority audit, not independent certification of all statements in the corpus.

To verify a checked-out copy run `node audit.cjs --verify`. It computes each original Git blob SHA-1 and byte count, checks membership and totals, and byte-compares the reconstructed passages with every stored shard. The checker uses Node built-ins. The normalized source registry and all excerpts were generated directly from the Git blob contents. The source hash tally was additionally checked independently against every retrieved original blob. The manifest below gives the number of files in every nonempty worker directory or run.

| Worker path | Markdown paths |
| --- | ---: |
| (root) | 2 |
| erdos50 | 1 |
| mo474969 | 2 |
| runs/20261204T0626Z-upstream-landings | 1 |
| runs/20261204T0657Z-erdos50 | 49 |
| runs/20261204T1832Z-resume | 47 |
| runs/20261204T1907Z-mo259626 | 3 |
| runs/20261204T2001Z-admission | 1 |
| runs/20261204T2114Z-admission | 1 |
| runs/20261204T2215Z-admission-and-publication | 2 |
| runs/20261204T2241Z-reduction-review | 1 |
| runs/20261205T0055Z-quotient-incidence | 2 |
| runs/20261205T0124Z-rank3 | 2 |
| runs/20261205T0350Z-signed-shell | 2 |
| runs/20261205T0532Z-neutral-cofactor | 1 |
| runs/20261205T0536Z-fermat-support | 16 |
| runs/20261205T0610Z-fixed-power-prefix | 7 |
| runs/20261205T1620Z-factor-count | 3 |
| runs/20261205T1626Z-classical-support | 9 |
| runs/20261205T1649Z-derivative-gauge | 309 |
| runs/20261205T1802Z-admission | 1 |
| runs/20261205T2243Z-mo259626-linux | 1 |
| runs/20261205T2246Z-native-retry | 1 |
| runs/20261207T0102Z-mo503885-review | 1 |
| scouting | 1 |
