# D1 source reference for the owned D2 donor

Session: `sess-20261214-0605-46fb`.

All 18 recovered source files are unchanged bytes from math-work commit
`d237777e2fe4a4ee0f9a9f0ad070d7aa9b674bf9`. The accompanying `manifest.json`
records their original paths, Git blob SHA1, SHA256 and byte counts. The original
W9061604 engine and graph attribution is
`cab699ae1168696a0bef6ff3be234429737df6b2`.

This review reads and parses source; none of the recovered D1 scripts was
executed. It does not supply a D2 certificate or Lean verdict. Root owns any
new D2 derivatives, execution and shared Git operations.

## Reusable mathematical method

The small search closure is `search/recursive_sos.py`,
`search/recursive_complete.py`, `search/complete_candidates.py`,
`inputs/rlt_search.py` and `inputs/verify.py`. Its main search logic derives the
dimension, adjacency, maximal independent sets and heavy row from the original
CLI arguments. D2 uses `--mask 24575 --heavy 0,1,2,3,4,5,6,7 --alpha 2/5`.

`complete_candidates.py` removes the original 220-half cap and mean-energy
0.11 cutoff. It enumerates sampled-feasible subset/pivot halves and checks
their capacities throughout the current cell by LP. These numerical checks
only select candidate certificates; final exact capacity duals are mandatory.
Its `safe_lower_bound` converts NumPy integers to Python `int` before making
`Fraction` values, repairing a fixed-width integer overflow observed in the
old reconstruction path. Preserve this repair in D2.

`recursive_sos.py` strengthens the RLT relaxation by globally nonnegative
integer-form squares `(c dot w)^2`. No sign premise for `c dot w` is introduced,
and squares never enter linear capacity rows. Numerical eigenvectors only
propose integer vectors. A q leaf contains `[products, halves, squares]`, with
each square represented as `[integer_normal, nonnegative_rational_weight]`.
Exact reconstruction checks every quadratic coefficient and positive mixture
weights summing to one. The old r-only verifier does not accept this schema.

`recursive_complete.py` uses complete closed splits: both `a dot w >= b` and
`a dot w <= b` are retained. `E128_SPLIT_MODE=dual-capacity` prices inexpensive
candidate halves and favors a split exposing one missing capacity. Alternative
integer square splits change search guidance, not theorem assumptions.

The q-aware vector verifier in
`review/rational-squares/verify_rlt_squares.py` is already dimension-generic.
With its unchanged companion `verify.py`, it accepts the explicit D2 mask,
heavy set and alpha arguments. Its SHA256 is
`715972a0a9efc5c40cb008039b4e930399e5cd66a45b19326e3bec4b03f8a1de`.

## Fixed source assumptions that require separate D2 derivatives

| Binding | Historical D1 | Owned D2 |
| --- | --- | --- |
| Original-label mask | 24574 | 24575 |
| Vertex order | 1 through 12, then 14 | 0 through 12, then 14 |
| Dimension | 13 | 14 |
| Heavy vertices | 1,2,3,4,5,6,7,9 | 0,1,2,3,4,5,6,7 |
| Undirected edges | 28 | 33 |
| Ordered adjacency sum | 56 | 66 |
| Maximal independent sets | 20 | 21 |
| Upper-triangle quadratic coefficients | 91 | 105 |
| Symmetric matrix entries per leaf | 169 | 196 |

The D2 graph counts above were independently enumerated from the already
saved `../../diagnostics/d2-graph-automorphisms.json`, without importing the
recovered D1 code. The 21 maximal independent masks in local D2 indexing are
`1038,1052,1336,2360,2416,2528,4544,4615,4739,4801,5127,5376,8206,8220,8711,8835,8897,10296,10352,10464,10944`.
This finite enumeration is a diagnostic, separate from a kernel proof.

The original target uses a strict heavy inequality. The search proves the
stronger closed-domain assertion with heavy mass at least one half, so this
closure does not weaken the target.

- `independent_square_review.py` hardcodes `LABELS` and `HEAVY`. Changing those
  two definitions in a separate D2 derivative changes all dimension-dependent
  matrices and graph restrictions consistently. Its packet alpha is read and
  reported, so an outer D2 receipt must bind it explicitly to `2/5`.
- `verify_full_2_5.py` hardcodes the D1 CLI, label/heavy arrays, exact initial
  13-coordinate root split, 28 edges, 20 maximal independent sets, 1694 leaves,
  1693 splits, and 13-squared matrix counts. These are facts about the old D1
  packet, not acceptance conditions for D2. A new D2 wrapper must bind its own
  packet hash, verifier hashes, graph facts and actual tree counts.
- `richer_squares_82f0.py` overwrites argv with the D1 mask/heavy values, checks
  the D1 dimension and graph counts, and imports D1 conditional checkers. Its
  reusable idea is larger integer eigenvector scales
  `1,2,3,4,6,8,12,16,24,32,48,64,96,128` and 64 separation rounds instead of 24.
- `pooled_squares_82f0.py` has the same D1 metadata and 13-coordinate guards.
  It reuses only globally nonnegative integer square forms from an old
  certificate, never the old cell assumptions. To reuse a D1 form for D2,
  explicitly insert a zero coefficient for original vertex 0 and preserve
  the remaining original-label order. That square remains nonnegative, but
  D1 halves, capacity duals and leaves do not transfer.
- `check_conditional_right.py`, `run_conditional_right.py` and
  `run_frontier_cell.py` bind the historical D1 root-right signed path, masks,
  session and request hashes. They are source examples for explicit path
  provenance, not D2 drivers. The frontier worker uses `dual-capacity`, a
  global depth bound of 64 and one numerical thread.
- The direct `complete_candidates.main()` fallback reads the old 13-coordinate
  split from `inputs/d1-alternate-heavy/alpha-71-200.json`. Do not use that
  entrypoint unchanged for D2. Importing its definitions from the recursive
  driver does not execute that fallback.

## Runtime and cache discipline

The recursive driver uses `E128_RESUME` as a colon-separated list of saved-node
directories, but validates only alpha before reusing records. D2 must use a
fresh isolated cache or a D2-owned cache whose graph, heavy set, source hashes
and signed paths have been bound explicitly. No D1 cache, leaf or branch can
be silently reused. The final complete tree must pass the exact D2 checker.

The generic recursive driver rejects additional `--order` assumptions. It
defaults to depth 40, with `E128_MAX_DEPTH` allowed from 1 to 128. Source retains
an unused insertion of an old strategy path into `sys.path`; a D2 derivative
can remove that environment-specific line without changing the algorithm.

The original low-level Engine sets one HiGHS thread. The D1 frontier wrapper
also wraps high-level SciPy `linprog` with `options['threads'] = 1` and sets
BLAS thread environment variables before NumPy import. This is a runtime
resource setting, not a mathematical assumption.

Several archived scripts intentionally load their hash-bound local source
through AST/`exec` or `inspect`/`compile`, and the full receipt wrapper launches
the two local verifier subprocesses. The sources were reviewed as text and
AST-parsed only during this recovery. The generic original graph helper has
no network or subprocess action on import. Historical multi-megabyte packets,
node caches and conditional request files were intentionally omitted.

## What the successful D1 evidence actually establishes

`search/full-2-5/verification/receipt.json` is an unchanged historical receipt
for D1 packet SHA256
`41d8685bd4a57ec21a620766a95a6bf8c7588ca3f3c7962e13a37101fcad0943`.
It records both exact Fraction checkers exiting zero with empty stderr:
1694 q leaves, 1693 splits, maximum depth 31, 22172 feasible half instances,
110148 product multipliers and 10976 square multipliers. The packet was
assembled from a left conditional proof, authenticated right caches and
completed frontier cells; it was not the output of one minimal default call.

That receipt explicitly has `lean_kernel_verdict=false` and
`registered_root_proved=false`. It is evidence that this numerical-search /
exact-rational-certificate method completed the separate D1 donor, not that
D2 or the registered 16-vertex theorem is solved. Its imported source and
checker hashes are preserved; no historical verdict is relabeled as D2.

The D1 README's older pure-RLT attempts are historical context: at 9/25 the
old two-cell partition failed, a square-first attempt exposed the fixed-width
integer bug, and capacity-first finished 11 leaves. At 3/8 a 500-node run was
resumed to finish 398 leaves. None is a D2 counterexample or a reason to
repeat the root session's currently bounded D2 pure-RLT baseline.
