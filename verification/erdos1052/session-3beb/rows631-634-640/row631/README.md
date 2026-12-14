# Exact original packet 631: ordinary 9749

Owner: `sess-20261214-0600-3beb`; atomic claim
`e868b5691e0a473618f1ca14c04d3ec138c349d9`.

The target is the unchanged original `E1052H3Ced9.Remaining.Ordinary9749.accepted`,
with its original position theorem at ordinary-table index 244 and its original
semantic closure. The source is pinned to commit
`61fa3e91347285df3e135ed9ecc204f34b9a0f56`, blob
`4edb8f72fa2a99110a389f5aaa1f4271caf6452b`, SHA256
`078fcfed74e438d8a890976c3b20c09add879e476d8fca0693c5812bc6ae30c0`.
The byte-exact original is preserved in `original-source.lean`.

## Construction

`Generate.lean` evaluates the unchanged `H3SegmentedF2f3.cachedAdvance` to
propose complete literal cursors at 32-action boundaries. The row has twenty
segments and terminates at `([], 0)`. This program generates witnesses only.

`build_row.py` renders `Data.lean`, an independently kernel-decided expansion
equality in `Initial.lean`, twenty `SegmentNNN.lean` modules, and `Assembly.lean`.
Every segment proves the original cached evaluator equals its proposed complete
cursor using `decide +kernel`. The already proved residual-preservation theorem
then composes all segments. Original configuration checks and
`H3ResidualF2f3.test_of_residual` recover the exact original Boolean conclusion.
No search-only conclusion replaces that Boolean theorem.

Original search/certificates retain Witeg/d425/324f/ced9 and inherited credits.
Residual composition and cached adapter retain f2f3's credit and unchanged bytes.

## Verification and resource policy

Use pinned Lean 4.33.1, one process/thread, 3500 MiB heap and sampled RSS,
and a 300-second deadline per command. `run_bound.py` records exact argv,
timestamps, diagnostic hashes, resource observations, and exit codes. It takes
the shared `e1052-runtime/lean-process.lock` before every Lean command.

Sources remain under `lemmas/E1052Session3beb/Row631/`. All generated `.olean`
outputs belong under `e1052-runtime/lemmas/E1052Session3beb/Row631/`, because Lean
selects the first `lemmas` root in `LEAN_PATH` without falling through to later
roots. The initial failed import-only attempt is retained under `logs/`.

`Contracts.lean` independently states the three original theorem types and
prints their axiom dependencies. Final acceptance requires strict compilation
of all modules and contracts, allowed-axiom reports, and a successful
`leanchecker --fresh -v lemmas.E1052Session3beb.Row631.Assembly` replay.

`generated-manifest.json` describes generated candidates, not acceptance.
Only the final `receipt.json`, when present and accepted, establishes completion
of this row. No full H3, root problem, stock upstream verdict, submission, or
merge is asserted by this local row packet.
