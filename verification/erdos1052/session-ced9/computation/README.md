# Finite H3 evaluation improvements

Session `sess-20261211-2240-ced9`. These are independently kernel-checked evaluator lemmas and a pilot on the previously proved ordinary row 11621. They do not close the remaining 783 ordinary or 72 six-hole rows and do not establish the registered H3 or an official stock-checker acceptance.

## Exact checked power cache

`BaseThreeCache.lean` implements a finite perfect-hash cache for the inherited single-base-three modular test. Every occupied key is authenticated by the Lean kernel. A cache hit checks the exact queried key before returning its stored Boolean; every miss evaluates the original modular test. The proved `filter_eq` and `test_eq` preserve the original Boolean test exactly.

The diagnostic 173-entry bank covers all 1,203 expensive base-three calls in row 11621, occupies 2,948 source bytes and checks in 0.419 seconds. The inherited row compiled in 8.004 seconds; the cached row compiled in 6.213 seconds on this host. These are illustrative wall times, not a controlled whole-table performance guarantee. The single-row bank is a benchmark input and is not proposed as 855 separate source additions.

## Worklist evaluator

`Worklist.lean` replaces the recursive child continuations with a pending list of `(depth, optional state)` pairs. Each step uses the unchanged original `WitegPricesRun.action`. A successful expansion prepends every original child with its own depth decreased by one. An absent child or exhausted depth rejects. Empty pending work succeeds only with exhausted certificate code.

`scan_sound` proves by induction on evaluator fuel that every pending original search has zero unresolved states. `sound` uses the original checked configuration, terminal-table bound and action soundness. `single` returns exactly the original `searchMode w 53 mode` closure. The fuel formula affects only which certificates succeed; no fuel-completeness premise is used to prove soundness. The independent review confirms that all children and their depths are retained.

The original row 11621 certificate passes the worklist evaluator in 5.482 seconds. Its semantic conclusion is unchanged. `WorklistCache.lean` composes the worklist with the checked power cache and also preserves the original semantic conclusion; the combined pilot took 6.701 seconds, so no additive speedup is claimed. The independent `leanchecker` replays and source-copy authentication are in `../strategy/worklist-kernel-review.json`, `../strategy/worklist-cache-kernel-review.json`, and `../strategy/worklist-owned-source-match.json`.

All named declarations in these successful modules depend only on `propext`, `Classical.choice`, and `Quot.sound` (some use a strict subset). The exact compiler is Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.

## Bounded unsuccessful experiments

- Replacing the original kernel decision with `rfl` compiled but was slower: 11.908 seconds and approximately 1.59 GiB peak resident memory.
- Default `cbv` failed while generating the equation theorem for the inherited `makeConfig`; the diagnostic's error-recovery axioms are rejected and no theorem from that run is counted.
- Two attempts to stage a fully quoted configuration and packet each exceeded a 90-second bound. Their source experiments are preserved under `unverified-staging/`; they are not verified lemmas.
- A full-table `#eval` trace was interrupted with exit 130 after its output remained buffered. It supplies no evaluation result or coverage claim. A smaller streaming native trace is a separate numerical diagnostic.

## Reproduction

Recover the unchanged `PureNumericDefault.lean` and `.olean` from the authenticated historical two-cell archive at `verification/erdos1052/session-e6b4/h3/split-48455811204/two-cells/`. Its receipt binds all six source files and five object files; the archive was authenticated before these experiments. In an isolated directory containing the recovered object and this packet's source files, run the commands in the individual receipt JSON files with that directory on `LEAN_PATH`. Compile `BaseThreeCache`, `bank11621`, `Worklist`, and `WorklistCache` before their respective pilot modules. Independently run `leanchecker -v <module>` for each new compiled module.

Credit: original witeg4 search and source mathematics, d425 numeric verifier and certificate data, 53e6 bridge repairs, 58f9 registered assembly, e6b4's original exact row 11621 acceptance, and all contributors credited in the inherited source. This session's new work is the generic checked base-three cache and worklist soundness proof; it does not reattribute the original row certificate.
