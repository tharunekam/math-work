# Full Lean bridge V8

This request recompiles 12 research modules and audits 191 declarations, including all 26 in `Packing35.PatternNormalizationReview`. The full candidate is prepared and awaits a hosted run. The original theorem inventory includes 53 dependency declarations, 136 later bridge declarations and two Pattern helpers. Catalog membership remains a hypothesis of physical pattern normalization. The official target and full root remain open.

## Evidence for this run

The previous full request, run 47287306446, compiled the eleven retained modules and audited their 165 declarations. Its Pattern source reached the 20,000,000-heartbeat limit during weak-head normalization in `transposeRaw_parity`. Three later declarations referred to that missing theorem. The module reached its 900-second wall limit with unchanged zero memory counters. Its raw receipt and complete artifact-integrity record are in `reference/failed-full-v7-*`.

The full candidate in this packet changes the proof body of `transposeRaw_parity`. It first proves array lookup with symbolic parameters, then supplies the array and index explicitly to `getElem!_pos`. The other proof bodies, 26 theorem statements and declarations, literal tables, imports, options and progress markers are byte-identical to the previous full source. The combined change is in `review/pattern-source-changes.diff`.

Run 47296906916 compiled Geometry35, PhysicalSymmetry35Review and the eight-declaration L prefix. It audited all 68 declarations, and all 23 receipt recovery checks passed. The L module took 26.223 seconds under its 180-second cap. Its memory counters stayed at zero. The complete raw L receipt, recovery, identity, artifact-integrity record and source construction are in `reference/`. The L prefix uses a separate namespace. Its eight reports contribute zero declarations to the full inventory. The full run checks every original-namespace declaration, including the 18 beyond the L boundary.

## Execution and acceptance

The full request preserves the original three worker-source checks, pinned Lean 4.33.1 toolchain and pinned dependency tree. The compiler has 1,320 seconds for source modules, with a 900-second Pattern cap and a separate 180-second audit reserve. Its offline container has 6 GiB of memory and two CPUs. The same owned workflow has 18 exact trigger paths.

Acceptance requires all 12 exact source hashes to compile, a successful complete audit, and 191 distinct reports using only `propext`, `Classical.choice` and `Quot.sound`. The scheduler preserves independent diagnostics after a failure. A partial audit yields a false full-helper receipt. A successful helper receipt would establish these conditional research results within the stated hypotheses.

The offline check is `python -B hosted-lean-bridges-v8/review/static_check.py --check-manifest` from the shared workspace. It checks the new packet against its frozen inputs and the recovered evidence. The Lean sources and historical controls were not executed during preparation.
