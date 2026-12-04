# Complete physical-prefix source design

This is a complete, reviewable source design for the 53,840 original incidence clauses. It is not an accepted Lean proof and it contains no workflow launch. Its source bundle preserves every generated Lean module, with exact bytes and hashes in the accompanying source design.

## Closed proof structure

The fixed interval plan has 215 contiguous leaves covering exactly `[0, 53840)`. Each leaf checks at most 256 actual saved clauses and at most three cover clauses. The three existing pilot modules are copied byte for byte. The remaining 212 leaves have one `decide +kernel` scan theorem each.

Thirty-two assembly modules join the leaves with the already accepted `CatalogRupCore.scan_append` theorem. Each assembly module imports at most eight children; the three levels contain 27, four, and one modules. The complete tree uses 214 symbolic append applications. No assembly module reduces the full input Boolean scan.

The final module exposes:

- `Packing35.CornerPrefixClosureReview.prefix_checked`, a closed scan certificate for all original prefix indices.
- `Packing35.CornerPrefixClosureReview.prefix_physical`, satisfaction of any original prefix clause for a legal packing and an arbitrary valuation agreeing with the physical valuation on every variable below 1442.

The second theorem applies the existing exact-row semantic bridge. A later caller can supply the counter's extended physical valuation using its already established agreement below 1442. There is no input-CNF satisfaction hypothesis.

There are 248 generated modules and 252 theorem reports, including the three pilot modules and their six reports. With the 16 shared dependency modules and 110 dependency reports, the complete closure contains 264 modules and 362 distinct reports. After a successful pilot, 245 generated modules and 246 reports remain new.

## Exact input and physical meaning

`CatalogInput35.lean` stays pinned to SHA256 `e0a2c8e838c5dbe0f8969b43fcfbacda72c4aee4f8b974ab11912599461e3b6f`. Every leaf uses the same `CornerDerivedPrefixReview.rowCheck` over its decoded original row. Candidate witnesses are derived from the actual clause; `fastCheck_sound` remains the only semantic acceptance gate.

The complete plan retains all 289 cover clauses, 48,431 conflict clauses, and 5,120 tile-hole clauses. It retains all five-cell footprints, including the 1,044 distinct tile pairs whose only intersection lies outside the northwest region and their 1,400 saved conflict occurrences. Nothing is projected away to simplify a collision check.

The generator binds the fixed interval plan and the three exact pilot source hashes. The static preflight binds the original input table, clause-derived wrapper, physical-row bridge, source policy, complete theorem inventory, import graph, all leaf endpoints, and every symbolic child span. These checks establish source/data preparation only; actual Lean compilation remains necessary.

## Runtime design and the pending measurement gate

The first two prefix pilots stopped accepted broad imports on process RSS guards before any new proof ran. Their results justify changing the monitor, not proof batch size. The third pilot preserves all proof sources and checks charged cgroup memory under the unchanged 6-GiB container cap. Its ready manifest is `1feb0c402ced208e97ed9fe31bd85531c0fd4200`.

The full runner must remain disabled until all three actual pilot scans pass, their complete artifact has been independently checked, and the charged-memory validation is present. A pilot helper receipt alone is insufficient. The runner design keeps execution serial; neither process RSS nor zero OOM events establish concurrent-worker capacity.

After acceptance, choose a bounded leaf batch from the actual maximum pilot wall time, measured shared-dependency time, charged-memory measurements, and the chosen source/audit budget. Batch size, job count, and full-run duration are deliberately unset here. A 180-second leaf cap is retained. A block failure records its exact source and interval; dependent assembly modules are skipped while independent leaves can continue within the same deadline.

Dependency handling must be explicit. Fresh compilation is the default ready path. Reusing a prior object requires a separately reviewed inventory binding the exact accepted source, toolchain and dependency pins, complete artifact manifest, object bytes/hash, and named axiom reports. This source design grants no binary-reuse permission and does not reinterpret partial packet failure as acceptance.

Each successful leaf or assembly module needs a fresh compiler record or a fully validated reuse record and an explicit permitted-axiom report. The final assembly requires every planned leaf once, exact contiguous coverage, all 362 unique reports, and complete source/log/object integrity. Publication and official-target status remain separate from this helper closure.

## Reproduction

Run `generate_closure.py` with the pinned interval plan, the unchanged pilot `derived` directory, and a fresh output directory. It writes all 248 Lean sources, `source-bundle.json`, and `source-design.json`. Then run `preflight.py` with that generated directory and the v3 pilot packet. No script in this design calls Lean or launches a workflow.

The immutable source bundle is the durable complete deliverable. The per-module Git blob identifiers in the design are computed content digests; this preparation does not create Git trees or refs. Full execution and proof acceptance remain false.
