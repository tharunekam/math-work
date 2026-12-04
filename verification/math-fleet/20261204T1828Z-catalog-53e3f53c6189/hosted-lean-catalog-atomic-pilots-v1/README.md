# Individual-step RUP memory and composition pilots

The earlier 32-step combined reduction was stopped by its RSS guard after 15.895726988 seconds at 4,511,428 KiB in run 47415517489. It had no compiler errors, timeout, or cgroup OOM event. Its eight-declaration companion was skipped. The same 6 GiB memory ceiling remains in force.

This packet changes proof construction. Each positive RUP step receives its own kernel reduction proof. A separate theorem combines already proved one-step scans by the accepted generic scan_append theorem. The combined theorem contains no decide call over the whole block.

## Exact proof inventory

Eight inherited source/object pairs and twelve inherited declarations remain labeled reused_verified from accepted run 47405204675.

* CatalogPilotAtomicSingle freshly checks the longest individual hint chain: dense index 73,114, positive-addition offset 16,595, one step with 1,186 hints. This reproduces the scope of the earlier accepted worst-step probe while measuring current memory.
* CatalogPilotAtomicMulti freshly checks each of the 32 steps in the same largest-hint 32-step block that previously exceeded the RSS guard: offsets 12,384 through 12,415, dense indices 68,903 through 68,934, totaling 9,425 hints. The 33rd theorem symbolically composes those 32 proofs into the exact block scan.

There are 34 fresh declarations, 12 inherited declarations, 46 required independent axiom reports, 10 modules, and 33 distinct freshly checked positive additions. No theorem is omitted from the audit. The deterministic unchecked partition of all 19,836 additions into 620 blocks remains in the manifest; it is not claimed as proved.

## Boundaries and measurements

The single-step module has a 90-second cap. The 32-declaration-plus-composition module has a 240-second cap. The compiler phase is capped at 480 seconds with a separate 90-second audit reserve. Modules run sequentially with stock Lean 4.33.1, -j1, pinned Mathlib, network-disabled compilation, 6 GiB container memory, and two CPU quota.

The per-process watchdog still terminates at measured RSS above 4,500,000 KiB. Raw times, RSS, exit status, termination reason, cgroup counters, compiler JSON, sources, objects, and axiom reports are retained. The multi-declaration pilot directly measures whether normalization memory accumulates across separate declarations. Its success would validate only these proofs and this bounded composition.

The inherited artifact is verified byte for byte against the accepted prior manifest and raw receipt. Reused files are never called freshly compiled. Both new modules and the independent audit require fresh successful compiler records.

The receipt always keeps concrete_catalog_refutation_kernel_checked, official_checked, full_root_accepted, publication_ready, and full_scan_enabled false. It reports checked_pilot_distinct_steps=33 only after both modules and the complete independent audit pass. No publication or target-lease disposition follows from this request.

## Running and next step

The workflow triggers on the owned verification branch for this packet or .github/workflows/c3333-catalog-atomic-pilots.yml. It does not start the full trace. The next full-scan source inventory and resource schedule must use these actual measurements, preserve every one of the 19,836 additions, and require a fresh complete final refutation audit.
