# Bounded 32-step catalog RUP pilots

The 256-step pilot in run 47412713856 was killed with exit -9 after 46.697433338 seconds. Its recorded peak RSS was 7,672,632 KiB; cgroup counters increased to oom=1 and oom_kill=1. This request preserves the 6 GiB container cap and changes proof granularity. It does not retry the full scan.

## Exact bounded scope

The same hash-pinned archive contains 56,519 initial clauses, 19,836 positive additions, and 1,183,030 hints. The deterministic generator partitions all additions into 620 consecutive blocks of at most 32. That complete partition is recorded in the generated manifest as an unchecked candidate partition.

Two new Lean modules are emitted:

* CatalogPilot32Single: the largest block by hint count, offset 12,384 (dense start 68,903), 32 steps and 9,425 hints.
* CatalogPilot32Multi: the eight largest disjoint blocks, each proved by a separate kernel reduction declaration within one Lean module. Together they cover 256 distinct steps and 56,882 hints. This selection includes the 1,186-hint step.

There are nine fresh declarations and twelve inherited declarations. All 21 must have independently read-back axiom reports drawn only from propext, Classical.choice, and Quot.sound. No native_decide, new axiom, sorry, or trusted external certificate decision is introduced.

## Runtime and memory controls

Only one pilot compiler runs at a time, using stock Lean 4.33.1 with -j1 and a pinned Mathlib dependency graph. The single-block cap is 90 seconds and the multi-declaration cap is 240 seconds. The compiler phase has an absolute 480-second budget with a 90-second independent audit reserve. The hosted execution retains network-disabled Lean compilation, the existing 6 GiB container limit, and two CPU quota.

The watchdog also samples process VmHWM every 0.2 seconds and terminates the process if measured RSS exceeds 4,500,000 KiB. A timeout, RSS termination, missing measurement, compiler error, missing object, missing axiom report, or changed input makes the request fail closed. The full scan is always disabled in this packet.

The receipt records both observed times and peak RSS. Its possible worker count is only a planning observation: two workers require both measured peaks at most 2,200,000 KiB; otherwise it records one. These measurements do not guarantee bounds for future modules. A successful pilot does not accept the full CNF refutation or the physical interpretation.

## Inherited objects

Eight source/object pairs are reused from actual passed run 47405204675 and labeled reused_verified, with no fresh exit-code or elapsed-time claim. The previous 69,577,286-byte artifact archive, all 75 members, exact raw receipt, source hashes, object hashes, previous runtime pins, and axiom reports are verified before reuse. Both new modules and the independent audit are fresh compilations.

Every source, request, runner, generated manifest, compiler log, audit log, raw receipt, and partial failure is uploaded. The source generator is reproducible from the exact archived CNF/LRAT bytes. The receipt keeps official_checked, full_root_accepted, publication_ready, and concrete_catalog_refutation_kernel_checked false even if both pilots pass. No target lease or publication state changes are authorized by this packet.

## Execution

The workflow triggers on the owned verification branch when this packet or .github/workflows/c3333-catalog-rup32-pilots.yml changes. It verifies the inherited artifact, reconstructs the sources, measures the two pilots sequentially, and finalizes a bounded receipt. It never starts the 620-block full scan. The next full-scan schedule must be prepared from actual pilot results and independently reviewed before acceptance.
