# Bounded Mathlib import-readiness diagnosis

**Outcome: the silent timeout is an import-time I/O bottleneck, not evidence of proof rejection.** The single allowed import-only probe did not reach its post-import command within 28 seconds. It continued mapping modules and paging data in throughout the observed interval. Low available memory plausibly amplifies the I/O, but this bounded test does not isolate cold-cache cost from memory-pressure-driven rereads or other storage effects. No cache repair or rebuild is justified by the evidence collected.

## Scope and exact runtime

The only compilation probe was this new, two-line diagnostic file:

```lean
import Mathlib.Data.Rat.Defs
#check Rat
```

No original proof, official PR, research `Definitions.lean`, or already-passed core audit was recompiled. There were no builds, downloads, network/GitHub operations, ptrace/strace operations, or changes to the shared compiler, package cache, or checkouts. All diagnostic outputs are under this report's directory in `/dev/shm`.

| Component | Observed identity |
| --- | --- |
| Compiler | `Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)` |
| Runtime root | `/workspace/scratch/5785793eef56/lean-runtime` |
| formal-conjectures HEAD | `9097e2f90e66d2f6244209cb1c07f7120d17ec53` |
| Mathlib HEAD | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Toolchain files and manifests | Both specify Lean 4.33.1; the formal-conjectures manifest pins the observed Mathlib revision. |
| Import search path | Existing package `*/.lake/build/lib/lean` directories, in the same order as the audit runner; exact paths recorded in `import-probe.json`. |

The probe held nonblocking **shared locks** on the warm runtime's `runtime.lock` and the original research root's `verification.lock`. Dependencies were mounted read-only with bubblewrap. It used `LEAN_NUM_THREADS=2`, matching the stalled audit runner. It requested no `.olean`, `.ilean`, native-code, or build output.

## Measured result

Started `2026-12-02T11:04:17.715465+00:00`; stopped `2026-12-02T11:04:45.767205+00:00`. The budget was 28 seconds; measured duration was **28.048 seconds**. The diagnostic deliberately killed its own process group at the deadline, giving child exit **-9**. That signal is from the diagnostic's timeout handling, not an observed OOM kill or a Lean rejection. Both stdout and stderr were empty; `#check Rat` had not been reached.

| Elapsed seconds | Mapped `.olean` artifacts | Mapped IR files | Process disk-read bytes | Lean RSS |
| --- | --- | --- | --- | --- |
| 0.51 | 420 | 140 | 2,191,360 | 118000 kB |
| 2.03 | 1,455 | 484 | 8,876,032 | 177504 kB |
| 5.06 | 3,636 | 1,212 | 287,891,456 | 204180 kB |
| 10.17 | 5,805 | 1,935 | 905,203,712 | 233608 kB |
| 20.43 | 5,805 | 1,935 | 3,422,220,288 | 444528 kB |
| 27.22 | 5,805 | 1,935 | 5,227,065,344 | 468780 kB |

At the last sample, the process had read **5,227,065,344 bytes** (about 5.23 GB), used **4.25 CPU seconds**, and written **0 disk bytes**. Its peak virtual address space was `6241292 kB` and RSS was `468780 kB`. The main thread waited on a futex while worker activity and disk-read counters continued; the main thread's wait channel alone does not establish deadlock.

The 5,805 mapped `.olean` artifacts are consistent with public/private/server triples, alongside 1,935 mapped IR files. A separate read-only walk of existing `.ilean` metadata found **1,780 modules** in the declared transitive closure, with **1,655,078,600 bytes** (about 1.54 GiB) of `.olean`, private/server, and IR artifacts. This metadata closure is not asserted to equal every module mapped internally by the compiler. It had **no missing listed artifact** and **no public `.olean` compiler-header mismatch**: all inspected headers named the exact Lean version and commit above. Headers and existence checks do not prove complete cache integrity.

The environment initially reported only `1817504 kB` available memory and no swap. `/workspace` had roughly 59 MB free. These facts make resource pressure relevant, but the probe wrote no files there: disk fullness itself was not demonstrated to be the immediate blocker. Increasing mmap-backed reads while ordinary read-call counters stayed fixed is consistent with paging through imported artifacts. The bounded evidence cannot assign the full slowdown to one storage or memory mechanism.

## Safe minimal next step for the owner

Keep the existing pinned compiler and cache. Preserve the already-passed core-only audit results. When the owner can make more memory available by finishing or checkpointing its own memory-heavy work, run **one serialized Mathlib verification** in the normal isolated workflow, with the existing lock discipline and the standard checking budget. Record its exact source hash, result, and axiom output. Tiny logs can remain in `/dev/shm`; moving large caches there would consume additional RAM and is not a demonstrated remedy.

Do not infer a mathematical error from the previous empty 90-second logs, repeat overlapping imports, delete shared caches, or launch a second runtime/cache download. A resource-headroom retry is a minimal, evidence-based next step, **not a tested guarantee of recovery**. If it still fails, retain import-progress measurements and isolate storage versus memory pressure in a separately scoped diagnostic.

For future bounded diagnostic runners, terminate the whole process group they create on timeout, as this probe does. The earlier runner wraps Lean in `flock` and bubblewrap; killing only the outer subprocess can leave descendants alive. No such surviving process was established here, and process visibility may be limited to the inspection namespace, so this is runner hygiene rather than an asserted cause of the observed slowdown.

## Artifacts and limits

`import-probe.json` contains the exact command, pins, cache fingerprints, timestamped memory/process/I/O observations, and timeout result. `import-closure.json` records the metadata traversal and artifact inventory. `probe_runtime.py` and `ImportOnly.lean` preserve the diagnostic; the two output logs are empty by observation. No second probe was run. This result is neither a kernel verdict on the eventual full theorem nor an official checker result.
