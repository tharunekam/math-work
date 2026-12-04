# Lean thread creation and phase evidence

All three receipts below report Lean 4.33.1, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, and compiler SHA-256 `e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550`.

| Run | Command and resource evidence | Result |
| --- | --- | --- |
| 47311743955, serial combined proof | Docker `--pids-limit 512 --memory 6g`, `lake env stdbuf -oL -eL lean -j1 --json /probe/probe.lean`, canonical import. The source has one `#print axioms`, after the final theorem. | Exit 134 at 219.710 s, wrapper timeout false. Stderr contains a C++ termination report for `failed to create thread`. Stdout contains zero bytes. |
| 47307243733, with281 branch | Same executable, Docker flags and Lean command. Mathlib-only source and 72 `#print axioms` commands. | Exit 0 at 1243.190 s with kernel axiom reports. |
| 47307452527, accepted full theorem | `bash tools/check.sh ... verdict.json`, no per-check resource scope in this wrapper. The accepted source has SHA-256 `9eb627e33acc125024c18639a52ff51dd33b12580da5184e41dcfdf58e4075c4`. | Official `accepted`, actual axiom set `propext`, `Classical.choice`, `Quot.sound` and exit 0 in 1802.309 s for the whole checker. |

Production-style run 47312552786 used the fresh canonical source, checker and a confirmed systemd scope with 6 GiB memory and zero swap. Its outer invocation exited by signal 15 at 605.184 s, with `timed_out=false`, empty standard streams and no verdict. The canonical checker captures the staging, prerequisite build and proof compiler output. Its stage limits are 60 s, 1200 s and 1800 s respectively. The wrapper's timeout was 3150 s. These records do not identify the last active stage or the origin of SIGTERM.

## What the thread diagnostic establishes

On Linux, `src/runtime/thread.cpp:139–140` issues that exception directly on a nonzero `pthread_create` result. Its diagnostic omits the returned error number. The runtime increases its standard-worker budget when a pool worker waits on an unfinished task, spawning a new worker if none is idle. It also handles dedicated-priority tasks separately. The frontend enables asynchronous declaration elaboration by default. These behaviors explain how a `-j1` process can have multiple native threads. The receipts contain no peak thread count, PID cgroup event, memory event or failing error number. The role of PID limits, per-user or system limits, virtual or resident memory, and waiting theorem bodies remains unmeasured. See `src/runtime/object.cpp:791–806,1029–1046` and `src/Lean/Elab/Frontend.lean:289–292` at the compiler commit above.

## One isolated source change

`make_sync_nodes.py` emits the same proof with each of the 579 generated private `haN` and `hbN` forest node helpers written as a `private def`. It preserves their proof bodies and proposition types. The final `OMA.solution` remains a theorem. The proposed source is 521,536 bytes with SHA-256 `306ac29fcc17fefd63c8b83b0a807ff1d6b4d152b58b602373f0b41675393735`. It requires independent lint and kernel validation.

The pinned singleton theorem rule starts an asynchronous body task. The private definitions use the synchronous body elaborator. `decide +kernel` checks a new auxiliary proof synchronously through `mkAuxLemma`. A cache hit may return an existing proof. The kernel add operation obtains the checked predecessor environment through `env.checked.get`. Lower-level checking of an ordinary declaration and linter work can still run asynchronously. A multi-member `mutual` uses synchronous body elaboration too. A singleton mutual block and a declaration that merely references another theorem's type do not give this guarantee. See `src/Lean/Elab/MutualDef.lean:1236–1244`, `src/Lean/Elab/Tactic/Decide.lean:104–118`, `src/Lean/AddDecl.lean:155–176`, `src/library/elab_environment.cpp:22–24`, `src/Lean/Environment.lean:649–650`.

## Future sampling under the same limits

Assign a unique name to the existing transient scope (`--unit=w20-RUN-ATTEMPT.scope`). Start `observe_scope.py UNIT WRAPPER_PID OUT_JSONL` immediately after starting the checker, from the runner process outside the scope. The sidecar reads cgroup v2 and `/proc` every two seconds, flushes every sample and emits only the phase category and resource measurements for scope members. A missing scope or missing kernel counter has no numeric interpretation. Retain the sidecar output in the existing evidence archive even after a checker failure. For runner termination, a once-per-minute aggregate in the live job log can preserve the last phase when an artifact upload cannot run.

Compare `memory.events` and `pids.events` with their starting values. An increment in `oom_kill` records an OOM-killed process belonging to the measured group. An increment in `max` in `pids.events` supports a hit on a PID controller limit. Neither event alone identifies which userspace call failed. `Threads`, `VmSize`, `VmRSS` and cgroup counters distinguish native thread growth, virtual reservations and resident use. For an unexplained outer SIGTERM, collect the runner cancellation/signal record and a bounded journal window for the named unit. These measurements require no modification to Lean, the verifier, or the configured limits.
