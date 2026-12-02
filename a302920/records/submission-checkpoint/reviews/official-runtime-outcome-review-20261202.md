# OEIS A302920 official runtime checkpoint

The unmodified checker has issued no proof-level acceptance or rejection of the 524,250-byte canonical candidate. The independent private literal check is a separate result. This record contains fingerprints and observed outcomes only.

| Attempt | Outcome | Evidence |
| --- | --- | --- |
| v1, earlier 523,775-byte candidate | Official JSON verdict `fault` at canonical target setup | Lake reported Lean exit 137 while building the imported statement. The checker exited 2 before processing that submission. |
| v2, frozen 524,250-byte candidate | Canonical target build completed. Submission checking started and the supervisor stopped the session. | Checker shell exited −15 after 1,542.247 s at 12:32:16 UTC. Wrapper status was `resource_stopped` with reason `system_oom_activity`. The checker log was empty and the verdict file was absent. |
| v3, same frozen candidate | Preflight blocked before checker launch | At 12:51:13 UTC the first sample had 4,472,032 KiB available against a 5,242,880 KiB entry threshold. The runner returned through its code-75 preflight branch, recorded one sample and no signals. No checker log or verdict file was created. |

The v2 candidate SHA256 was `99a5085118bc3e229d6dca3e2f1c99dbcbfa5ac06aba5e91050ac953cb53b16f` before and after execution. The checker snapshot was `03c3b16251a744b680ab72f0d9fbc6b77efbd45b`. The staged data included the recorded older `extra2.json` snapshot from `100bea26`. The pinned toolchain was Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, formal-conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`.

The original 942-byte canonical statement had Git blob `685f8f8012e3f9b55f2d3a9107300d225013c768`. At 12:13:01 UTC Lake wrote its target trace with `synthetic: false`, the original source and Lean version, transitive Mathlib imports, and outputs for that statement. The trace records the original statement's placeholder warning. Completing this build establishes availability of the statement module for the submission phase.

At 12:32:14.396 UTC v2 measured 1,503,144 KiB anonymous memory across its own session. At 12:32:15.924 UTC, before the supervisor's stop, this fell to 73,712 KiB. Its Lean process still had a process name but no recorded memory fields. The system-wide OOM-kill count rose from 252 to 254, and host available memory rose from 1,546,876 to 2,969,472 KiB. These observations are consistent with loss of the proof process during the OOM event. The victim's identity and the proof child's exit status were not recorded.

The v2 cleanup receipt at 12:35:08 UTC records removal of the matching 524,409-byte generated `OMASubmission_5.lean` with SHA256 `a42ff62e0d67f3bf79ede696fde9ac0e944200771a865119e248d59fd668c21f`. Its path was absent at checkpoint review. The v2 supervisor and checker session had terminated, and v3 recorded `checker_launched=false`. A nonblocking exclusive acquisition of the existing `lean-runtime/runtime.lock` succeeded and was immediately released at 12:57:54.805 UTC. This confirms the lock was free at that instant. No Lean or Lake process was visible in the reviewing process namespace. Process visibility across other namespaces is limited.

## Receipt and build fingerprints

Paths prefixed with `v1` are relative to `a302920-final/official-verification-v1`. The prefixes `v2` and `v3` designate `/tmp/oma-a302920-official-v2-03c3` and `/tmp/oma-a302920-official-v3-03c3`. Lake target files belong to module `OMAStatements.S_oeis_a302920` within the pinned formal-conjectures checkout. These are SHA256 digests.

| Item | Bytes | SHA256 |
| --- | ---: | --- |
| v1/status.json | 4,423 | `1014a1ce44b443971c0054706ffc88d5434a0cf89421bd5d563d32f90d58c413` |
| v1/verdict.json | 2,391 | `1e1f2cb2a8d8872a6d1d20583d1c89f6b74800aceac03150201a39e877d0aa55` |
| v2/verification/status.json | 5,906 | `dc33c27bae0c2e0405bb74d393967ec73ed65378879cfa1b6c9e4e3dc575a432` |
| v2/verification/samples.jsonl | 260,878 | `b914265863ff5c89db459cc3ae7b48bdeaa05ce7f5cdd095e90d528a7db345f9` |
| v2/verification/checker.log | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| v2/verification/owned-scratch-cleanup.json | 375 | `63bb138d19d6971b461fb86e71b018064545cfd73b5b899451f924bdd79edb8a` |
| v3/run_check.py | 20,517 | `ba7577f6d9d3d19b92c812a3f4844a421ddd8997894807f8e31bbce66884d570` |
| v3/verification/status.json | 3,720 | `dfe0ddc8eac3faf9ff3905a3f655b509beab9406994bec3bf8960598ef83e0c1` |
| v3/verification/preflight.jsonl | 159 | `0c92317218ed06a6cbbd53efea5fb2dce6acb2fa85112082afb0feb2f74fc206` |
| Original canonical statement | 942 | `128aa25d98edbd3915d73e97d9f1c13aa9f7f27c8ca3c0c9ff5bc61702494229` |
| Lake target .olean | 13,624 | `165bba6c1121518dabd0aab7024d6812939ef4daded56329bb09ae76e3bc73f3` |
| Lake target .ilean | 601 | `04332693d6e64f806df35bc231bc23175e2d3c05ecb7ba09bfb51767739a38e9` |
| Lake target .trace | 3,484 | `298a632241578edd8d518105266f62813d2bf40c64da5c1d7ab1f6d2335b4b6c` |
| Lake target .c | 1,315 | `4ec5794291bb58b537b7ac441e62b5cdc269c50d7899631c349daf6392ee3c7b` |
| Lake target .setup.json | 7,520,033 | `2226170eb9d2b202080fa18ea6a2baea61d83c0d629ecf25b7f0e3c99bf561b5` |
