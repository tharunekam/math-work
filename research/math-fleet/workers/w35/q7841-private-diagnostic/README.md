# q7841 diagnostics with measured private-memory limits

This separate packet checks the frozen Node51BatchedV2 and S01_fast slices, in that order, against the same pinned checker, Formal Conjectures, Lean and Mathlib inputs. It does not check or claim the complete q7841 theorem or the finite H1 target.

## Concrete reason for this revision

Run47430877383 successfully hydrated the five exact canonical Git objects, and all three original staging commands completed in under one second. Each candidate compiler was then stopped after roughly one second by the3GiB totalRSS gate. Its process RSS included large imported, file-backed mappings: at the stop the host still had over14GB available and the enclosing cgroup reported under0.5GiB anonymous memory. All original ZIPs and checksum-verified receipts remain archived.

The revised instrumentation measures anonymous/shared process memory and swap against the same3GiB allocation budget while retaining totalRSS/fileRSS as evidence. Missing measurement data for a live owned process must fail closed. Lean-M2048/-j1, the300-second candidate deadline,0.2-second sampling, host-available-memory threshold and finite-cgroup pressure guards stay in place. Exact final accounting and its controls are recorded in telemetry.py and its regression receipt. No compiler trust setting or proof obligation changes.

## Preserved verification

The shared helper_verify.py and verify.py engines are byte-identical to the previously reviewed pins. The sources, all15 fixed full-type guards, original canonical staging/ancestor commands and their deadlines, and exact Git-object-only warmup are unchanged. Every declaration in each selected source receives its exact full signature guard and positioned axiom audit. Runtime configuration cleanup restores only the exact generated lakefile recorded by that stage; it does not erase a lock or reset an unrelated change.

The workflow uploads warmup evidence before setup, then uploads the batched-node receipt before starting S01. S01 remains eligible after an attempted but bounded batched failure if its evidence upload succeeded. A later full BatchedV2 run is eligible only after both actual slice compilations and audits report SLICE_CHECKED. All official-check, full-q7841 and target-complete flags remain false here.

The new workflow reads only the immutable triggering commit and has contents:read permissions. Its push paths include executable packet inputs, source identities and the unchanged shared engine; adding an independent review document alone does not trigger another run. Parent publishes and launches after independent review.
