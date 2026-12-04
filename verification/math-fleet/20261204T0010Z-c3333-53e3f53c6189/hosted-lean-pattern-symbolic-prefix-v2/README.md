# L8 symbolic lookup diagnostic: explicit argument repair

This preparation requests the exact **3 modules / 68 reports**: Geometry35 (23), PhysicalSymmetry35Review (37), and the uncompiled PatternPrefixLReview (8). L is a diagnostic prefix only. The full 26-report Pattern module and the full 191-report bridge request remain separate and unaccepted; these renamed diagnostic reports provide zero additional full-proof credit.

## Actual K failure

Actual symbolic-prefix V1 run 47293756565 at `53c51c86e3cf6b346d09964cd205bb10044e0074` failed. K exited 1 after 33.227800108 seconds under its unchanged 180-second cap. The single compiler error at K line 842, column 38 reports failure to infer `GetElem? Nat Nat` for the underspecified `getElem!_pos _ _ hi` application. Both recorded memory snapshots are zero; no timeout or JSON parse error was recorded. The two dependencies and their 60 allowed reports passed the partial audit, but the whole 3/68 request remained false. The exact 22,322-byte receipt and complete text artifact-integrity report are included; no ZIP is copied.

## Exact reviewed repair and source cut

Full candidate Pattern V7 expands only that call to `getElem!_pos (Array.ofFn f) j.val hi`, adding 17 bytes at full-source line 834. Every other byte remains identical to candidate V6, including all 26 statements, reports, data, definitions, imports and source options. Independent source review found no concrete blocker; the new candidate is uncompiled and no performance improvement is claimed.

L is the exact first 24,661 bytes of candidate V7 through line 875 and `#check transposeIndex_no_fixed`. It changes the namespace to `Packing35.PatternPrefixLReview`, prepends the ordinary diagnostic comment, and appends the eight original reports and matching namespace closure. Compared with K, only the candidate label V6→V7, namespace K→L and the reviewed explicit-argument call change. All eight retained statements and progress markers are unchanged. The full candidate sources under `reference/` are provenance and are excluded from compiler/audit imports.

Earlier J success covers only its four-statement prefix. The separately recorded full bridge V7 failure concerned source candidate V5 and a heartbeat error plus eventual timeout; it is historical evidence, not acceptance of the new full source candidate V7. Both earlier receipts/integrity reports remain byte-exact in this packet.

## Unchanged bounds and acceptance

Geometry retains 480 seconds, PhysicalSymmetry 300 and L 180. The global compile window remains 1500 seconds, with 1320 for source compilation and 180 reserved for the audit. The container remains 6g memory/two CPUs, offline, with read-only inputs, unchanged command/source options, cgroup diagnostics, strict allowed axioms and failure-preserving finalizer. Only Geometry is authenticated from the original worker checkout.

The driver changes only module inventory, packet revision/label and descriptive scope. All scheduling and acceptance predicates remain unchanged. Every exact source must compile and every one of the 68 distinct reports must be present with only `propext`, `Classical.choice` and `Quot.sound`; a partial audit cannot pass.

The owned `.github/workflows/c3333-pattern-prefix.yml` retains its name, concurrency group and finalizer, with nine exact paths under this new V2 prefix. Earlier K, full candidates and hosted packets remain immutable. This preparation performs no Lean, network, Git, source-author checker, old control, solver or hosted launch. Root owns publication and actual result recovery. No full 191 retry is requested before the bounded prefix succeeds.
