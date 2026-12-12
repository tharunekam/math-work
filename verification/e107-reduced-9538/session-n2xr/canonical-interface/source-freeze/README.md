# E107 canonical interface: one tactic repair, full gates pending

This source-only checkpoint freezes three owned modular copies of the existing canonical-interface prototype. It does not launch a check, publish a reduction or proof, establish the complete 990-case packet, or solve the registered parent H2.

Session `sess-20261211-2304-n2xr` owns only `e107_canonical_interface_no_goals_repair_n2xr` and `e107_canonical_interface_exact_stock_verification_n2xr`, claimed at `d5634281e109681bac2c341ca4b1e37b86064e0e`. The prior l8f5 ownership was stale on the shared branch: claim 01:55:12 UTC, ledger renewal 02:19:34 UTC, latest shared commit 02:32:44 UTC. The fresh claim at 03:37:09 UTC preserves the separately owned 52-file / 990-case packet, every original peer source, and all proof and certificate attribution.

## Exact source change

Owned sources are `lemmas/E107CanonicalN2xr/Root.lean`, `Child.lean` and `Leaf.lean`. The original full bytes remain under the adjacent `original/` directory. All three original Git identities match the original request and original failed-run source snapshots.

Only root line 2817 changes:

```lean
-- Original
(simp_all [Row.lits, Satisfied, Atom.value]; grind)
-- Owned candidate
(simp_all [Row.lits, Satisfied, Atom.value]; all_goals grind)
```

This inserts ten bytes, `all_goals `, so `grind` is applied only to remaining goals. Reversing this exact insertion recovers every original root byte. Child and leaf are byte-identical to their originals. Imports, all declarations and theorem signatures, the original certificate tables, every other proof line and all credits are unchanged.

| Source | Candidate bytes | Candidate Git blob |
| --- | --- | --- |
| Root | 330552 | `66aa13f11663587681fd3c25617f647523512aea` |
| Child | 98762 | `2bfbe76496c645ad6b5f33191d0770516944891b` |
| Leaf | 2862 | `076297824632374a679ecee50391e5d28d252c3c` |

Root SHA256 is `b3f11c1beb3f2f7b0fd15175474352308709280d3eb08fa1e9f16cbda751ec4b`. The source audit and manifest record all original/candidate SHA256 hashes, sizes, Git blobs and exact upstream target paths. The unified diff contains only this one tactic line. Zero textual `sorry`/`admit` or axiom declarations are present, but that fact is not a Lean acceptance.

## Original concrete failure

The original worker `c5ebfd9ef12852631f1f28a64358ab20240c2762` ran [48918473359](https://github.com/tharunekam/math-work/actions/runs/48918473359), job `150451383835`. Its root stock command exited 1 after 365.676 seconds. The original verdict is **rejected**, with three `No goals to be solved` errors at source 2817:84 and a resulting `sorryAx` report. The guard's success message does not override that rejected result.

Original artifact `16592811707` is 18902577 bytes, SHA256 `bf8793cdf0154da62cb09d49d647970a549873349fa8c4a4b7e5724e36059dba`. The downloaded ZIP was verified against that digest and handled in memory. It was not saved or expanded wholesale on the constrained disk. The compact selected original members, full run/job metadata, raw job log, original request and complete archive member inventory are retained under `failure-48918473359/`. Full source snapshots from the ZIP match all three immutable original source identities. This authenticates the concrete failure; it does not claim every original archive member has a separate content hash audit or any successful later gate.

## Exact mathematical scope and required next gate

The root remains a four-hypothesis reduction: refutations for indices 0–255, 256–511, 512–767 and 768–989 are still explicit premises. The child divides the first range into case 21 and its complement; the prototype leaf covers that one case. `all_990_canonical_leaves_proved` remains false.

Root owns the separate harness adaptation. This source-freeze work edits no gate, workflow, runtime setting, timeout or original request. Before a launch, root and independent review must approve the source packet and preserve the original sequential root/child/leaf stock checks, four strict compiler/native-kernel pairs, three public type examples, seven named axiom reports and all source/runtime/object checks. A genuinely accepted result must eliminate the failed tactic state and `sorryAx`; none is assumed here.

Direct current prerequisite fetches encountered HTTP 429. The pinned canonical path-history query identifies the tested blob `d059dd3b395b1106ce8620566f0614a5247c4f27`, but that is not represented as a fresh complete-byte read. Exact staging must still verify the prerequisite. The bounded selection evidence records four absent exact canonical paths, four empty live signed queues, and 52 searched open PRs with 178 complete filenames and no exact match. Those observations do not authorize publication or exclude every possible unindexed filing.

After the bounded interface passes every required gate, assess and complete the existing 52-file / 990-case packet under explicit ownership. Do not treat this three-file prototype as the finished E107 proof.
