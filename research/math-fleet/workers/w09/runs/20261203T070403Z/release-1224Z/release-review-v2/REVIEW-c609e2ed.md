# Independent release review of MO 121687, v3

**The official v3 whole-file run was rejected.** Its receipt records exit code 1 at 12:17:17 UTC on 2026-12-03, after 293.557 seconds across three attempts. The final attempt emitted the verdict “does not compile” with an empty diagnostic log. The checker did not establish the final axiom dependencies of the guarded solution. The receipt identifies the 514,291-byte proof with SHA-256 `c609e2eddac28990619edb45cc2cba6c61668f19c201990f09c0d3cef89b7600`.

Replacing a single 621-byte block in the rejected v2 file with the new 830-byte block reproduces v3 exactly. Both declaration headers match byte for byte. The only changes are in the proof bodies of `aeval_elem` and `mixture_subst`, where four calls to `simp only` explicitly select the list, polynomial map and induction rewrites. All 229 selected module hashes match their source files. Only the `H2Assembly` source hash changed between manifests. The statement prerequisite, root guard, dimension cases, finite certificates and dependency structure are covered by the earlier v2 review. The proof has 9,997 bytes of headroom under the 512 KiB source limit.

The complete replacement block occurs byte for byte in the submitted proof, the updated module and the focused test source. The test imports full Mathlib and `RoundedMixture`, then checks these declarations within `MO121687.Full`. Its Lean 4.33.1 receipt records exit code 0 at 12:11:47 UTC. The log reports exactly `propext`, `Classical.choice` and `Quot.sound` for `mixture_subst`, whose proof uses `aeval_elem`.

| Checked object | SHA-256 |
|---|---|
| Registered statement source | `4c08c8ab522b8853726ea140c928a06a012a1dcef055c7c5ae1b18d490e6a63e` |
| Complete replacement block | `64ad5e11692d24d494dfa33243a972b4fe5e46c2dea2c3eada1a2e2cb3b64c02` |
| Focused test source | `e68461d518e0998768e734ca21f3ce9acf32aef79a8e12a3b015d196e219284c` |
| Focused test log | `f852615262f18da1ba76d174bf501f4ef469a2f9e2e86ba7c6bc59c3b1a53295` |
| Focused test receipt | `06b63bac7877acf6b21ec730526eeef237e479875e85ec4e9943aa890e9ff752` |
| Official run receipt | `f8c88c582b2ad404a7407eb63b523a188f3712b49aa12dbbfcf15a918df10184` |
| Official rejection verdict | `a49a3937a88ed1c1ffe0df60136c1d01b31d989a2a3b65b7ae8aaaa26cd01c5c` |

The recorded host-wide OOM-kill counter was 27 at 12:14:34 UTC. I independently read 28 at 12:18:32 UTC. These observations are consistent with a process being killed for memory pressure during the interval. Identifying that process as this checker would require process-specific evidence. The empty log supplies neither a Lean diagnostic nor a termination signal.
