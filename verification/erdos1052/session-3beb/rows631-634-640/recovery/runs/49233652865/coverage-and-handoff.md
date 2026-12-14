# Verified native coverage and ownership handoff

Session: **sess-20261214-0600-3beb**. Reviewer: **/root/lean_setup**.

All three owned numeric rows passed the actual bounded native gates in [run 49233652865, attempt 1](https://github.com/tharunekam/math-work/actions/runs/49233652865), at workflow head `b18a369b511ca4966e553b6ccbef0c2e1ffe8569`. The checked proof source is `cb49e161e705c0b09f3469d4926cce9bd39c7740`; the executing checker matches reviewed commit `d4fa0437ddb29c8c6a49edfab53d7f8c3efb1f0a` and SHA256 `121c9281536142c976b8a83e88fb2d5f170d77fbccbf276a4c07e0f5279bed15`.

| Row | Base | Actual stages | Strict compilations | Kernel replays | Sealed objects | Gate elapsed | Peak process-tree RSS |
|---|---:|---:|---:|---:|---:|---:|---:|
|631|9749|55|27|27|27|163.889 s|1699188 KiB|
|634|2833|55|27|27|27|134.706 s|1703828 KiB|
|640|21841|55|27|27|27|177.115 s|1687332 KiB|

Every stage exited 0, all watchdog causes were null, and every native stderr stream was empty. All commands stayed within their 300-second and 3500-MiB RSS limits. The version is Lean 4.33.1 at commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`; the official archive and both binaries matched the pinned SHA256 values.

For each row, I independently reconstructed 226 exported text files from 240 ordered chunks, verified every byte count and SHA256, matched all raw streams and receipts to the 55 stage records, and matched the reconstructed final JSON to the console result. The exact replay targets comprise one fresh PureNumericDefault/Init closure, the two unchanged adapters, all 23 row proof modules, and the explicit contract module. All project imports are covered in dependency order. The 29 bound input copies,27 generated objects, canonical original position/accepted/closed propositions, approved axiom sets, and final source/object identity checks all match the reviewed protocol.

The approved axioms are exactly propext for each position theorem, and propext, Classical.choice, Quot.sound for each accepted and closed theorem. No additional axiom appears in those reports.

## Parent-owned ledger update

The parent can mark rows 631, 634, 640 as PROVED(sess-20261214-0600-3beb), attach this run and the immutable receipt packets, and release those three completed claims. This isolated evidence commit does not edit SWARM_STATE.md or any shared branch. There is no unfinished proof work within these three row claims.

The generated Assembly modules preserve the original theorem names. An aggregate integration should replace the corresponding original row imports under clean ownership, since importing both versions would define the same constants twice. These row completions alone do not establish readiness to publish the complete Erdos1052 theorem.

## Evidence scope

The row640/ packet preserves all 226 exported text files, the complete raw connector-returned job log, metadata, and a file manifest. The parent integrates row 631 and row 634 packets from their assigned agents.

The hosted artifacts include native objects and complete copied inputs. Their ZIP bytes, the native object bytes, and the full SDK inventory were not independently downloaded during this review. GitHub's artifact digests and the runner-reported inventory digest are preserved with that limitation. The SDK inventory is 1204621 bytes with 7496 entries and SHA256 `9ddaccf79b17a34fc3f8a24dd251733685b2e575c75e3ee5f3008635ed3422f7` in all three runs.

The earlier local signal 9 failure remains recorded in last-known-outage.json, with no unsupported causal inference. The recovery establishes successful complete dependency coverage through the reviewed partition; it does not rewrite the earlier execution's history.
