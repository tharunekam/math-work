# Independent normal PR 130 CI receipt review

**PASS for normal PR CI; no merge claim.** [Run 46420268812](https://github.com/tharunekam/open-math-agents/actions/runs/46420268812), job `141853328533`, completed successfully for PR 130 at exact proof head `b91192d2a0f46937d7fd362c64c38182b3ade1ad`. All fourteen recorded job steps succeeded, including compilation/axiom auditing and the final accepted-verdict gate.

## Actual source and artifact binding

The actual job checked out synthetic merge `78f65ef49acbc196d5ff91db1b1dcf805d9841cd`. An independent immutable GitHub commit read confirms parents `bc36826e698b4eb23ce8a01abaa1c96b6df24acf` and the proof head above, with exactly one added canonical proof file. Its Git blob is `a53f23b2a8ce70db4646e2fd8c19fbc7a2df86ea`, identical to the independently accepted 8,176-byte source with SHA256 `ab2bb4cb98b9e7388f2230ef9fdb80aa74775e20b1e0a88ad71319b89908991a`.

The once-downloaded artifact `15379090871` is 678 bytes, SHA256 `a521b0c5d052d5f962f88013a75184b985a6ee6d0a681ca366d760a21a0c4814`, matching the API digest. Its exact two entries are `pr.txt` containing `130` and `verdict.json`. The verdict SHA256 is `56cebbbdfacc0108926ebef3d52351f8ba1c502c35c4ae16ddf735071d2fb5c1`.

The verdict accepts exactly `Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H2.R47.H1`, checks `OMA.solution` against the registered target, and records only `propext`, `Classical.choice`, and `Quot.sound`, without `sorryAx`. The logged warning is the harmless unnecessarySeqFocus warning. The actual 33,589-byte decoded job log was hash-checked with its initial UTF-8 BOM preserved.

## Evidence boundaries

The standard normal-CI checker command uses `|| true`; this review therefore does not invent a separately recorded zero exit for that command. The actual accepted verdict and axiom report, together with the successful final `Fail unless accepted` gate, supply the normal-CI outcome. A green badge alone would not be sufficient.

The richer clean-head receipt from run 46409463567 remains a separate, hash-bound input covering exact compiled source/guard bytes, the pinned compiler and nine dependencies, and strict invocation exits. The compact normal PR artifact does not independently expose all those fields, and the earlier receipt is not relabeled as this run.

The owner observed the PR still open at 12:42:15 UTC. No merge or full-parent/problem completion is asserted here. No native execution, duplicate download, branch change or other remote mutation was performed by this reviewer. The exact source is eligible to continue through the existing normal merge process.
