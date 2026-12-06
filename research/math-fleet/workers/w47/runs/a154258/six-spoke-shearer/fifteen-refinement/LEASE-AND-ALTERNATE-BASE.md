# Guarded heartbeat and alternate squared-base test

Operations commit 1793b15a1b881cc607895fa7b13be158a1b2d820 renewed the current generation-four run w47-a154258-20261204 through 2026-12-06T08:15:45Z, using ref compare-and-swap from cb9625564064e7a3935e9e1a7c2a47a16cbff8ad. All 259 other task records and the current checkpoint pointer were preserved; exact new control blob 83d699a23f28e6cabe5432b771c286e1286f464a read back. Legacy registry head 3c7734c28bd5c2782e1285a94de090217e5c1183 remained unchanged and retained W09's released research record.

The alternate t mod 6 choices were independently tested by exact singleton histogram enumeration, coordinatewise domination, and memoized deficit recursion. The even-input squared bases t=0 and t=3 both yield loss vector (1,0,1,0,1,1,1,0); the odd-input bases t=1,2,4,5 all yield (1,0,1,0,0,0,1,0). Thus merely swapping the squared index parity/base while retaining ordinary phases 2,4 does not improve this particular bound. This is a negative result for the sufficient loss method, not a proof that other choices of actual squared digits cannot help. Source and log preserved in the run's raw checkpoint. The seven even 15-support tuples remain open.

Existing raw-recovery and least44/common-pattern jobs remained queued; no new upstream opening or merge was observed. A154258 OPEN.
