# Native shard ownership and stopping rules

This job covers exactly order 49 and L=44 of A085807. Number the complete graph survivors in their deterministic original order, beginning with zero. Every newly certified global auxiliary support is tested against the actual sparse band assignment in this stream. A crossing score removes that word. All remaining words are assigned by the rank among surviving words modulo the selected shard count. Thus the shards are disjoint and exhaust the unpriced terminal words.

The prepare command regenerates the complete original inputs by default, reads the original signed permutation graph, and checks the actual 11 standard and 113 projected supporting planes before enumerating it. Each additional projected support comes from a real n=49 reference permutation and a freshly calculated admissible column partition; its source energy has no role in the proof. The comparison uses an exact integer threshold derived from L*10^9/(256*n²). Every integer path cost fits in an IEEE exact integer, checked before scoring.

A shard closes ordinarily when its exact pending list becomes empty. Exceeding a requested batch budget or finding a word without a crossing tested support produces a partial receipt, with the residual indices preserved. Each atomic shard state stores the original shard digest, sorted original pending indices, selected support/partition coordinates and minimum score in every successful batch. Recovery verifies the prior transitions against the current input before continuing. The check-all command rebuilds the graph stream and checks every complete shard from its original complete word list, including empty shards. It rejects incomplete records and altered hashes. The original order-49 question outside this one energy is unaffected by this job.

## Normal commands

Use Node.js with this whole directory checked out at a single revision.

```sh
node run.js prepare WORK 64 64
node run.js shard WORK 0
node run.js check-shard WORK 0
node run.js check-all WORK
```

The second and third commands shown for shard 0 apply to every integer from 0 through 63. A separate executor can consume the common manifest, its own word file, and the same source directory. Collect all 64 final receipts alongside the original prepared inputs before running the fourth command. An optional nonnegative fourth argument after `shard WORK INDEX` limits batches per invocation. Every batch tries up to 12 supporting planes, so a budget can safely stop between two complete layers. A budget exit and an uncovered self tangent both return exit code 2. The former can resume using the same command and directory. The latter records the first unresolved graph word and needs a stronger admissible support to establish that word's inequality.
