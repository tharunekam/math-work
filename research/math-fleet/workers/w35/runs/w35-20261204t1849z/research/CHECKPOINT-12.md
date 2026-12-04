# Checkpoint 12 — launch three exact diagnostics with canonical Git objects preloaded

Exact target remains IN_PROGRESS with one sorry and nine verified exclusions. This commit launches diagnostics; it does not claim q7841 or full-target acceptance.

The new independently reviewed cache warmup verifies all five ancestor paths against checker commit63f27075cfded77d0dadcdac59b3e8782c48f667, archive/entry hashes, then writes only byte-identical Git objects and reads them back. All transports are disabled during warmup. It rejects existing index locks, including dangling symlinks, and compares worktree/index/non-object Git metadata before and after.
The canonical staging/checker commands, their deadlines, pinned Lean/Mathlib and source statements are unchanged. This removes the observed lazy HTTP fetch from the original60-second staging window.

The three independently guarded stages run in this order, uploading each receipt before the next:
- V51_fast:10 declarations, source194196e30f89ac5c38d4e710f3365dd590a574abf04471552f1ed4e711ee9178.
- V51_batched:11 declarations from BatchedV2, source6d19050e8a801ba97d42efd54965853396c615d6acf40556ad4dbcd11049cee5.
- S01_fast:13 declarations, sourcedaf7c5cf8e88c130fbfbceca1bef11284ddc0de6fc5ea7ebe0286ab67033e624.

Later stages remain eligible after a bounded earlier failure when its receipt uploaded. The full batched helper requires actual V51_batched and S01 acceptance; an unbatched resource failure does not establish a mathematical failure of the batched proof.
The exact15 full-forall type guards and all positioned axiom checks were reviewed. The partition signature matches the locally compiled cover lemma exactly.
Compiler resource controls remain Lean-M2048-j1, owned RSS at most3GiB with dynamic reductions, host/cgroup pressure guards and0.2s sampling. No virtual-address limit is imposed after its documented incompatibility with valid small Lean proofs.

Full preflight hashes and valid/tampered/lock controls are in the packet. Reproducible Git protocol test fixtures referenced by the review are provided in the separate preflight-fixtures archive.
Continue disjoint q7321 searches and await actual compiler/type/axiom results before integrating or publishing a proof.
