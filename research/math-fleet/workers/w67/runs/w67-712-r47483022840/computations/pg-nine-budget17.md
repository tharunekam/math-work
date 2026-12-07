# Nine-defect budget-17 conservative extension

Completed at 2026-12-07 00:58 UTC. This is a finite native screening result, conditional on the established twelve-defect cap bound and the completeness of the preceding orbit screens. It is not a kernel-checked result or a root solution.

From the 59,980 retained eight-defect representatives (325,309,101 labels), enumerate each one-element extension, reject only if at least one eight-subset is absent from the conservative predecessor roster, and mark the entire projective orbit of each accepted extension. The predecessor roster is invariant under the 5,616 enumerated projective maps, so all genuinely feasible nine-defect masks survive this hereditary filter. The extra-triple search uses a per-instance limit of 100 DFS nodes; unknown propagates immediately and is retained, not treated as infeasible. In particular all residual old five-rows can be hit by at most 17 extras only if the mask remains in the output.

Actual compile and execution exits: 0, 0. Compiler g++ 14.2.0. Command: `timeout 360 ./nine-budget17 17 100 eight17-filtered.stdout`.

Verbatim final stdout line:

```
size=9 budget=17 limit=100 predecessor_classes=59980 predecessor_labelled=325309101 classes=99661 labelled=544729588 attempts=2639120 already=815444 rejected=1724015 excluded=2 feasible=7 unknown=99652 exlabels=5616 flabels=12688 ulabels=544711284 nodes=10065062 max_rows=115 wide_unknown=0
```

Retained 99,659 classes / 544,723,972 labelled masks, of which 99,652 classes are unknown. Next: apply exact integer dual certificates to these survivors, then conservative extension through twelve defects. No full twelve-defect exclusion follows from this stage.

- Source `nine-budget17.cpp`: Git blob `31198c257d5d2634ee435707f3ad67776056ff88`, SHA256 `4eb110f9690392420f85efa366a8e35797710e51d78e8d60fc2ed8fe50847d17`.
- Input `eight17-filtered.stdout`: SHA256 `760ad59d74821e4a50ca22a80c421f37c83a2912efd605ee9a01066f3f5582de`.
- Raw stdout: 5,466,516 bytes, 99,660 lines including summary; Git blob `1d60a4836fa391080987e576449ffbcca3da7d94`, SHA256 `b03d3698029e74d38b99d7037ec5ab063a5552749126b73e3549ff36243a38be`.
- Compile stdout/stderr and execution stderr empty: SHA256 `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`.
- Both exit receipts contain `0\n`: SHA256 `9a271f2a916b0b6ee6cecb2426f0b3206ef074578be55d9bc94f6f3fe3ab86aa`.
- Local raw archive `w67-budget17-nine-native-receipts.tar.gz` (978,579 bytes), SHA256 `d708e43cae1da534b959da121111c40224b903acaffaf183b0de83e7e5f3f340`. Its internal SHA256SUMS was verified. Raw large streams are in the local archive, not all uploaded to GitHub.
