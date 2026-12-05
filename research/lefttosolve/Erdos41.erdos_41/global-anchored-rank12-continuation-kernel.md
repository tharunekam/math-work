# Rank-twelve eighth-coordinate alternative

The checked theorems combine the 47,440-state anchored certificate at `0419f9618c5e0c4c0f223c5e07cdedbed7b28802` with the exact least continuation 1090 and the discrete ratio-gap lemma from `e25d699562653f9583616e414ae40197bbd9537d`. Every strictly increasing twelve-term B₃ row whose eighth term is at least 238 has a coordinate ratio at least 93/200. This assertion already holds independently of the pending unrestricted rank-eleven strict certificate.

```bash
cd /workspace/scratch/2f9ad24c3535/formal-checkpoints/canonical-19/next-global/gaps
export LEAN_PATH="$PWD:$PWD/..:$PWD/../../global:$PWD/../../anchor-check:$PWD/../../minimax-review:$PWD/../../exact-guard/split:$PWD/../../exact-guard:$PWD/../..:$PWD/../../..:$PWD/../../../../verify-w48"
/workspace/scratch/09373218be96/lean-audit/installed-lean-4.33.1/bin/lean -M480 -j1 -o GlobalAnchoredContinuation.olean GlobalAnchoredContinuation.lean
```

Release 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` checked the source on 2026-12-05.

```text
4437b062cdf259529c2c580450628638b38f112386dd585418a6fa7f8fb86e3a  GlobalAnchoredContinuation.lean
192c78487140fb38e788d4ec8389b082b6071df52f9344b4cb228d40ef82a868  GlobalAnchoredContinuation.olean
'Erdos41.GlobalAnchoredContinuation.jump' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos41.GlobalAnchoredContinuation.gap' depends on axioms: [propext, Classical.choice, Quot.sound]
exit_status=0
```
