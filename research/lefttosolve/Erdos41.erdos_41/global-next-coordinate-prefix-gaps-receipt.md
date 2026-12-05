# Prefix gaps forced by a continuation

Pinned kernel verification on 2026-12-05. Every ten-term B₃ row under 215/512 has a first-nine ratio at least 131/343. Every eleven-term B₃ row under 119/256 has a first-ten ratio at least 21/50.

```bash
cd /workspace/scratch/2f9ad24c3535/formal-checkpoints/canonical-19/next-global/gaps
export LEAN_PATH="$PWD:$PWD/..:$PWD/../../global:$PWD/../../minimax-review:$PWD/../../exact-guard/split:$PWD/../../exact-guard:$PWD/../..:$PWD/../../..:$PWD/../../../../verify-w48"
/workspace/scratch/09373218be96/lean-audit/installed-lean-4.33.1/bin/lean -M480 -j1 -o GlobalNextCoordinate.olean GlobalNextCoordinate.lean
```

```text
Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)
fc7cebc9a21dd6182f73882327a8845b4e3623234cc970af336786972fd88666  GlobalNextCoordinate.lean
a3ca0f764800bcf9b4a1134a0ad6b11d49d6018d182e0c298ea853471718e4be  GlobalNextCoordinate.olean
'Erdos41.GlobalNextCoordinate.low9' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos41.GlobalNextCoordinate.low10' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos41.GlobalNextCoordinate.low11' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos41.GlobalNextCoordinate.attained9' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos41.GlobalNextCoordinate.attained10' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos41.GlobalNextCoordinate.attained11' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos41.GlobalNextCoordinate.rank10_jump' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos41.GlobalNextCoordinate.rank11_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos41.GlobalNextCoordinate.rank10_prefix_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos41.GlobalNextCoordinate.rank11_prefix_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
exit_status=0
```
