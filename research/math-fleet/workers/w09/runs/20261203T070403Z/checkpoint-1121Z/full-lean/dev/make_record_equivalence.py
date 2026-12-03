"""Produce a private definitional-equality audit of all 499 original weights."""
from pathlib import Path
dev=Path(__file__).resolve().parent
s=(dev/'PackedRecordsCandidate.lean').read_text()
s=s[s.index('/-- One or two'):s.index('def recordsFor')]
h='import FiniteGridRecords\n\nnamespace MO121687.FiniteGrid.PackedAudit\n\n'
checks=[]
for i in range(499):
 r=f'r{i:03}'
 checks.append(f'theorem eq{i:03} : {r}=MO121687.FiniteGrid.{r} := by rfl')
p=dev/'RecordEquivalence.lean'
p.write_text(h+s+'\n'+'\n'.join(checks)+'\n\nend MO121687.FiniteGrid.PackedAudit\n')
print(p.stat().st_size)
