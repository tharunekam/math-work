"""Reconstruct the exact 12 kernel-checked rank covers and a concrete replay."""
import json
from pathlib import Path
D=Path(__file__).resolve().parent
if __name__=='__main__':
    partition=json.loads((D/'survey/rank15-partitions.json').read_text())
    chunks=[]
    for part in partition:
        rows=[]
        for mask in part:
            pts=[i for i in range(45) if mask>>i&1];step=pts[1]-pts[0] if len(pts)>1 else 1
            assert pts==list(range(pts[0],pts[0]+len(pts)*step,step))
            rows.append(f'⟨{45+pts[0]},{step},{len(pts)}⟩')
        chunks.append('  ['+', '.join(rows)+']')
    source='''import PartitionBound

namespace FourTermInterval.DensitySweep

def covers : List (List Chunk) := [
'''+',\n'.join(chunks)+'''
]

theorem coversValid : covers.all validCover = true := by decide +kernel

theorem checkedSuffix (table : AffineRankSound) {s : Nat → Bool} (free : Free s 90)
    (prior : List Nat) (hp : ∀ i ∈ prior, s i = true) (bound : Nat)
    (reject : search (partitionBound covers) 45 true
      ((List.range' 45 45).filter (allowed prior)) prior (bound+1) = false) : count s 45 45 ≤ bound :=
  suffix_upper free prior hp (partitionBound covers) bound (partitionBound_sound table free covers coversValid) reject

#print axioms checkedSuffix
end FourTermInterval.DensitySweep
'''
    (D/'SweepCovers.lean').write_text(source)
    pilots=[(21,12753062342234,19),(22,30357192442781,17),(23,31293361884727,16)]
    for k,mask,target in pilots:
        on=[i for i in range(45) if mask>>i&1];assert len(on)==k
        text=f'''import SweepCovers

namespace FourTermInterval.DensitySweep.Pilot{k}

def prior : List Nat := {on}

set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem rejected : search (partitionBound covers) 45 true
    ((List.range' 45 45).filter (allowed prior)) prior {target+1} = false := by decide +kernel

theorem upper (table : AffineRankSound) {{s : Nat → Bool}} (free : Free s 90)
    (hp : ∀ i ∈ prior, s i = true) : count s 45 45 ≤ {target} :=
  checkedSuffix table free prior hp {target} rejected

#print axioms upper
end FourTermInterval.DensitySweep.Pilot{k}
'''
        (D/f'SweepPilot{k}.lean').write_text(text)
