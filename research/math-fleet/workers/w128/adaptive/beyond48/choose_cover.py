"""Choose a single checked rank cover for an already ruled-out dense prefix."""
from pathlib import Path
import json
D=Path(__file__).resolve().parent
R=(D/'survey/rank15.bin').read_bytes()
PARTS=json.loads((D/'survey/rank15-partitions.json').read_text())
def arrays(mask):
    prior=[i for i in range(45) if mask>>i&1]
    available=[x for x in range(45,90) if not any(
      x-3*d>=0 and all(mask>>(x-h*d)&1 for h in (1,2,3)) for d in range(1,x//3+1))]
    return prior,available
def geometry(available,piece):
    chunks=[];cap=0
    for mask in piece:
        pts=[45+i for i in range(45) if mask>>i&1]
        step=pts[1]-pts[0] if len(pts)>1 else 1
        small=sum(1<<i for i,x in enumerate(pts) if x in available);cap+=R[small]
        chunks.append(f'⟨{pts[0]},{step},{len(pts)}⟩')
    return cap,'['+', '.join(chunks)+']'
if __name__=='__main__':
    for k,m in [(22,30357192442781),(23,31293361884727)]:
        prior,available=arrays(m);upper,groups=min(geometry(available,p) for p in PARTS)
        src=f'''import SingleCover
namespace FourTermInterval.DensitySweep.Single{k}

def prior : List Nat := {prior}
private def available : List Nat := {available}
private def cells : List Chunk := {groups}
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem admissible : (List.range' 45 45).filter (allowed prior) = available := by decide +kernel
private theorem coverValid : validCover cells = true := by decide +kernel
private theorem price : coverBound available cells ≤ {upper} := by decide +kernel

theorem upper (table : AffineRankSound) {{s : Nat → Bool}} (free : Free s 90)
    (hp : ∀ i ∈ prior, s i = true) : count s 45 45 ≤ {upper} :=
  bySingleCover table free prior hp available admissible cells coverValid {upper} price

#print axioms upper
end FourTermInterval.DensitySweep.Single{k}
'''
        (D/f'SweepSingle{k}.lean').write_text(src)
