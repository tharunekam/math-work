"""Compact the exact dimension partitions below the proven moderate bound."""
from pathlib import Path
from collections import defaultdict
import json
own=Path(__file__).resolve().parent.parent
rs=list(map(json.loads,(own.parent/'uniform/group-refs-witness.jsonl').read_text().splitlines()))
grows=defaultdict(list)
for r in rs:grows[r['g']].append(r)
out=['import FiniteActive','','namespace MO121687.FiniteGrid','']
counts=0
for g in range(2,40):
    b=229 if g<15 else next(n for n in range(40,229) if (n+2)*g**(2*g)<=8*n*(g-1)**(2*g))
    per=defaultdict(list)
    for i,r in enumerate(grows[g]):
        for k,lo,hi in r['intervals']:
            if lo>=b:continue
            assert g<=34 or g==35 and i<21 or g==36 and i<18 or g==37 and i<17
            per[k].append((lo,min(b-1,hi),i))
    packed=[]
    for k in range(115):
        lo=max(5,2*k-1,min(40,g+2));top=min(228,(34*k+2)//3,b-1)
        code=0
        for j,(low,high,i) in enumerate(sorted(per[k])):
            assert lo==low and j<13
            digit=i*256+high+1
            assert 0<digit<8192
            code+=digit*8192**j
            lo=high+1
            counts+=1
        assert top<lo
        packed.append(code)
    while packed and packed[-1]==0:packed.pop()
    out.append('def packed%02d : Array ℕ := #['%g+','.join(map(str,packed))+']')
out+=['','def packedFor : ℕ → Array ℕ']
for g in range(2,40):out.append(f'  | {g} => packed{g:02d}')
out+=['  | _ => #[]','','def rowOK (g k : ℕ) : Bool :=',
      '  if activeHigh g k<lowerDim g k then true else',
      '    checkPacked g k (activeHigh g k) 13 (lowerDim g k) ((packedFor g)[k]?.getD 0)',
      '', 'def activeChunk (g j : ℕ) := (List.range 4).all fun t =>',
      '  if 4*j+t<115 then rowOK g (4*j+t) else true',
      '', 'theorem row_of_chunks {g k : ℕ} (hk : k<115) (hs : ∀ j<29, activeChunk g j=true) :',
      '    rowOK g k=true := by','  have h := List.all_eq_true.mp (hs (k/4) (by omega)) (k%4) (List.mem_range.mpr (by omega))',
      '  simpa only [Nat.div_add_mod,if_pos hk] using h','',
      'theorem selected_of_row {g k n : ℕ} (hr : rowOK g k=true)',
      '    (hl : lowerDim g k≤n) (hh : n≤activeHigh g k) :',
      '    ∃ i, i<(recordsFor g).size ∧ Active g i ∧ License n k g (recordAt g i) := by',
      '  rw [rowOK,if_neg (by omega)] at hr',
      '  exact selected_packed _ _ _ _ _ _ _ hr hl hh','',
      'end MO121687.FiniteGrid']
(own/'ActivePartitions.lean').write_text('\n'.join(out)+'\n')
print(counts, (own/'ActivePartitions.lean').stat().st_size)
