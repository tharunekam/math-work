from itertools import combinations
from pathlib import Path
import sys,json
d=Path(__file__).resolve().parent
facts=json.loads((d/'receipt.json').read_text())['by_model']
for ix,(w,rec)in enumerate(zip(Path(sys.argv[1]).read_text().splitlines(),facts,strict=True)):
    H={t for t,b in zip(combinations(range(18),3),w,strict=True)if b=='1'}
    rs=[[sum(1<<k for k in range(18)if tuple(sorted((i,j,k)))in H)for j in range(18)]for i in range(18)]
    ns=f'FleetHelpers.PairMatching.Case{ix:02}'
    s=f'''prelude
import FleetHelpers.PairMatching.Core
namespace {ns}
open FleetHelpers.PairMatching
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
'''
    for i,row in enumerate(rs):
        s+=f'def row{i:02} : List Nat := {row}\ntheorem degree{i:02} : regular row{i:02} = true := by decide +kernel\n'
    names=','.join(f'row{i:02}'for i in range(18));proofs=','.join(f'degree{i:02}'for i in range(18));pairs=' '.join('('+str(a)+','+str(b)+')'for a,b,_ in rec['bad_matching'][:3])
    s+=f'''def links : List (List Nat) := [{names}]
theorem allRegular : rows links = true := by
  simp only [links,rows,{proofs}]
  all_goals decide
theorem matching : disjointThree links {pairs} = true := by decide +kernel
end
end {ns}
#print axioms {ns}.allRegular
#print axioms {ns}.matching
'''
    (d/'src/FleetHelpers/PairMatching'/f'Case{ix:02}.lean').write_text(s)
