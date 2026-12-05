"""Extract the actual final empty clause with its complete antecedent masks."""
from pathlib import Path
import argparse,json,hashlib
p=argparse.ArgumentParser();p.add_argument('cnf',type=Path);p.add_argument('lrat',type=Path);p.add_argument('out',type=Path);a=p.parse_args()
with a.lrat.open('rb') as f:
 f.seek(-40000,2);last=list(map(int,f.readlines()[-1].split()))
assert last[1]==last[-1]==0
ids=last[2:-1];wanted=set(ids);clauses={}
with a.cnf.open() as f:
 f.readline()
 for i,ln in enumerate(f,1):
  if i in wanted:clauses[i]=list(map(int,ln.split()))[:-1]
with a.lrat.open() as f:
 for ln in f:
  s=ln.split(' ',1);i=int(s[0])
  if i in wanted: clauses[i]=list(map(int,s[1].split(' 0 ',1)[0].split()))
assert set(clauses)==wanted
def bits(c):return '['+','.join(str(v) for v in sorted({2*(abs(z)-1)+int(z>0) for z in c}))+']'
data='''import PackedRup

namespace Green17FinalEmpty
open Green17PackedRup
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def bits : List Nat → Nat
  | [] => 0
  | x::xs => (1 <<< x) ||| bits xs

def antecedents : List Nat := [
'''+',\n'.join('  bits '+bits(clauses[j]) for j in ids)+'''
]

theorem checked : run 0 antecedents = true := by decide +kernel

theorem closes (v : Nat → Bool) (opp : ∀ j, v j=true → v (opposite j)=false)
    (prior : ∀ r∈antecedents,Satisfied v r) : False := by
  obtain ⟨j,bit,_⟩ := justified v opp 0 antecedents prior checked
  simp at bit

#print axioms checked
#print axioms closes
end Green17FinalEmpty
'''
a.out.write_text(data)
r={'terminal_empty':last[0],'positive_antecedent_ids':ids,'clauses':[clauses[j] for j in ids],'lean_sha256':hashlib.sha256(data.encode()).hexdigest()}
a.out.with_suffix('.json').write_text(json.dumps(r,separators=(',',':'))+'\n');print(last[0],len(ids),len(data),r['lean_sha256'])
