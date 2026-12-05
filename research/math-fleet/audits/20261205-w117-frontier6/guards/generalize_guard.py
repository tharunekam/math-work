import hashlib,json,random,sys
from pathlib import Path
R=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(R/'input'))
from residual_rup import read_inputs,OriginalFormula,replay
rows,ledger,_=read_inputs(R/'input/inputs')
oracle=OriginalFormula(rows)
hist=json.loads((R/'input/frontier/signed-separation.json').read_bytes())['frontier']
r=random.Random(17)
def closure(c):return oracle.propagate(c,[])[1]
def implies(g,v):return v in closure(g)
def minimize(c):
 best=c[:]
 for _ in range(15):
  current=c[:];order=c[:];r.shuffle(order)
  for x in order:
   remain=[l for l in current if x!=l]
   if implies(remain,x):current=remain
  if len(current)<len(best):best=current
 return best
def prove(g,x):
 cube=g+[-x]
 s,_=oracle.proof(cube,0,1);assert s is not None
 replay(rows,cube,s)
 return s[0][1]
data=[]
for name,full in [('parent',hist[6]['cube']),('rTTTTT',json.loads((R/'complete-checked/rTTTTT-verified.json').read_text())['guard'])]:
 reduced=minimize(full)
 missing=[l for l in full if l not in reduced]
 proofs={str(l):prove(reduced,l) for l in missing}
 def inside(pool):return [j for j,x in enumerate(pool) if set(reduced)<=closure(x['cube']).keys()]
 data.append(dict(case=name,original=full,reduced=reduced,verified_missing=proofs,implied_by_historical=inside(hist),implied_by_frozen=inside(ledger)))
 print(name,len(full),'->',len(reduced),reduced,'historical',data[-1]['implied_by_historical'],'frozen',data[-1]['implied_by_frozen'])
(R/'extraction/generalized-original-guards.json').write_text(json.dumps(data,indent=2)+'\n')
