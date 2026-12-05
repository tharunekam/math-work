import sys,json,random
from pathlib import Path
base=Path(__file__).resolve().parent
sys.path.insert(0,str(base.parent/'r49-search'))
from generate_certificate import candidate_forms
data=json.loads((base.parent/'r49-search/phantom167772161.json').read_text()); D=dict(data['proper_divisors'])
gaps=[]
def visit(i,roots,last):
 M,cs=data['nodes'][i]
 if M:
  forms=sorted(x for x,_ in candidate_forms(roots,last,M))
  prev=last+1
  for x in [v for v,k in cs]+[M+1]:
   if prev<x:
    ws=sorted({D[y] for y in forms if prev<=y<x})
    gaps.append((roots,prev,x,ws))
   prev=x+1
 for x,k in cs:visit(k,[r for r in roots if (x+1)%r]+[x],x)
visit(0,[],2)
sample=random.Random(1052).sample(gaps,min(64,len(gaps)))
src='import PhantomChecker\nnamespace Phantom167\n'
for i,(rs,l,h,ws) in enumerate(sample):
 src+=f'set_option maxHeartbeats 0 in\ntheorem test_{i} : gap {rs} {l} {h} {ws} = true := by decide +kernel\n'
(base/'GapSample.lean').write_text(src+'end Phantom167\n')
