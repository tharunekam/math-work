"""Screen geometric orientation cuts by measuring both CaDiCaL conflicts on the canonical formula."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import json,random,re,subprocess
from encoder import PINS,instance
root=Path(__file__).resolve().parent.parent
variables,rows=instance(root/'geometry-h1/geometric_cnf.py')
permutation=list(range(1,len(variables)+1))
random.Random(13).shuffle(permutation)
rename={s*i:str(s*v) for i,v in enumerate(permutation,1) for s in (-1,1)}
data='p cnf %d %d\n'%(len(variables),len(rows)+1)+''.join(' '.join(rename[x] for x in clause)+' 0\n' for _,clause in rows)
solver=root/'geometry-h4/cadical/build/cadical'
def try_signs(triple):
    variable=variables.index(('color',*triple))+1
    result=[]
    for sign in (-1,1):
        p=subprocess.run([str(solver),'--plain','--stabilizeonly','--no-chrono','--elim','--elimint=1','--subsume','-c','4300'],input=data+rename[sign*variable]+' 0\n',capture_output=True,text=True,timeout=40)
        m=re.search(r'^c conflicts:\s*(\d+)',p.stdout,re.M)
        result.append([p.returncode,int(m[1]) if m else 0])
    return dict(triple=triple,signs=result)
fixed={x[:3] for x in PINS}
first=[(5,7,9),(3,6,9),(5,8,10),(6,8,10),(3,5,7),(2,4,6),(5,6,8),(7,8,10),(7,9,11),(7,10,12),(4,6,8)]
rest=[(a,b,c) for width in [2,3,4,5] for a in range(16-width) for c in [a+width] for b in range(a+1,c) if (a,b,c) not in fixed]
ordered=list(dict.fromkeys(first+rest))
with ThreadPoolExecutor(max_workers=2) as jobs:
    for row in jobs.map(try_signs,ordered):
        print(json.dumps(row),flush=True)
