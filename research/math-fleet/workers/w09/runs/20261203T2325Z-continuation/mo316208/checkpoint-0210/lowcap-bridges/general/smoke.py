"""Exercise generalized period, reversed winding, requested ports and finite graph contraction."""
import json
from fractions import Fraction
from pathlib import Path
from types import SimpleNamespace
import subprocess
import sys
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent))
from general_bulk import Period,arc_cost,audit_lower,closed_graph,endpoints_spec,layout,solve,succ
Q=tuple(map(tuple,json.loads((ROOT/'Q-menus.json').read_text())['packet']))
q=Period(8,Q)
a=SimpleNamespace(limit=1,seed=1,denominators=65,budget=80000)
for p,es,t,required in [
    (16,Q+tuple((x+8,y+8)for x,y in Q),18,{}),
    (8,[(y,x)for x,y in Q],18,{}),
    (8,Q,18,{'source':'up0.0'}),
]:
    m=Period(p,es);cfg=endpoints_spec({},m);b=layout(m,t,cfg)
    rec,_=solve(a,m,b,t,cfg,None,None,required)
    assert rec and all(rec[0]['wiring'][k]==v for k,v in required.items())
    print(p,[w for _,w,_ in m.orbits],m.lift()['width'],rec[0]['source'],rec[0]['sink'])

# This upper completion is an incidence-only test. The backend must enforce its full
# path connectivity while computing an exact zero-cost lower cap. Its high cost is arbitrary.
t=18;C=26;m=2;n=t+C+8*m
rec=json.loads((ROOT/'Q-universal.json').read_text())['phases']['18'][0]
bulk=[(t+8*j+x,t+8*j+y)for j in range(m+1)for x,y in Q]
g=succ(bulk+[tuple(e)for e in rec['edges']]);starts=set(range(1,n+1))-set(g.values())
paths=[]
for v in [rec['source'],*sorted(starts-{rec['source']})]:
    path=[v]
    while v in g:v=g[v];path.append(v)
    paths.append(path)
edges=[(x[-1],y[0])for x,y in zip(paths,paths[1:])]
high={'C':C,'source':None,'sink':n-paths[-1][-1],'edges':[(n-x,n-y)for x,y in edges]}
cfg=endpoints_spec({'upper':high},q);b=layout(q,t,cfg);nxt=closed_graph(q,t,m,high,cfg,b)
groups=[[len(b['rows']),len(b['entry']),1,1,1,65,80000],b['rows'],b['cols'],nxt,b['lower'],b['starts'],[-1]*len(b['entry'])]
raw=subprocess.run([str(ROOT/'matching')],input='\n'.join(' '.join(map(str,z)) for z in groups)+'\n',
                   text=True,capture_output=True,check=True).stdout
den,*order=map(int,raw.strip().split())
pairs=[(v,b['cols'][j]) for v,j in zip(b['rows'],order)]
lower={'source':next(y for x,y in pairs if x<0),'sink':None,'edges':[(a,b)for a,b in pairs if min(a,b)>0],'denominator':den}
audit_lower(q,t,cfg,lower)
g=succ(bulk+lower['edges']+edges);v=lower['source'];path=[];seen=set()
while v not in seen:
    path.append(v);seen.add(v)
    if v not in g:break
    v=g[v]
assert seen==set(range(1,n+1)) and path[-1]==n-high['sink']
assert arc_cost(zip(path,path[1:]))==arc_cost(edges)
print('Targeted non-neutral upper incidence test: full Hamiltonian path, exact total equals the supplied upper contribution.')
