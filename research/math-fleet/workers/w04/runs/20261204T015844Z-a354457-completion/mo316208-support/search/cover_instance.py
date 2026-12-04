"""Write a small primary-column exact-cover instance with precontracted frozen vertices."""
import argparse,json
from pathlib import Path
from wide_extension import input_data
from three_bridge import pole_table
p=argparse.ArgumentParser(description=__doc__);p.add_argument('--shift',required=True,type=int);p.add_argument('--tiles',type=Path,required=True);p.add_argument('--output',type=Path,required=True);a=p.parse_args()
C,frozen,bulk,O,I=input_data(a.shift);tri=[(4,-2),(7,5),(1,3)];assert not pole_table(tri)
O=sorted(set(O)-{x for x,y in tri});I=sorted(set(I)-{y for x,y in tri if y>=0});par={}
def root(x):
 p=x
 while par.get(p,p)!=p:p=par[p]
 while x!=p:x,par[x]=par[x],p
 return p
for x,y in bulk+frozen+tri:
 u=root(x);v=root(y);assert u!=v;par[u]=v
comp={c:i for i,c in enumerate(sorted({root(x) for x in O+I}))};slots={(u,0):i for i,u in enumerate(O)}|{(u,1):len(O)+i for i,u in enumerate(I)};N=len(slots)
rows=[]
for i,t in enumerate(json.loads(a.tiles.read_text())):
 if any((x,0)not in slots or(y,1)not in slots for x,y in t):continue
 es=[(comp[root(x)],comp[root(y)]) for x,y in t];cs=[c for x,y in t for c in [slots[x,0],slots[y,1]]]
 if any(x==y for x,y in es):continue
 rows.append((i,-1,-1,cs,es))
for u in O:rows.append((-1,-1,u,[slots[u,0],N],[]))
for u in I:rows.append((-1,u,-1,[slots[u,1],N+1],[]))
with a.output.open('w') as f:
 print(N+2,len(comp),len(rows),file=f)
 for i,st,sk,cs,es in rows:print(i,st,sk,len(cs),*cs,len(es),*(z for e in es for z in e),file=f)
print('columns',N+2,'components',len(comp),'rows',len(rows))
