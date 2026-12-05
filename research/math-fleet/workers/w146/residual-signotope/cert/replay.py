"""Replay every used positive LRAT chain, minimize its antecedents, and keep the empty clause's cone."""
import argparse, hashlib
from pathlib import Path
def replay(cnf,lrat,out):
  geom=[list(map(int,l.split()))[:-1] for l in Path(cnf).read_text().splitlines() if l and l[0] not in 'pc']
  rows={i:r for i,r in enumerate(geom,1)}; seq={}; last=None
  for l in open(lrat):
    a=l.split()
    if a[1]=='d':continue
    z=list(map(int,a)); i=z.index(0,1); cl=z[1:i]; hs=z[i+1:-1]; assert all(h>0 for h in hs)
    rows[z[0]]=cl;seq[z[0]]=hs
    if not cl:last=z[0]
  seen=set();st=[last];reduced={}
  while st:
    k=st.pop()
    if k not in seq or k in seen:continue
    seen.add(k);cl=rows[k]; val={abs(x):(x<0,None) for x in cl};deps={}
    for h in seq[k]:
      reasons=[];openl=[];satisfied=False
      for t in rows[h]:
        v=val.get(abs(t))
        if v is None:openl.append(t)
        elif v[0]==(t>0):satisfied=True;break
        elif v[1] is not None:reasons.append(v[1])
      if satisfied:continue
      assert len(openl)<=1,(k,h,len(openl))
      deps[h]=reasons
      if not openl:break
      t=openl[0];val[abs(t)]=(t>0,h)
    else:raise ValueError(('no conflict',k))
    needed=set();stack=[h]
    while stack:
      p=stack.pop()
      if p in needed:continue
      needed.add(p);stack.extend(deps[p])
    used=[r for r in seq[k] if r in needed]; assert used
    reduced[k]=used;st.extend(used)
  with open(out,'w') as dest:
    for k in sorted(seen):print(k,*rows[k],0,*reduced[k],0,file=dest)
  geomused={h for k in seen for h in reduced[k] if h not in seq}
  total=sum(map(len,reduced.values()))
  print('verified',lrat,'to',out,'rows',len(seen),'hints',total,'geom',len(geomused),'sha256',hashlib.sha256(Path(out).read_bytes()).hexdigest(),flush=True)
if __name__=='__main__':
 import sys
 replay(*sys.argv[1:])
