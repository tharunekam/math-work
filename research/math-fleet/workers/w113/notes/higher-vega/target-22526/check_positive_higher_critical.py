"""Exact positive-support critical independence on the physical index-d higher Vega graphs."""
import argparse
import base64
from collections import Counter
from hashlib import sha256
import json
import lzma
from pathlib import Path
from explore_full_critical import bits
from verify_all_physical_critical import dual,verify_dual
from higher_critical_owner_patterns import canonical,maximal_independent,signs
BASE=Path(__file__).resolve().parent
def inequalities(G,S,I,owners,patterns,sig,low,tie):
 r=[(0,0,0,False)]
 for j in bits(S):r.extend([(1<<j,-1,0,True),(1<<j,1,2,True)])
 r.extend((x,1,4,False)for x in owners);r.append((I,-1,-4,False))
 for p,s in zip(patterns,sig):
  if s:r.append((p,-s,-2*s,True))
  else:r.extend([(p,-1,-2,False),(p,1,2,False)])
 r.extend((G[x]&I,-1,-1,True)for x in bits(S^I))
 r.extend((m,1,1,True)for m in maximal_independent(G,low|tie)if m&low)
 return r
def audit(d,generate):
 cert=BASE/f'full-higher-critical-{d}.json';binfile=Path(str(cert)+'.xz.b64')
 if cert.exists():raw=cert.read_bytes()
 elif binfile.exists():raw=lzma.decompress(base64.b64decode(binfile.read_bytes().strip(),validate=True))
 else:assert generate;raw=b'{}'
 p=json.loads(raw);g=canonical(d);S=(1<<len(g))-1;owners=maximal_independent(g,S);stats=Counter();open_=[]
 assert len(set(g))>5 and all(not (g[i]&g[j])for i in range(len(g))for j in bits(g[i]))
 for I in owners:
  rr=p.get(str(I),{});expected=set()
  for stages,prices,lo,ti in signs(g,S,I):
   k=''.join(str(v+1)for v in stages);expected.add(k);rows=inequalities(g,S,I,owners,prices,stages,lo,ti);stats['signed']+=1
   if k not in rr:
    assert generate;q=dual(rows,S)
    if q is None:q={str(i):dual(rows+[(g[i]&ti,-1,-1,False)],S) for i in bits(I)if g[i]&ti}
    rr[k]=q
   obj=rr[k]
   if isinstance(obj,dict):
    assert set(map(int,obj))=={x for x in bits(I)if g[x]&ti}
    todo=[(v,rows+[(g[int(x)]&ti,-1,-1,False)])for x,v in obj.items()];stats['tied']+=len(todo)
   else:todo=[(obj,rows)]
   for v,r in todo:
    if v is None:open_.append([I,k,r[-1][0]])
    else:verify_dual(v,r,S);stats['terms']+=len(v);stats['max_multiplier']=max(stats['max_multiplier'],max(y for j,y in v))
  assert set(rr)==expected;p[str(I)]=rr
  if generate:cert.write_text(json.dumps(p,separators=(',',':'))+'\n')
 assert set(map(int,p))==set(owners)
 if generate:raw=cert.read_bytes();binfile.write_text(base64.b64encode(lzma.compress(raw)).decode()+'\n')
 return dict(index=d,sites=len(g),owners=len(owners),stats=stats,open=open_,dual_sha=sha256(raw).hexdigest())
if __name__=='__main__':
 k=argparse.ArgumentParser();k.add_argument('index',type=int);k.add_argument('--generate',action='store_true');a=k.parse_args()
 print(json.dumps(audit(a.index,a.generate),indent=2))
