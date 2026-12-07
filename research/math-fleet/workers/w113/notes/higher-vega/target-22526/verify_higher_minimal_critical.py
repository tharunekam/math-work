"""Test the eight physical all-index minimal obstruction models at critical independence."""
from pathlib import Path
from hashlib import sha256
from collections import Counter
import argparse
import base64,lzma
import json
from explore_full_critical import bits,independent_set,maximal,cells,constraints
from verify_all_physical_critical import dual,verify_dual
from verify_partial_exterior_words import graph
BASE=Path(__file__).resolve().parent

def all_models(registry):
 rows=json.loads(registry.read_bytes())['physical_model_classes'];assert len(rows)==8
 for row in rows:
  w,e=row['first_presentation'];a=graph(tuple('ABC'.index(c)for c in w),e)
  assert len(a)==row['sites'] and sum(map(len,a))==2*row['edges']
  yield e,w,[sum(1<<j for j in n) for n in a]
def explore(generate):
 cert=BASE/'critical-higher-minimal.json'
 if cert.exists():raw=cert.read_bytes()
 elif not generate:raw=lzma.decompress(base64.b64decode(Path(str(cert)+'.xz.b64').read_text().strip(),validate=True))
 else:raw=b'{}'
 ans=json.loads(raw);tot={};unclosed=[]
 for e,w,g in all_models(BASE/'vega13-and-circular-union-replay.json'):
  S=(1<<len(g))-1;inds=independent_set(g,S);mx=maximal(inds);tk=f'{w}-{e}';q=ans.get(tk,{});stats=Counter()
  for I in mx:
   rr=q.get(str(I),{});expected=set()
   for sign,p,low,ti in cells(g,S,I):
    key=''.join(str(v+1) for v in sign);expected.add(key)
    L=constraints(g,S,I,inds,mx,p,sign,low,ti)
    if key not in rr:
     assert generate
     d=dual(L,S)
     if d is None:d={str(x):dual(L+[(g[x]&ti,-1,-1,False)],S)for x in bits(I)if g[x]&ti}
     rr[key]=d
    d=rr[key];stats['signed_cells']+=1
    if isinstance(d,list):pairs=[(d,L)]
    else:
     assert set(map(int,d))=={x for x in bits(I)if g[x]&ti}
     pairs=[(v,L+[(g[int(x)]&ti,-1,-1,False)])for x,v in d.items()];stats['tied_cells']+=len(pairs)
    for v,R in pairs:
     if v is None:unclosed.append([tk,I,key,R[-1][0]])
     else:verify_dual(v,R,S);stats['terms']+=len(v);stats['max_multiplier']=max(stats['max_multiplier'],max(w for j,w in v))
   assert set(rr)==expected;q[str(I)]=rr
  assert set(map(int,q))==set(mx);ans[tk]=q;stats['max_independent_sets']=len(mx);tot[tk]=stats
  print(tk,dict(stats),'unclosed',len(unclosed),flush=True,file=__import__('sys').stderr)
  if generate:
   t=cert.with_suffix('.tmp');t.write_text(json.dumps(ans,separators=(',',':'))+'\n');t.replace(cert)
 assert set(ans)==set(tot)
 if generate:raw=cert.read_bytes()
 return dict(dual_sha=sha256(raw).hexdigest(),models=tot,unclosed=unclosed)
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--generate',action='store_true');a=p.parse_args()
 print(json.dumps(explore(a.generate),indent=2))
