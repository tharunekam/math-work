"""Independent exact completion of one fixed partial, with unbounded low label."""
from fractions import Fraction as Q
from collections import defaultdict,Counter
from itertools import permutations
from pathlib import Path
import json
P=[(5,9),(10,4),(17,-3),(22,-8),(8,2),(-1,11),(-4,14),(-13,23)]
HERE=Path(__file__).resolve().parent

def poles(es):
 d=defaultdict(Q)
 for a,b in es:
  if a>=0 and b>=0:
   assert a!=b;d[Q(a+b,2)]+=Q(1,2*(b-a))
  else:
   assert (a<0)!=(b<0)
   u,l,s=(a,-b,1)if b<0 else(b,-a,-1)
   d[Q(u+l)]+=Q(s,2*l);d[Q(u-l)]-=Q(s,2*l)
 return {k:v for k,v in d.items()if v}

def run():
 rows=[json.loads(l)for l in(HERE/'bridge-pack-77.jsonl').read_text().splitlines()]
 row=min((r for r in rows if r['cycles']==0),key=lambda r:r['remaining'])
 C=row['C'];es=[tuple(e)for e in row['edges']];missing={tuple(s)for s in row['missing']}
 assert not poles(es)
 bulk=[(C+8*j-a,C+8*j-b)for j in range(100)for a,b in P]
 roof=C+5;full={(v,d)for v in range(roof+1)for d in (0,1)}
 occupied={(a,0)for a,b in bulk if a<=roof}|{(b,1)for a,b in bulk if b<=roof}
 used=[(a,0)for a,b in es if a>=0]+[(b,1)for a,b in es if b>=0]
 assert len(used)==len(set(used)) and not(set(used)&occupied)
 assert full-occupied-set(used)==missing
 outs=sorted(a for a,d in missing if d==0);ins=sorted(a for a,d in missing if d==1)
 used_fw={-b for a,b in es if b<0};tested=0;possible=[]
 for source,sink in [(None,None)]+[(s,t)for s in ins for t in outs if s!=t]:
  O=[x for x in outs if x!=sink];I=[x for x in ins if x!=source]
  assert len(O)==len(I)+1
  for bridge_u in O:
   ordinary=[x for x in O if x!=bridge_u]
   for targets in permutations(I):
    hh=list(zip(ordinary,targets))
    if any(a==b for a,b in hh):continue
    tested+=1;d=poles(hh)
    if len(d)!=2:continue
    lo,hi=sorted(d);l=(hi-lo)/2
    if l.denominator!=1 or l<=0 or (lo+hi)/2!=bridge_u:continue
    l=int(l)
    if l in used_fw or d[hi]!=-Q(1,2*l)or d[lo]!=Q(1,2*l):continue
    new=es+hh+[(bridge_u,-l)];assert not poles(new)
    nxt=dict(bulk+new);assert len(nxt)==len(bulk)+len(new)
    assert len(set(nxt.values()))==len(nxt)
    unseen=set(nxt);cycles=[]
    while unseen:
     x=next(iter(unseen));walk=[];seen={}
     while x in unseen:
      unseen.remove(x);seen[x]=len(walk);walk.append(x);x=nxt[x]
     if x in seen:cycles.append(walk[seen[x]:])
    record=dict(C=C,source=source,sink=sink,edges=new,new_bridge=[bridge_u,-l],cycles=cycles)
    possible.append(record)
    if not cycles:(HERE/f'root-onebridge-candidate-{C}-{len(possible)}.json').write_text(json.dumps(record,indent=2)+'\n')
 result={'partial_seed':row['seed'],'C':C,'missing':sorted(missing),'partial_exact_poles_zero':True,'partial_degrees_verified':True,'tested_injective_hh_matchings':tested,'zero_residue_completions':len(possible),'acyclic_completions':sum(not x['cycles']for x in possible),'scope':'exact one-added-long-edge completions only; all possible positive integer low labels covered by residue reconstruction','completions':possible}
 (HERE/'root-onebridge-result.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result))

if __name__=='__main__':run()
