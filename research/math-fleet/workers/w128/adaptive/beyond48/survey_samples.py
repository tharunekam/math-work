"""Bounded reproducible samples of the exact-suffix cost for size 21 and 22."""
import collections,gzip,json,time
from pathlib import Path
from exception_cost import find
from refine_suffix import Conditional,verify
ROOT=Path(__file__).resolve().parent
if __name__=='__main__':
 e=Conditional()
 for k in [22,21]:
  start=time.monotonic();ix=collections.Counter();eff=collections.Counter();desc=[];unresolved=[];size=[]
  masks=list(map(int,(ROOT/'survey'/f'sample{k}.txt').read_text().split()))
  assert len(masks)==len(set(masks))==400
  out=ROOT/'survey'/f'sample{k}-proofs.jsonl.gz'
  with gzip.open(out,'wt',encoding='utf-8',compresslevel=3) as dst:
   for j,m in enumerate(masks):
    z=find(m,e.s);cap=z['suffix_cap'];ix[cap]+=1;target=40-k
    if cap<=target:
        dst.write(json.dumps([m,'p',z],separators=(',',':'))+'\n');size.append(1)
    else:
        try:t=e.run(m,target,limit=2000)
        except (TimeoutError,ValueError) as ex:unresolved.append([m,str(ex)]);continue
        stats=verify(t,m,target,e.s.rows);eff.update(stats);size.append(stats['leaves'])
        desc.append([m,stats['leaves'],stats['splits']])
        dst.write(json.dumps([m,'t',t],separators=(',',':'))+'\n')
    if j%100==99:print(k,j+1,ix,eff,flush=True)
  info={'prefix_size':k,'population':json.loads((ROOT/'survey'/f'size{k}-count.json').read_text())['patterns'],
   'sample_selection':'The 400 numerically lowest SplitMix64 hashes of all enumerated masks.',
   'sample_size':len(masks),'initial_suffix_caps':ix,'target_suffix':40-k,'refined':len(desc),
   'refinement_effort':eff,'unresolved':unresolved,'max_leaves_per_mask':max(size),
   'worst':sorted(desc,key=lambda x:-x[1])[:5],'elapsed_seconds':round(time.monotonic()-start,3)}
  (ROOT/'survey'/f'sample{k}-report.json').write_text(json.dumps(info,indent=2)+'\n')
  print(json.dumps(info),flush=True)
