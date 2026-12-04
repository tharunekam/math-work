"""Insert a full odd parity-transfer pattern into partial covers before optimizing holes."""
import argparse,json,random
from collections import defaultdict,Counter
from functools import lru_cache
from pathlib import Path
from adaptive_cap import merge,regroup,holes
from diagram_cap import blocked
from search_cap import HERE,candidates,goal
from upper_obstruction import enumerate_patterns

def flux(es):return sum((a%2==0)-(b%2==0) for a,b in es)
def main():
 p=argparse.ArgumentParser();p.add_argument('seeds',nargs='+');p.add_argument('--odd',type=int,default=87);p.add_argument('--per',type=int,default=6);p.add_argument('--odd-file');p.add_argument('--out',default='transfer-seeds.jsonl');p.add_argument('--minc',type=int,default=72);a=p.parse_args();odd=json.loads(Path(a.odd_file).read_text()) if a.odd_file else enumerate_patterns(list(range(1,a.odd+1,2)))[1];odd=[s for s in odd if len(s)<=8];seen=set();log=defaultdict(list)
 @lru_cache(maxsize=20)
 def tiles(C):return [(tuple(es),f) for es,f in candidates(C,[],odd,False,goal(C,None)) if f==(4 if C%2 else -4)]
 with open(HERE/a.out,'w') as out:
  for fname in a.seeds:
   for line in Path(fname).read_text().splitlines():
    d=json.loads(line);C=d['C'];base=set(map(tuple,d['edges']));
    if C<a.minc or sum(k for i,k in holes(C,base))>16:continue
    g=regroup(base);slots={s:i for i,t in enumerate(g) for a,b in t for s in [(a,0),(b,1)]};res=[]
    for t,f in tiles(C):
     cs={slots[s] for a,b in t for s in [(a,0),(b,1)] if s in slots};ez=(base-merge([g[i] for i in cs]))|set(t)
     if flux(ez)!=f:continue
     if blocked(C,ez,0):continue
     key=(C,tuple(sorted(ez)))
     if key in seen:continue
     q=sum(k for i,k in holes(C,ez));res.append((q,t,key,ez))
    res.sort(key=lambda r:r[0]);counts=Counter();n=0
    for h,t,key,ez in res:
     S=sum(t[0]);
     if key in seen or counts[S]>=2:continue
     seen.add(key);counts[S]+=1;n+=1;log[C].append(h);print(json.dumps({'C':C,'missing_in':h,'flux':flux(ez),'forced':t,'edges':sorted(ez)}),file=out)
     if n>=a.per:break
 print(json.dumps({C:{'states':len(q),'best':min(q)} for C,q in sorted(log.items())}),flush=True)
if __name__=='__main__':main()
