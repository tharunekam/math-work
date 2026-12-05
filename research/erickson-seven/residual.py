from collections import defaultdict,Counter
from pathlib import Path
import json
p=Path(__file__).parent
gaps={2,4,5,8,9,11,16,17,19,23,26,27,29,32,35,40,43,46,48,51,53,59,65,68,71,73,79,86,87,90,95,110,113,123,135,138,156,164,177,192,205}
want={(c,m) for c in range(4,208) for m in ({x+1 for x in gaps}|{x+2 for x in gaps}) if m<c
      and all(m-s not in gaps or c-s in gaps for s in (1,2))}
assert len(want)==1349
req=defaultdict(set)
for c,m in want:req[c].add(m)
candidates=defaultdict(set)
for n in ['models.txt','tail-models.txt']:
    for l in (p/n).read_text().splitlines():
        c,m,*w=map(int,l.split());candidates[c].add(tuple(w))
out=[]
for c,ms in sorted(req.items()):
    rest=set(ms);opts=[]
    for params in sorted(candidates[c]):
        a,b,d,*modes=params
        def count(f,n):return n if f==2 else int(f==1 and n>0)
        ds=[[count(modes[2*i],j*(j-1)//2)+count(modes[2*i+1],j) for j in range(n+1)] for i,n in enumerate((a,b,d))]
        vals={1+ds[0][x]+ds[1][y]+ds[2][z]+count(modes[6],x*y)+count(modes[7],x*z)+count(modes[8],y*z) for x in range(a+1) for y in range(b+1) for z in range(d+1)}
        assert max(vals)==c
        opts.append((params,ms-vals))
    while rest:
        w,f=max(opts,key=lambda q:(len(q[1]&rest),-((q[0][0]+1)*(q[0][1]+1)*(q[0][2]+1)),-sum(q[0][:3]),q[0]))
        good=sorted(f&rest);assert good;rest-=set(good)
        out.append(dict(c=c,sizes=w[:3],modes=w[3:],forbidden=good))
(p/'residual-models.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
print('pairs,c,models=',len(want),len(req),len(out),'patterns=',sum((q['sizes'][0]+1)*(q['sizes'][1]+1)*(q['sizes'][2]+1) for q in out))
