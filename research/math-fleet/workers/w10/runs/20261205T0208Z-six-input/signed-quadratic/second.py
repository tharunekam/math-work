from functools import lru_cache
import json
import gap
from gap import out,roots
fs=[json.loads(l) for l in (out.parent/'signed-interpolation/forms.jsonl').read_text().splitlines()]
src=json.loads((out/'first-gap.json').read_text());outrows=[];blocks=[];Z=[]
for f,r in zip(fs,src):
    X=f['xs'];W=r['weights'];rs={}
    for j,b1 in enumerate(r['bounds']):
        assert b1 is not None
        eps=[-1 if i and j>>(i-1)&1 else 1 for i in range(5)]
        for a in range(1,b1+1):
            if a not in rs:rs[a]=roots([1+a*x for x in X])
            sq=rs[a];num=sum(abs(w)*v[1] for w,v in zip(W,sq));b2=gap.gap(X,W,eps,sq,num)
            if b2 is None:Z.append([*r['form'],j,a])
            if b2 is None or b2>a:
                outrows.append([*r['form'],j,a,b2])
                if b2 is not None:blocks.append(b2-a)
print('residual_zero',Z,'retained rows',len(outrows),'total b',sum(blocks),'max b',max((r[-1] or 0) for r in outrows),flush=True)
(out/'second-gap.json').write_text(json.dumps(dict(rows=outrows,exceptional=Z),separators=(',',':'))+'\n')
