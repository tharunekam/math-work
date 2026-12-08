from math import prod
from fractions import Fraction as F
from pathlib import Path
from collections import Counter
from trace import trace
import json

def sweep(d):
    c=d['config'];tar=F(4196191,4194304);base=F(*c['base'])
    tcs={i['L']:F(*i['value']) for i in d['termCaps']}
    hist=Counter();required=set();allfull=set();expansion=0
    for n in d['nodes']:
        kind=n['kind']
        if kind=='lower':continue
        cap=d['caps'][n['capacity']]; L=n['L']; tags=n['tags'];cs=cap['slabs']
        allfull.update(cs)
        if kind=='children':
            required.add(cs[0]);expansion+=1;continue
        bound=tar/(F(*n['ratio'])*base*tcs[L])
        minDonor={q:2*q*min(L,c['Z'])-1 for q in tags}
        for k in range(7):
            floors=[max(L,2*q-1,min((1<<k)*L,minDonor[q])) for q in tags]
            if prod((F(x+1,x-1) for x in floors),start=F(1))<bound:
                hist[k]+=1;required.update(cs[:k]);break
            assert k<6,n
            for p,v in d['slabs'][cs[k]]['pairs']:
                if v>1:
                    q=min(q for q in tags if v%q==0);minDonor[q]=min(minDonor[q],p)
    return hist,len(required),len(allfull),expansion

if __name__=='__main__':
    root=Path(__file__).resolve().parent
    hist=Counter();needed=full=ex=0
    for i,row in enumerate(json.loads((root/'reference.json').read_text())['rows']):
        a,b,c,e=sweep(trace(row['w'],53,row['group']!=0));hist.update(a);needed+=b;full+=c;ex+=e
        if (i+1)%25==0 or i==921:
            res=dict(rows=i+1,upper_by_horizon=dict(sorted(hist.items())),required_slabs=needed,full_slabs=full,internal_nodes=ex)
            (root/'horizon.json').write_text(json.dumps(res,indent=2)+'\n');print(res,flush=True)
