#!/usr/bin/env python3
import argparse,json,random,time
from pathlib import Path
from h2_coefficients import evaluate_h2

def composition(total,parts,rng):
    cuts=[-1]+sorted(rng.sample(range(total+parts-1),parts-1))+[total+parts-1]
    return tuple(cuts[i+1]-cuts[i]-1 for i in range(parts))

p=argparse.ArgumentParser();p.add_argument('--dimensions',nargs='+',type=int,required=True)
p.add_argument('--samples',type=int,default=80);p.add_argument('--seed',type=int,default=12168703)
p.add_argument('--output',required=True);a=p.parse_args();rng=random.Random(a.seed)
path=Path(a.output);summaries=[]
with path.open('w') as f:
    for n in a.dimensions:
        start=time.monotonic();counts={-1:0,0:0,1:0}
        for i in range(a.samples):
            q=n if i%4==0 else rng.randrange(4,min(n,6)+1)
            levels=(1,)*n if q==n else tuple(x+1 for x in composition(n-q,q,rng))
            k=2*n-2
            if i%3==0:m=composition(k,q,rng)
            elif i%3==1:
                tail=rng.randrange(2,min(k,12)+1)
                m=(k-tail,)+composition(tail,q-1,rng)
            else:
                first=(i//3)%3
                m=(first,)+composition(k-first,q-1,rng)
            result=evaluate_h2(levels,m);result.update(seed=a.seed,sample=i)
            f.write(json.dumps(result)+'\n');f.flush();counts[result['sign']]+=1
            if result['sign']<0:
                path.with_suffix('.witness.json').write_text(json.dumps(result,indent=2)+'\n')
                print(json.dumps({'H2_COUNTEREXAMPLE':result}),flush=True)
                raise SystemExit(10)
        result={'n':n,'samples':a.samples,'sign_counts':counts,'elapsed_seconds':round(time.monotonic()-start,3)}
        summaries.append(result);path.with_suffix('.summary.json').write_text(json.dumps(summaries,indent=2)+'\n')
        print(json.dumps(result),flush=True)
