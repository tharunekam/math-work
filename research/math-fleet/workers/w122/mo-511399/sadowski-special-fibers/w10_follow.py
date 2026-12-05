"""Exact third-factor projection for the new four-input-construction seeds."""
from math import isqrt,prod
from pathlib import Path
import json,sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'mixed-pell-quartic'))
from pell_fibers import factors,squarefree_choices,records


def root_count(n,p,e):
    t=0
    while t<e and n%p==0:
        t+=1
        n//=p
    if t==e:
        return p**(e//2)
    if t%2:
        return 0
    f=e-t
    if p==2:
        base=1 if f==1 else int(n%4==1)*2 if f==2 else int(n%8==1)*4
    else:
        base=2*int(pow(n,(p-1)//2,p)==1)
    return base*p**(t//2)


def plan(abc):
    plans=[]
    for i,c in enumerate(abc):
        a,b=[v for v in abc if v!=c]
        k=b-a
        kfac=factors(k)
        support=factors(abs((a-c)*(b-c)))
        cpf=factors(c)
        ds=[d for d in squarefree_choices(support)
            if all((p==2 and d%2) or (p>2 and pow(d,(p-1)//2,p)==1) for p in cpf)]
        streams=sum(prod(1+sum(root_count(a*b*d,p,2*j) for j in range(1,e+1))
                         for p,e in kfac.items()) for d in ds)
        plans.append((streams,a,b,c,kfac,ds))
    return min(plans,key=lambda z:z[0])


def search(abc,bound,limit):
    n,a,b,c,kfac,ds=plan(abc)
    row=dict(abc=abc,base=[a,b,c],estimatedStreams=n,classes=len(ds))
    if n>limit:
        return {**row,'status':'budget_skipped'}
    out={}
    norm=0
    for d in ds:
        for U,V in records(a*b*d,b-a,kfac,2*a*b*bound+a+b):
            norm+=1
            x,s=divmod(U-a-b,2*a*b)
            if s or not 1<=x<=bound:
                continue
            w,r=divmod(1+c*x,d)
            if r or isqrt(w)**2!=w:
                continue
            y2=prod(1+v*x for v in abc)
            y=isqrt(y2)
            assert y*y==y2
            out[x]=y
    return {**row,'status':'completed','bound':str(bound),'norms':norm,'marks':sorted(out.items())}


if __name__=='__main__':
    seeds=json.load(open('seed-models.json'))
    excluded={tuple(v) for v in json.load(open('prior-overlaps.json'))}
    for seed in seeds:
        if tuple(seed['abc']) in excluded:
            continue
        z=search(seed['abc'],10**int(sys.argv[1]),int(sys.argv[2]))
        if z['status']=='completed':
            got=dict(z['marks'])
            assert all(got[int(x)]==y for x,y in seed['marks'].items())
        print(json.dumps(z),flush=True)
