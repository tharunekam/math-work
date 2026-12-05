"""Project a common unknown unit exponent modulo the norm-one groups of finite fields."""
from math import gcd,isqrt
from sympy import primerange
from split_basis import Basis,group,saturation,root
from orbit_sieve import eliminate
import json,sys
def table(data,p,A,ds):
    D=data.D;k=data.k;a,b=A[:2];h=2*a*b;g=a+b;R=data.R
    elements=group(D,p);G=len(elements);ind={z:n for n,z in enumerate(elements)}
    step,*coef=[ind[z] for z in data.residues(p)];coef=[c*(R//r) for c,r in zip(coef,data.powers)]
    square={v*v%p for v in range(p)};inv=pow(h,-1,p)
    def eligible(u):
        x=(k*u-g)*inv%p
        return all(((1+a*x)*d%p in square if d%p else (1+a*x)%p==0) for a,d in zip(A,ds))
    allowed={R*j%G for j,(u,v) in enumerate(elements) if eligible(u)}
    order=G//gcd(G,step);cache={}
    def for_label(label):
        q=sum(m*c for m,c in zip(label,coef))%G
        if q not in cache:cache[q]=tuple(n for n in range(order) if (q+n*step)%G in allowed)
        return order,cache[q]
    return for_label
def run(t,j,D,limit):
    data=Basis(D);A=[1,12*t+7,12*t*t+19*t+8];a,b=A[:2];assert b-a==data.k
    classes=next(z['classes'] for z in json.loads((root/'integral-classes.json').read_bytes()) if z['t']==t)
    ds=classes[j]['squarefree'];assert a*b*ds[2]==D*isqrt(a*b*ds[2]//D)**2
    calls={label:[] for label in data.labels};proof={};used=set()
    for p in map(int,primerange(3,limit+1)):
        if (2*a*b*data.k*D)%p==0:continue
        local=table(data,p,A,ds)
        for lab,cs in list(calls.items()):
            order,rs=local(lab)
            if len(rs)==order:continue
            cs.append((p,order,rs))
            if not rs:found=([p],1)
            elif p in (97,197,397,797,1201,1699) or p==limit:found=eliminate(cs)
            else:continue
            if found:
                primes,L=found;proof[lab]=[L,primes];used.update(primes);del calls[lab]
        if p in (97,197,397) or not calls:print('LEFT',j,p,len(calls),flush=True)
        if not calls:break
    sat=saturation(data,used)
    z=dict(t=t,class_id=j,D=D,abc=A,squarefree=ds,primes=data.primes,ideal_powers=data.powers,R=data.R,
        labels=len(data.labels),proof=[[m,*proof[m]] for m in sorted(proof)],surviving=sorted(calls),saturation=sat)
    path=root/f'split-obstruction-{t}-{j}.json';path.write_text(json.dumps(z,separators=(',',':'))+'\n')
    print('SPLIT',j,len(proof),len(calls),list(calls)[:5],flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
