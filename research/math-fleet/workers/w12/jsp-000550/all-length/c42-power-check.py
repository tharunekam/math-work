from fractions import Fraction as Q
from itertools import product
from math import isqrt, gcd
import json

def primes(n):
    return [p for p in range(2,n+1) if all(p%d for d in range(2,isqrt(p)+1))]

def lowerlog(x):
    x=Q(x); e=0
    while x>=2:
        x/=2; e+=1
    def series(z):
        w=(z-1)/(z+1)
        return 2*sum((w**(2*j+1)/ (2*j+1) for j in range(10)),Q(0))
    return e*series(Q(2))+series(x)

z=Q(sum(10**9//(n*n) for n in range(1,1001)),10**9)
lower=sum((lowerlog(p)/ (p*(p-1)) for p in primes(1000)),Q(0))+lowerlog(z)
assert lower>Q(5,4)

def local(p,q,n):
    vals=[]
    for i in range(1,8):
        t=(n+i)%q; v=0
        while t%p==0 and p**v<q:
            v+=1; t//=p
        vals.append(v)
    a=max(vals); defect=sum(vals)-a
    for parity in ([0,1] if p**a==q else [a%2]):
        mask=sum(1<<i for i,v in enumerate(vals) if (parity if p**v==q else v%2))
        yield (a,parity,defect,mask)

ps=(2,3,5); qs=(8,9,25)
choices=[sorted(set(t for n in range(q) for t in local(p,q,n))) for p,q in zip(ps,qs)]
def deficiency(masks):
    return 7-len({tuple((mask>>i)&1 for mask in masks) for i in range(7)})

def record(table,states,defect,masks):
    d=deficiency(masks); key=(states,defect)
    table[key]=min(table.get(key,7),d)

first={}
for a in product(*choices):
    record(first,tuple(x[:2] for x in a),tuple(x[2] for x in a),tuple(x[3] for x in a))
second={}
for n in range(16*27*125):
    states=[]; defects=[]; masks=[]
    for p,cap in zip(ps,(3,2,2)):
        vals=[sum((n+i)%p**j==0 for j in range(1,cap+2)) for i in range(1,8)]
        a=max(vals)
        states.append((min(a,cap),a%2))
        defects.append(sum(vals)-a)
        masks.append(sum(1<<i for i,v in enumerate(vals) if v%2))
    record(second,tuple(states),tuple(defects),tuple(masks))
assert first==second

def compute(table):
    result={}
    for (state,d),v in table.items():
        for (state2,e),w in table.items():
            if state2!=state: continue
            r=Q(1)
            for p,x,y in zip(ps,d,e): r*=Q(p)**(y-x)
            if r<=1 or 60%(r.numerator*r.denominator): continue
            bound=max(v,w); total=bound+sum(x[1] for x in state)
            old=result.get(r,(7,10))
            result[r]=(min(old[0],bound),min(old[1],total))
    return result
out=compute(first)
ratios={Q(b,a) for a in range(1,61) for b in range(a+1,61) if gcd(a,b)==1 and 60%(a*b)==0}
assert set(out)==ratios
print(json.dumps({'log_constant_lower_floor_million':int(lower*10**6),'local_patterns':[len(x) for x in choices],'joint_states':len(first),'independent_crt_residues':16*27*125,'ratios':{str(r):{'large_odd_prime_bases':out[r][0],'all_odd_prime_bases':out[r][1]} for r in sorted(out)}},sort_keys=True,indent=2))
