from itertools import product, combinations
from math import isqrt,prod
from random import Random
import json

def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))

def split(p):
    for a in range(1,isqrt(p)+1):
        b=isqrt(p-a*a)
        if a*a+b*b==p: return a,b
    raise ValueError(p)

def signed_words(g,odd=True):
    return [v for v in product((-1,0,1),repeat=g) if any(v) and next(x for x in v if x)!=-1 and (not odd or sum(x!=0 for x in v)%2)]

def vectors(ps,choices):
    Q=prod(ps); v=[]
    for p,ch in zip(ps,choices):
        a,b=split(p);x,y=a*a-b*b,2*a*b
        if ch&1: y=-y
        if ch&2: x,y=-y,x
        v.append((x*(Q//p),y*(Q//p)))
    return Q,v

def scan(ps,choices,words):
    Q,v=vectors(ps,choices); seen={}; collisions=[]
    for w in words:
        if sum(t!=0 for t in w)==1: continue
        x=sum(t*a for t,(a,b) in zip(w,v));y=sum(t*b for t,(a,b) in zip(w,v));d=x*x+y*y
        if d in seen: collisions.append([seen[d],w,str(d)])
        elif d==Q*Q: collisions.append(['unit',w,str(d)])
        else: seen[d]=w
    return collisions

def main():
    primes=[p for p in range(5,300) if p%4==1 and prime(p)]
    rng=Random(661143); out=[]; counts={}
    for g,trials in [(4,3000),(5,7000),(6,7000),(7,4000)]:
        words=signed_words(g); counts[g]={'trials':trials,'words_per_trial':len(words)-g,'exceptional_trials':0,'collisions':0}
        for j in range(trials):
            ps=sorted(rng.sample(primes,g)); choices=[rng.randrange(4) for _ in ps]
            c=scan(ps,choices,words)
            if c:
                counts[g]['exceptional_trials']+=1;counts[g]['collisions']+=len(c)
                if len(out)<50: out.append({'ps':ps,'choices':choices,'collisions':c[:10]})
        print(g,counts[g],flush=True)
    print(json.dumps({'counts':counts,'witnesses':out},indent=2))
if __name__=='__main__':main()
