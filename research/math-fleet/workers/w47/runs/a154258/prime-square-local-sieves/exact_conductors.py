"""Certify all sharp 19-rough residual conductors without an array of input residues."""
from collections import Counter
from math import gcd, prod
from pathlib import Path
import json, sys

def shifts(bound):
    f=[0,1]
    while f[-1] <= bound: f.append(f[-2]+f[-1])
    return sorted({f[i]+f[j]**2 for i in range(2,len(f)) for j in range(2,len(f))
                   if (i%3 or j%3) and f[i]+f[j]**2<=bound})

def classes(available, primes, target):
    calls=0
    def descend(S,i,a,m):
        nonlocal calls
        calls+=1
        cost=sum(max(Counter(h%p for h in S).values(),default=0) for p in primes[i:])
        if len(S)-cost>=target: return []
        if i==len(primes): return [a]
        q=primes[i]
        inv=pow(m,-1,q)
        bad=[]
        for r in range(q):
            b=a+m*((r-a)*inv%q)
            bad.extend(descend([h for h in S if h%q!=r],i+1,b,m*q))
        return bad
    result=sorted(descend(available,0,0,1))
    return result,calls

def run(record):
    ps=record["primes"]; M=prod(ps)
    out=[]
    for row in record["rows"]:
        k,T=row["k"],row["T"]
        S=shifts(T)
        assert S[-1]==T
        before,n1=classes(S[:-1],ps,k)
        after,n2=classes(S,ps,k)
        assert before==sorted(row["extremal_examples"]) and len(before)==row["extremal_count"]
        assert not after
        last=-1;last_set=[]
        for n in range(5,T+3):
            valid=[h for h in S if h<=n-3 and gcd(n-h,M)==1]
            if len(valid)<k: last=n;last_set=valid
        assert [last+1,last_set]==[row["conductor"],row["last_bad_shifts"]]
        out.append({"k":k,"T":T,"conductor":last+1,"classes_before":before,
                    "nodes_before":n1,"nodes_at":n2,"last_bad_valid_shifts":last_set})
    return out

if __name__=="__main__":
    print(json.dumps(run(json.loads(Path(sys.argv[1]).read_text())),indent=2))
