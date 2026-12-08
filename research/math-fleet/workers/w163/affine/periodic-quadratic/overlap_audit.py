# Reuse exact wedge/rank implementation without running the other finite suite.
from pathlib import Path
import json
src=(Path(__file__).parent/'audit.py').read_text()
exec(src.split('counts=dict(')[0])

def f(h,r): return E(h+r)-E(r)+C(r,3)
def cy(es,h,base):
    return [x^y for x in span(es[:h]) for y in [0]+base]
counts=dict(pairs=0,aligned=0,sharp=0,strict=0,rows=0,projectedChecks=0,byH={},intersectionHistogram={})
for m in range(3,7):
    A=Model(m)
    for h in range(min(2,m-2)+1):
        n=m-h
        for j in range(100):
            r=rng.randrange(1,n+1); s=rng.randrange(1,n+1)
            es=basis(m); H=es[:h]; U=es[h:]
            u=U[:r]
            if j%3==0:
                # Coordinate-aligned cylinders with prescribed feasible overlap.
                t=rng.randrange(max(0,r+s-n),min(r,s)+1)
                v=U[:t]+U[r:r+s-t]; aligned=True
            else:
                v=[]
                for _ in range(s):
                    seen=set(span(v)); v.append(rng.choice([x for x in span(U) if x not in seen]))
                aligned=False
            t=r+s-rank(u+v)
            R=A.rows(cy(es,h,u)); S=A.rows(cy(es,h,v))
            i=rank(R)+rank(S)-rank(R+S)
            assert rank(R)==f(h,r) and rank(S)==f(h,s)
            assert E(h)<=i<=f(h,t)
            if aligned: assert i==f(h,t);counts['aligned']+=1
            counts['pairs']+=1;counts['rows']+=len(R)+len(S)
            counts['sharp']+=i==f(h,t);counts['strict']+=i<f(h,t)
            counts['byH'][h]=counts['byH'].get(h,0)+1
            counts['intersectionHistogram'][t]=counts['intersectionHistogram'].get(t,0)+1
            # Explicit parity row intersection contains all common H rows.
            HR=A.rows(span(H))
            assert rank(R+HR)==rank(R) and rank(S+HR)==rank(S)
            counts['projectedChecks']+=1
print(json.dumps(counts,sort_keys=True))
