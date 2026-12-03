"""Enumerate first-gap contradictions from rank-three and rank-four corridor bounds."""
from functools import lru_cache
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from collections import Counter
import hashlib
import json
import sys
from three_digit_catalog import allowance
from tight_height4 import get
ROOM4,_ = get()
here=Path(__file__).resolve().parent

def safe3(s,q,n,B,A):
    j=s-q.bit_length()+1
    if j<7:return False
    x=allowance(j)
    return (2*A-n)*x.denominator>B*x.numerator

def safe4(s,q,n,B,A):
    j=s-q.bit_length()+1
    if j<7:return False
    t=ROOM4[min(j,36)]
    return (2*A-n)*t.denominator>B*t.numerator

def qualifies(s,C,zbase,n,mask,B,A):
    # Certify a prescribed predecessor by adjoining larger digits first.
    # A failed earlier augmentation at height <= 2 is already impossible.
    anchor_size=2 if zbase else 1
    x=C
    for i,p in enumerate(reversed(mask)):
        h=anchor_size+i
        if (1<<h)*p>B:return False
        x+=p
        if h==3 and not safe3(s,p,x,B,A):return False
        if h==4 and not safe4(s,p,x,B,A):return False
    return True

def run(s):
    B=1<<s;powers=[1<<i for i in range(s)]
    vals=[(sum(t),t) for j in range(5) for t in combinations(powers,j)]
    def one(u):
        A=B+u
        def rays(d,n):
            h=d.bit_count()
            return h<=2 or (h==3 and safe3(s,1,n,B,A)) or (h==4 and safe4(s,1,n,B,A))
        if rays(u,A):return ['forward',A]
        p=1<<u.bit_length()
        if rays(p-u,B+p):return ['complement',B+p]
        def branch(z):
            base=[('B',B),('A',A)]
            if z is True:base.append(('Z',2*B))
            if z is False:base.append(('B+B',2*B))
            for name,C in base:
                zbase=name=='B+B'
                for m,t in vals:
                    if zbase and len(t)>3:break
                    n=C+m
                    if n<A or n>=2*A:continue
                    if name=='A':
                        alt=n//B+(n%B).bit_count()
                        if z is True and n>=2*B:
                            alt=min(alt,1+((n-2*B)%B).bit_count())
                    else:
                        v=n-A
                        alt=1+v//B+(v%B).bit_count()
                    if alt>1+int(zbase)+len(t):continue
                    if qualifies(s,C,zbase,n,t,B,A):return [name,list(t),n]
            return None
        b=branch(None)
        if b:return ['unconditional',b]
        a=branch(True)
        if a is None:return None
        b=branch(False)
        return ['split2B',a,b] if b is not None else None
    ws={u:one(u) for u in range(1,B,2)}
    unknown=[u for u,v in ws.items() if v is None]
    succ={u:v for u,v in ws.items() if v is not None}
    return dict(s=s,tested=B//2,excluded=len(succ),survivors=unknown),succ
if __name__=='__main__':
    ss=list(map(int,sys.argv[1:])) or list(range(11,15))
    out=[]
    for s in ss:
        record,ws=run(s)
        record['witnessSHA256']=hashlib.sha256(json.dumps(ws,sort_keys=True,separators=(',',':')).encode()).hexdigest()
        out.append(record)
        print(s,record['excluded'],len(record['survivors']),record['survivors'][:20],flush=True)
    (here/'four-digit-catalog.json').write_text(json.dumps(out,indent=2)+'\n')
