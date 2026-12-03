"""Reconstruct rank-four startup multisets and stage budgets independently."""
from fractions import Fraction
from functools import lru_cache
import hashlib
import json
import sys
from pathlib import Path
import four_digit_catalog as gen
from tight_height4 import get,base,dep
from three_digit_catalog import allowance
here=Path(__file__).resolve().parent
rooms,margin=get()
assert rooms[8]<1
# Recheck the backward recurrence as a maximum of unrolled prefix costs.
si=json.loads((dep/'height4_dual_rows.json').read_bytes())
bi=json.loads((here/'height4-bulk.json').read_bytes())
widths={j:32 if j<=16 else 64 for j in range(7,20)}
widths.update({j:w for j,w,*_ in si+bi['dualRows']})
for j in range(7,36):
    prefix=Fraction()
    possible=[]
    for i in range(j,36):
        prefix+=Fraction(widths[i]+6,1<<i)
        possible.append(prefix+margin[i])
    possible.append(prefix+rooms[36])
    assert rooms[j]==max(possible)
def bits(v):
    out=[]
    while v:
        p=v&-v
        out.append(p);v-=p
    return out
def dyadic(v):return v>0 and v&(v-1)==0
def change(x,b):
    assert x>=0
    return [b]*(x//b)+bits(x%b)
def grade(h,p,s,B,A,n):
    assert n>=B and dyadic(p) and (1<<h)*p<=B
    if h<=2:return
    j=s-(p.bit_length()-1)
    if h==3:
        assert j>=7
        charge=allowance(j)
    else:
        assert h==4 and j>=7
        charge=rooms[min(j,36)]
    assert Fraction(2*A-n,B)>charge
def verify(s,u,w):
    B=1<<s;A=B+u
    def check(v,z):
        name,mask,n=v
        if name=='Z':assert z is True
        if name=='B+B':assert z is False
        assert all(dyadic(p) and p<B for p in mask) and len(set(mask))==len(mask)
        starts={'B':[B],'A':[A],'Z':[2*B],'B+B':[B,B]}
        cand=starts[name][:]
        for p in sorted(mask,reverse=True):
            x=sum(cand)
            assert p not in cand and (1<<len(cand))*p<=x
            grade(len(cand),p,s,B,A,x+p)
            cand.append(p)
        assert sum(cand)==n and A<=n<2*A
        alternatives=[change(n,B),[A]+change(n-A,B)]
        if z is True and n>=2*B:alternatives.append([2*B]+change(n-2*B,B))
        assert any(sum(t)==n and len(t)<=len(cand) and sorted(t)!=sorted(cand) for t in alternatives)
    typ=w[0]
    if typ=='forward':
        assert w[1]==A;grade(len(bits(u)),1,s,B,A,A)
    elif typ=='complement':
        P=1<<u.bit_length();assert w[1]==B+P;grade(len(bits(P-u)),1,s,B,A,B+P)
    elif typ=='unconditional':check(w[1],None)
    else:
        assert typ=='split2B';check(w[1],True);check(w[2],False)
if __name__=='__main__':
    rr=[]
    for s in map(int,sys.argv[1:]):
        r,ws=gen.run(s)
        for u,w in ws.items():verify(s,u,w)
        assert sorted([*ws,*r['survivors']])==list(range(1,1<<s,2))
        r['witnessSHA256']=hashlib.sha256(json.dumps(ws,sort_keys=True,separators=(',',':')).encode()).hexdigest()
        rr.append(r);print(s,len(ws),len(r['survivors']),flush=True)
    rec={'status':'independent startup-multiset verification under the paper and executable rank-four corridor','generatorSHA256':hashlib.sha256((here/'four_digit_catalog.py').read_bytes()).hexdigest(),'roomSHA256':hashlib.sha256((here/'height4-tight-room.json').read_bytes()).hexdigest(),'records':rr,'leanChecked':False,'rootSolved':False}
    (here/'four-digit-check.json').write_text(json.dumps(rec,indent=2)+'\n')
