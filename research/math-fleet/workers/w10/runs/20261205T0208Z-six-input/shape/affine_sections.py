"""Exhaust affine abscissas on a two-pair-mark branch of the square-anchor family."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations,product
from math import gcd,isqrt,prod
from pathlib import Path
import json
here=Path(__file__).resolve().parent
old=here.parents[1]/'mo511399'/'three-pair-sums'
def square(x):
    return x>=0 and isqrt(x.numerator)**2==x.numerator and isqrt(x.denominator)**2==x.denominator

def sections(K,marks):
    ii,jj=marks
    x1=sum(K)-K[ii];x2=sum(K)-K[jj]
    one=K[ii]-K[ii]**2/x1;two=K[jj]-K[jj]**2/x2
    choices=set([(Q(4),Q(0))])
    for k in K:
        places={one,two}|{k*l/(k+l) for l in K if l!=k and k+l}
        places.discard(k)
        for c,e in combinations(places,2):
            xp=k*k/(k-c);xq=k*k/(k-e)
            p=(xq-xp)/(e-c);q=xp-p*c
            if p:choices.add((p,q))
    results=[]
    for p,q in sorted(choices):
        odd=Counter()
        for k in K:
            disc=(q+p*k)**2-4*p*k*k
            if disc==0:continue
            if not square(disc):break
            r=Q(isqrt(disc.numerator),isqrt(disc.denominator))
            for d in ((p*k-q+r)/(2*p),(p*k-q-r)/(2*p)):odd[d]+=1
        else:
            for i,j in product(range(2), repeat=2):
                expected=Counter()
                expected[one]+=i;expected[two]+=j
                if all(odd[d]%2==expected[d]%2 for d in set(odd)|set(expected)) and square(p**3/(x1**i*x2**j)):
                    results.append((p,q,i,j));break
    return len(choices),results

def main():
    rows=json.loads((old/'seed-models.json').read_text())
    source={}; seen={}
    for r in rows:
        for M,d,ks,mask in r['sources']:
            ks=tuple(Q(k,M) for k in ks)
            selected=tuple(i for i in range(3) if mask&(1<<i))
            assert len(selected)==2
            source[ks,selected]=True
    source[(Q(3),Q(67),Q(84)),(1,2)]=True
    out=[];extras=[]
    for K,marks in source:
        n,se=sections(K,marks)
        r=dict(K=list(map(str,K)),marks=marks,candidates=n,sections=[list(map(str,s)) for s in se])
        out.append(r)
        if any((p,q)!=(Q(4),Q(0)) for p,q,*_ in se):extras.append(r)
    print(json.dumps(dict(total=len(out),candidates=sum(r['candidates'] for r in out),nontrivial=extras,all=out),indent=2))
if __name__=='__main__':main()
