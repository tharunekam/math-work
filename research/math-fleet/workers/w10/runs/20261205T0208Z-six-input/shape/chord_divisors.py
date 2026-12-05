"""Every direct secant-integrality candidate on a fixed signed-label family."""
from functools import lru_cache
from fractions import Fraction as F
from itertools import combinations,product
from math import gcd,prod,isqrt
from pathlib import Path
from collections import Counter
import json,sys
from verify_shape28 import join
from sympy import factorint
HERE=Path(__file__).resolve().parent
OLD=HERE.parents[1]/'mo511399'/'three-pair-sums'
@lru_cache(maxsize=65536)
def fac(n):return dict(factorint(n))
def divisors(f):
    a=[1]
    for p,e in f.items():a=[q*p**l for q in a for l in range(e+1)]
    return a
def original_sorts(abc,xs):
    g=gcd(*abc);return sorted(x//g for x in abc),sorted(x*g for x in xs)
def run_shape(K,M,report):
    G=M*gcd(K[1]-K[0],K[2]-K[0]);assert G>0
    choices=[]
    for i,k in enumerate(K):
        a,b=[z for z in K if z!=k]
        const=M*(b-a)*((b+a)*k-a*b)
        if not const:continue
        facs=fac(G).copy()
        for t in (M,abs(b-a),abs((b+a)*k-a*b)):
            for p,e in fac(t).items():facs[p]=facs.get(p,0)+2*e
        size=prod(e+1 for e in facs.values())
        choices.append((size,i,facs))
    assert choices
    _,i,facs=min(choices,key=lambda p:p[0])
    t,L=(0,1)
    for k in K:
        j=join(t,L,M*k,k*k)
        if j is None:return []
        t,L=j
    Dmin=max(M*k+k*k for k in K)
    Ki=K[i]
    findings=[]
    for ai in divisors(facs):
        d=M*Ki+Ki**2*ai
        if d<Dmin or (d-t)%L:continue
        abc=[(d-M*k)//(k*k) for k in K]
        g=gcd(*abc)
        normal=[a//g for a in abc]; a,b,c=normal
        if len(set(normal))!=3:continue
        if ((a+b+c)**2-4*(a*b+a*c+b*c))%(a*b*c):continue
        report['VietaCandidates']+=1
        x0=g*4*d//(M*M)
        pair=[]
        for t,k in enumerate(K):
            raw=(sum(K)-k)//M
            if raw>0:
                single=1+abc[t]*raw
                if isqrt(single)**2==single:pair.append(raw*g)
        if len(pair)<2:continue
        report['twoPairVietaModels']+=1
        P=lambda x:isqrt((1+a*x)*(1+b*x)*(1+c*x))
        cert={x:P(x) for x in [x0]+pair}
        assert all(y*y==(1+a*x)*(1+b*x)*(1+c*x) for x,y in cert.items())
        for x,y in combinations(pair,2):
            for sg in [-1,1]:
                m=F(cert[x]-sg*cert[y],x-y)
                new=(m*m-(a*b+a*c+b*c))/(a*b*c)-x-y
                if new.denominator==1 and new>0 and new not in cert:
                    z=int(new); ordinate=P(z)
                    assert ordinate**2==(1+a*z)*(1+b*z)*(1+c*z)
                    cert[z]=ordinate;report['newChordMarks']+=1
        findings.append(dict(K=K,M=M,d=d,abc=sorted(normal),pair=pair,allmarks=cert))
    return findings
def main():
    mode=sys.argv[1]
    if mode=='seeds':
        scopes={(M,tuple(sorted(K))) for r in json.loads((OLD/'seed-models.json').read_text()) for M,d,K,mask in r['sources']}
        scopes.add((1,(3,67,84)))
    else:
        H=int(mode)
        def gen():
            for K in combinations([k for k in range(-H,H+1) if k],3):
                if gcd(*K)!=1 or sum(1 for k in K if sum(K)>k)<2:continue
                for M in (1,2):
                    if M==2 and any(k%2==0 for k in K):continue
                    t,L=0,1
                    for k in K:
                        c=join(t,L,M*k,k*k)
                        if c is None:break
                        t,L=c
                    else:yield M,K
        scopes=gen()
    report=Counter(); positives=[]
    for M,K in scopes:
        report['shapes']+=1
        positives.extend(run_shape(K,M,report))
    print(json.dumps(dict(scope=mode,all_heights=True,counts=report,models=positives),indent=2))
if __name__=='__main__':main()
