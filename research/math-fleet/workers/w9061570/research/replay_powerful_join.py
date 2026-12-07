"""Independent enumeration with integer inequalities and a separate suffix congruence join."""
import json
from math import prod
from pathlib import Path
from fractions import Fraction
from meet_factors import search
from powerful_width import is_prime

def D(p):return 10**len(str(p))

def verify(a,upto,small,ratio,named):
    ps=[p for p in range(37,upto+1) if is_prime(p)]
    qs=[p for p in ps if p>=41]
    term=max(Fraction(10*D(q),q**a) for q in qs)
    gain_tail=[prod(max(Fraction(1),Fraction(10*D(p),p**2))for p in small[i:])for i in range(len(small)+1)]
    left=[]
    def lp(i,x,n,d):
        if d*gain_tail[i]*term<=n:return
        if i==len(small):
            left.append((n,x,len(str(x)) if x else 0));return
        p=small[i]
        lp(i+1,x,n,d)
        for e in range(2,100):
            k=D(p)*D(e)
            if n*p**e>=d*k*gain_tail[i+1]*term:
                if e>=10:break
                continue
            lp(i+1,x*k+p*D(e)+e,n*p**e,d*k)
    lp(0,0,1,1)
    totals=0;joins=0;all_hits=[];rows=[]
    for q in qs:
        suffix=[];num=ratio.numerator*10*D(q);den=ratio.denominator*q**a
        def choose(i,N,C,M):
            if N*den>=M*num:return
            suffix.append((N*q**a,C*D(q)*10+q*10+a,len(str(M*D(q)*10))-1))
            for j in range(i,len(ps)):
                p=ps[j]
                if p>=q:break
                mul=D(p)*10
                for e in (2,3):
                    if N*p**e*den < M*mul*num:
                        choose(j+1,N*p**e,C*mul+p*10+e,M*mul)
        choose(0,1,0,1)
        hits,observed=search(left,suffix)
        all_hits.extend(hits);joins+=observed;totals+=len(suffix);rows.append([q,len(suffix),observed,len(hits)])
    original=json.loads(Path(named+'-powerful-classification.json').read_text())
    assert [r[1]for r in rows]==[r[1]for r in original['per_terminal_prime']]
    assert all_hits==original['exact_fixed_points']
    return dict(independent_prefix_configurations=len(left),suffix_configurations=totals,coarse_matches=joins,
                exact_fixed_points=all_hits,per_prime=rows)
G=Fraction(10**27,402245102011858274169)
common=[3,7,11,13,17,19,23,29,31]
r={}
for args in [(3,463,common,G/250,'odd'),(4,207,[2,*common],3*G/40,'even-four')]:
    r[args[-1]]=verify(*args);print(args[-1],{k:v for k,v in r[args[-1]].items()if k!='per_prime'},flush=True)
Path('powerful-terminal-independent.json').write_text(json.dumps(r,indent=2)+'\n')
