"""Certify fibres of negative exponents by squarefree specializations of a rational function."""
import argparse,json,runpy
from collections import Counter
from math import gcd,lcm
from pathlib import Path
ROOT=Path(__file__).resolve().parent
S=runpy.run_path(str(ROOT/'split-constants.py'))

def specialize(h,D,B):
    acc=1;den=1
    for j in reversed(range(h.bit_length()-1)):
        den=S['mul'](den,B);acc=S['mul'](acc,D)
        if h>>j&1:acc^=den
    return acc

def certify(s,hs):
    D=S['derivative_poly'](s);B=(D^(1<<s))<<s
    assert S['pgcd'](D,B)==1
    G=0;wits=[];tests=[];kbest=0;W=None
    for h in hs:
        P=specialize(h,D,B);e=h.bit_length()-1
        assert P.bit_length()-1==2*s*e
        if S['pgcd'](P,S['deriv'](P))!=1:continue
        factors=Counter(S['ddf'](P));tests.append((h,e,factors));l=lcm(*factors)
        g=gcd(G,l)
        if G==0 or g<G:
            G=g;wits.append(dict(h=hex(h),degrees=dict(sorted(factors.items())),lcm=l,bound=G))
        if 2%G==0:
            kbest=2*s;W=None;break
        for t,e,F in tests:
            selected={i:v for i,v in F.items() if 2%gcd(i,G)==0}
            k=sum(i*v for i,v in selected.items())//e
            if k>kbest:
                kbest=k;W=dict(h=hex(t),degree=e,selected=dict(sorted(selected.items())),extension=lcm(*selected),lower=k)
        if kbest>=6:break
    assert G>0
    row=dict(s=s,bound=G,witnesses=wits,even_lower=kbest)
    if 2%G:row['partial']=W
    return row

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--min',type=int,default=5);p.add_argument('--max',type=int,default=255);p.add_argument('--h-degree',type=int,default=5);a=p.parse_args()
    hs=list(S['inputs'](a.h_degree));rows=[]
    for s in range(a.min,a.max+1,2):
        if s%3==0:continue
        r=certify(s,hs);rows.append(r);print(s,r['bound'],r['even_lower'],flush=True)
        (ROOT/f'negative-cores-{a.min}-{a.max}.json').write_text(json.dumps(rows,separators=(',',':'))+'\n')
