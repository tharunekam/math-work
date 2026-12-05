"""Seek a six-root certificate as soon as either a full or partial specialization gives one."""
from pathlib import Path
from math import gcd,lcm
from collections import Counter
import argparse,json,runpy
ROOT=Path(__file__).resolve().parent
S=runpy.run_path(str(ROOT/'split-constants.py'))
def certify(d,hs):
    D=S['derivative_poly'](d);o=S['order'](d);G=o;wits=[];tests=[];kbest=0;W=None
    for h in hs:
        P=S['compose'](h,D)
        if S['pgcd'](P,S['deriv'](P))!=1:continue
        factors=Counter(S['ddf'](P));e=h.bit_length()-1
        tests.append((h,e,factors));s=lcm(*factors);g=gcd(G,s)
        if g<G:
            G=g;wits.append(dict(h=hex(h),degrees=dict(sorted(factors.items())),lcm=s,bound=G))
        if 2%G==0:
            kbest=d-1;W=None;break
        for t,e,F in tests:
            sel={i:v for i,v in F.items() if 2%gcd(i,G)==0}
            k=sum(i*v for i,v in sel.items())//e
            if k>kbest:
                kbest=k;W=dict(h=hex(t),degree=e,selected=dict(sorted(sel.items())),extension=lcm(*sel),lower=k)
        if kbest>=6:break
    row=dict(d=d,zero=o,bound=G,witnesses=wits,even_lower=kbest)
    if 2%G:row['partial']=W
    return row
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--min',type=int,default=257);p.add_argument('--max',type=int,default=511);p.add_argument('--h-degree',type=int,default=5);a=p.parse_args()
    hs=list(S['inputs'](a.h_degree));rows=[]
    for d in range(a.min,a.max+1,2):
        if d%3==0:continue
        r=certify(d,hs);rows.append(r)
        print(d,r['bound'],r['even_lower'],flush=True)
        (ROOT/f'fixed-cores-{a.min}-{a.max}.json').write_text(json.dumps(rows,separators=(',',':'))+'\n')
