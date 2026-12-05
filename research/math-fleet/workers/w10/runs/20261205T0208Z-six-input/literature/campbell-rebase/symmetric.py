"""Opposite source point on the same quadratic twist gives a guaranteed branch."""
from math import gcd,lcm
from fractions import Fraction as Q
from itertools import combinations
from collections import Counter
import json,argparse
from rebase import data,charts,yr,normalize,build
def search(k,H,den,one):
    st=Counter();records=[];seen=set()
    for abc in combinations(range(1,k+1),3):
        if gcd(*abc)!=1:continue
        if one and abc[0]!=1:continue
        xs=[-i for i in reversed(abc)]+list(abc);st['shapes']+=1
        for q in range(1,den+1):
            for p in range(1,H+1):
                if gcd(p,q)>1 or p in {a*q for a in abc}:continue
                origin=Q(p,q);vs=[1/(x-origin) for x in xs];o=min(vs);vs=[z-o for z in vs]
                L=lcm(*(v.denominator for v in vs));vv=[int(z*L) for z in vs];g=gcd(*vv)
                marks=tuple(sorted(v//g for v in vv));sig=(-1/(2*origin)-o)*Q(L,g)
                st['origins']+=1;kern=data(marks)
                if not kern[4]:st['degenerate']+=1;continue
                root=yr(marks,sig);assert root
                for rho,rs in charts(marks,kern,sig,root):
                    key=(marks,rho)
                    if key in seen:continue
                    seen.add(key);st['split']+=1
                    cnt,hits=normalize(rs,marks)
                    st.update(cnt);st['hits']+=len(hits)
                    mdl=build(marks,str(rho),list(map(str,rs)))
                    mdl['xs']=list(map(str,mdl['xs']))
                    records.append(dict(pqr=abc,sigma=str(origin),model=mdl,normalized=cnt,hits=hits))
    return dict(M=k,H=H,den=den,firstOne=one,counts=dict(st),split=records)
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('k',type=int);a.add_argument('H',type=int);a.add_argument('den',type=int);a.add_argument('--one',action='store_true');r=a.parse_args()
    print(json.dumps(search(r.k,r.H,r.den,r.one),separators=(',',':')))
