"""Pick six source marks in two orbits of Mobius x -> 1/(1-x), cyclic of order three."""
from math import gcd,lcm
from fractions import Fraction as Q
from itertools import combinations
from collections import Counter
import json,argparse
from rebase import data,charts,yr,normalize,build
def orbit(v):
    a=1/(1-v);b=1/(1-a);assert 1/(1-b)==v
    return v,a,b
def run(K,H,D):
    orbitset=sorted({tuple(sorted(orbit(Q(m,n)))) for n in range(1,D+1) for m in range(n+1,K+1) if gcd(m,n)==1})
    origins=[Q(m,n) for n in range(1,D+1) for m in range(n+1,H+1) if gcd(m,n)==1]
    st=Counter();out=[]
    for left,right in combinations(orbitset,2):
        xs=tuple(sorted(left+right));assert len(set(xs))==6;st['shapes']+=1
        for s in origins:
            if s in xs:continue
            st['origins']+=1;V=[1/(x-s) for x in xs];o=min(V)
            V=[z-o for z in V];L=lcm(*(z.denominator for z in V));U=[int(z*L) for z in V];g=gcd(*U)
            marks=tuple(sorted(z//g for z in U));k=data(marks)
            if not k[4]:st['degenerate']+=1;continue
            seen=set()
            for tau in orbit(s)[1:]:
                sig=(1/(tau-s)-o)*Q(L,g);y=yr(marks,sig)
                assert y
                st['knownRational']+=1
                for rho,rs in charts(marks,k,sig,y):
                    if rho in seen:continue
                    seen.add(rho);st['split']+=1;cnt,hits=normalize(rs,marks);st.update(cnt);st['hits']+=len(hits)
                    M=build(marks,str(rho),list(map(str,rs)));M['xs']=list(map(str,M['xs']))
                    out.append(dict(source=list(map(str,xs)),s=str(s),model=M,normal=cnt,hits=hits))
    return dict(K=K,H=H,D=D,orbits=len(orbitset),counts=dict(st),split=out)
if __name__=='__main__':
    a=argparse.ArgumentParser()
    for n in ['k','h','d']:a.add_argument(n,type=int)
    z=a.parse_args();print(json.dumps(run(z.k,z.h,z.d),separators=(',',':')))
