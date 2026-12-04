"""Find two different positive row shifts on one rational lower-root triple."""
import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import lcm
from pathlib import Path
from sympy import integer_nthroot

def iroot(x):
    n,nok=integer_nthroot(x.numerator,3);d,dok=integer_nthroot(x.denominator,3)
    assert nok and dok and x>0
    return F(n,d)
def grid(D,L,E,M):
    fac=M[0]/L[0]
    assert all(y==fac*x for x,y in zip(L,M))
    shifts=[F(0),D,E/fac**3]
    if len(set(shifts))<3:return None
    roots=[[iroot(l**3+s) for l in L] for s in shifts]
    if len({r for row in roots for r in row})<9:return 'repeated'
    scale=lcm(*(r.denominator for row in roots for r in row))
    sq=[[int(scale*roots[(i+j)%3][(i-j)%3]) for j in range(3)] for i in range(3)]
    assert len({sum(x**3 for x in row) for row in sq+list(zip(*sq))})==1
    return sq
def main():
    ap=argparse.ArgumentParser();ap.add_argument('path');ap.add_argument('--raw',action='store_true');args=ap.parse_args()
    seen={};count=Counter()
    for line in Path(args.path).read_text().splitlines():
        k,n,*terms=map(int,line.split())
        if not args.raw:
            m=terms[0]
            assert len(terms)==1+3*n+2*m
            terms=terms[1+3*n:]
            n=m
        assert len(terms)==(3 if args.raw else 2)*n
        if args.raw:
            L=[F(terms[i],terms[i+2]) for i in range(0,len(terms),3)]
            assert all(terms[i+1]**3-terms[i]**3==k*terms[i+2]**3 for i in range(0,len(terms),3))
        else:L=[F(*terms[i:i+2]) for i in range(0,len(terms),2)]
        D=F(k);L=sorted(set(L));count['twists']+=1;count['pairs']+=len(L)
        for T in combinations(L,3):
            key=T[1]/T[0],T[2]/T[0]
            for E,M in seen.get(key,[]):
                res=grid(D,T,E,M);count['collision']+=1
                if res!='repeated' and res is not None:print('WITNESS',res,flush=True)
            seen.setdefault(key,[]).append((D,T))
            count['triples']+=1
    print(dict(count),len(seen),'signatures')
if __name__=='__main__':main()
