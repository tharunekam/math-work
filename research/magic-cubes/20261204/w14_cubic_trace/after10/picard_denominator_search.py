"""Enumerate positive third columns of the two Picard strips by denominator."""
from fractions import Fraction as F
from functools import reduce
from itertools import combinations
from math import gcd,isqrt,lcm
import argparse
from sympy import divisors,factorint,integer_nthroot
from picard_corner_search import models,add,roots

def integer_rows(t):
    d,a,b=models(t);w=add(a,b)
    rs=[roots(P,d) for P in [a,b,w]]
    rs=[list(x) if min(x)>0 else [-x[1],-x[0]] for x in rs]
    if any(min(x)<=0 for x in rs):raise ValueError("missing positive orientation")
    l=lcm(*(v.denominator for x in rs for v in x))
    rs=[[int(v*l) for v in x] for x in rs];g=reduce(gcd,sum(rs,[]))
    rs=sorted([sorted(v//g for v in x) for x in rs])
    assert len(set(sum(rs,[])))==6 and len({u**3-l**3 for l,u in rs})==1
    return rs

def search(rows,cap):
    # Cost and size are determined by a single pair of rows.
    def entry(i,j):
        n=rows[j][0]**3-rows[i][0]**3
        return len(divisors(n)),n,i,j
    _,delta,i,j=min(entry(i,j) for i,j in combinations(range(3),2))
    k=3-i-j
    inertcap=int(integer_nthroot(27*delta,6)[0])
    bound=max(inertcap,cap)
    primes=[[] for a in range(bound+1)]
    for p in range(2,bound+1):
        if primes[p]:continue
        for b in range(p,bound+1,p):
            v=b;q=1
            while v%p==0:v//=p;q*=p
            primes[b].append((p,q))
    ds=list(map(int,divisors(delta))); hits=[]; num=0
    for b in range(1,bound+1):
        split=[q for p,q in primes[b] if p%3==1]
        if b>cap and split:continue
        us=[b]
        for q in split:us+=[u//q for u in us]
        b3=b**3; n=delta*b3
        for u in us:
            # Primes contributing to u have equal leading residues, all others differ.
            c=u**3//(3 if u%3==0 else 1)
            last=b//u
            for d0 in ds:
                h=c*d0
                if h**3>=n:break
                if gcd(last,h)!=1:continue
                num+=1
                s2,rem=divmod(4*(n//h)-h*h,3)
                if rem:continue
                s=isqrt(s2)
                if s*s!=s2 or (s-h)%2:continue
                x=(s-h)//2;y=(s+h)//2
                if x<=0 or gcd(x,b)>1:continue
                assert y**3-x**3==n
                z3=x**3+(rows[k][0]**3-rows[i][0]**3)*b3
                if z3<=0:continue
                z,yes=integer_nthroot(z3,3)
                if yes:
                    col=[0]*3;col[i],col[j],col[k]=x,y,int(z)
                    hits.append((b,col))
    return (i,j),delta,inertcap,num,hits

if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('t',type=F);parser.add_argument('cap',type=int);args=parser.parse_args()
    rs=integer_rows(args.t)
    pair,delta,cap,n,hits=search(rs,args.cap)
    print("t",args.t,"primitive tested rows",rs,"selected pair",pair,"difference",delta)
    print("arbitrary denominator cap",args.cap,"all-inert denominator bound",cap,"discriminant tests",n)
    print("all positive columns",hits)
