"""Independent peel-certificate replay; exact integer counting and Fraction."""
from fractions import Fraction
from math import gcd, lcm, isqrt
import sys
import numpy as np

def isprime(n):
    return n >= 2 and all(n%d for d in range(2,isqrt(n)+1))

def period(p):
    a,b=0,1; v=[]
    while not v or (a,b)!=(0,1):
        v.append(a); a,b=b,(a+b)%p
    return np.array(v,dtype=np.int64)

def exact_peak(p,v,g):
    # Sort the joint keys (first coset, second coset, residue).
    # A repeated key is precisely one forbidden sum fiber.
    T=len(v); d=T//g
    if d<=2: return d*d
    i=np.arange(T,dtype=np.int64)
    key=(((i[:,None]%g)*g+i[None,:]%g)*p+(v[:,None]+v[None,:]**2)%p).ravel()
    key.sort()
    cuts=np.r_[0,np.flatnonzero(key[1:]!=key[:-1])+1,len(key)]
    return int(np.max(np.diff(cuts)))

def main(B,path):
    cycles={p:period(p) for p in range(3,B+1,2) if isprime(p)}
    rem=set(cycles); groups=0
    for row in open(path):
        if row.startswith('peel '):
            cost,ps=row[5:].split(':'); cut=set(map(int,ps.split())); assert cut and cut<=rem
            L=lcm(6,*(len(cycles[p]) for p in rem-cut)); terms=[]
            for p in sorted(cut):
                g=gcd(L,len(cycles[p])); d=len(cycles[p])//g
                terms.append([p,g,d,min(d*d,(2 if g%2==0 else 4)*d)])
            total=lambda:sum((Fraction(m,d*d) for p,g,d,m in terms),Fraction(0))
            for t in terms:
                if total()<1: break
                p,g,d,m=t
                t[3]=exact_peak(p,cycles[p],g)
            assert total()<1,(row,total())
            assert Fraction(cost)<1
            rem-=cut;groups+=1
        elif row.startswith('core:'):
            assert rem==set(map(int,row[5:].split()))
    print(f'PASS independent peel replay: {len(cycles)} primes, {groups} groups, core {len(rem)}')

if __name__=='__main__': main(int(sys.argv[1]),sys.argv[2])
