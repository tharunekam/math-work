"""Exact rounded-up scalar budgets for the support-only translation argument."""
import json
from math import comb
from functools import lru_cache
import sys

def occupancy(n):
    m=n-1;r=2*m
    # S[t,k]: partitions of t ordered draws into k nonempty unlabeled boxes.
    st=[1]+[0]*m
    for t in range(r):
        st=[0]+[k*st[k]+st[k-1] for k in range(1,m+1)]
    mass=[0];fall=1
    for k in range(1,m+1):
        fall*=m-k+1
        mass.append(mass[-1]+fall*st[k])
    assert mass[m]==m**r
    return mass

def budget(n,d):
    m=n-1;r=2*m;D=n*r
    mass=occupancy(n);Lden=n**r;bins=1<<32
    num=0
    @lru_cache(None)
    def ratio(a):return comb(d,a),comb(D,a)
    for h in range(n):
        for t in range(2):
            a=2*h+t*r
            if a>d:continue
            top=2*n+2*h-2*t if h<m else 2*h-2*t
            g=min(m,(D-a)//top)
            ca,da=ratio(a)
            A=bins*comb(m,h)*Lden*ca
            B=(1<<n)*mass[g]*da
            num+=(A+B-1)//B
    return num

if __name__=='__main__':
    a,b=map(int,sys.argv[1:])
    for n in range(a,b+1):
        D=2*n*(n-1);d=D//3;units=budget(n,d)
        print(json.dumps(dict(n=n,d=d,upper_cost_units=units,one_unit_denominator=2**32,
              passed=units<=2**32)),flush=True)
