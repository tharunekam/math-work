"""Count the certified Frobenius congruences outside the W23 agreement bound."""
from math import gcd

def excluded_before(n,d):
    for m in range(1,n+1):
        if n%m:continue
        N=(1<<m)-1
        for j in range(m):
            h=gcd(d-(1<<j),N)
            if h*(h+1)>4*N:return True
    return False

for h,n in [(89,22),(117,12),(451,20),(2169,24)]:
    N=(1<<n)-1
    residues={pow(2,j,h) for j in range(n)}
    seen=set();total=old=0
    for d0 in residues:
        for d in range(d0,N,h):
            if d in seen or gcd(d,N)!=1:continue
            e=d
            while e not in seen:seen.add(e);e=2*e%N
            total+=1;old+=excluded_before(n,d)
    print(h,n,total,old,total-old,flush=True)
