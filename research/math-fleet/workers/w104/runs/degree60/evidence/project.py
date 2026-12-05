from functools import reduce
from math import gcd,lcm

def orbit(d,n):return {(d<<i)%(2**n-1) for i in range(n)}
def standard(n):
    h=n//2;M=2**n-1;out={M-1}
    if h%2:
        for k in range(1,h):
            if gcd(k,n)==2:out.update((2**k+1,2**(2*k)-2**k+1))
    elif h%4==2:out.add(2**h+2**(h//2)+1)
    out.update([pow(x,-1,M) for x in out]);return {min(orbit(x,n)) for x in out}

def crt(a,m,b,n):
    g=gcd(m,n)
    if (a-b)%g:return None
    return (a+m*((b-a)//g*pow(m//g,-1,n//g)%(n//g)))%lcm(m,n)

def project(base_candidates):
    local={n:set.union(*(orbit(d,n) for d in standard(n))) for n in (12,20)}
    for s in sorted(base_candidates):
        cs={n:{d%(2**(n//2)+1) for d in local[n] if (d-s)%(2**(n//2)-1)==0} for n in local}
        rs={x for u in cs[12] for v in cs[20] if (x:=crt(u,65,v,1025)) is not None}
        if rs:
            count=len(rs)*79200//2
            print(s,len(rs),count,rs)

if __name__=='__main__':
    print('standard degree30 representatives',len(standard(30)));project(standard(30))
