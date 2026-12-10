"""Core 6, degree four: exact repeated-power capacity census."""
import hashlib,json,math
from functools import cache
from itertools import combinations
from fractions import Fraction as F
L=1<<24; Q=10000
sieve=bytearray(b'\1')*(L+1);sieve[:2]=b'\0\0'
for p in range(2,math.isqrt(L)+1):
    if sieve[p]:sieve[p*p::p]=b'\0'*((L-p*p)//p+1)
ps=[p for p in range(5,Q) if sieve[p]]
@cache
def fib(n):
    if not n:return 0,1
    a,b=fib(n//2);c,d=a*(2*b-a),a*a+b*b
    return (d,c+d) if n%2 else (c,d)
def quotient(ls,q):
    base=q//math.prod(ls)
    a=b=1
    for i in range(len(ls)+1):
        for sub in combinations(ls,i):
            f,g=fib(3*base*math.prod(sub)); t=2*g-f
            if (len(ls)-i)%2:b*=t
            else:a*=t
    assert a%b==0
    return a//b
def powers(i=0,ls=(),q=1):
    for j in range(i,len(ps)):
        p=ps[j]
        if q*p>=Q:break
        t=q*p
        while t<Q:
            yield ls+(p,),t
            yield from powers(j+1,ls+(p,),t)
            t*=p
rows=[]
for ls,q in powers():
    base=q//math.prod(ls)
    if base==1:continue
    v=base*math.prod(p-1 for p in ls)
    n=quotient(ls,q);found=[]
    assert n>0
    for p in range(2*q+1,L+1,2*q):
        if sieve[p] and n%p==0:
            found.append(p)
            while n%p==0:n//=p
    h=len(found)+(n.bit_length()-1)//24
    rows.append([q,v,h,found,n.bit_length()])
rows.sort()
assert len(rows)==len({r[0] for r in rows})==290
exc=[r[:3] for r in rows if 256*r[2]>27*r[1]]
assert exc==[[25,20,4]]
weights=sorted([F(h,v) for _,v,h in exc+[[35,24,4],[65,48,7],[95,72,8],[155,120,13]]],reverse=True)
bounds=[sum(weights[:k])*F(4,3)**(5-k) for k in range(1,6)]
assert all(t<1 for t in bounds)
print(json.dumps(dict(rows=len(rows),rows_sha256=hashlib.sha256(json.dumps(rows,separators=(',',':')).encode()).hexdigest(),exceptions=exc,conditional_union_bounds=list(map(str,bounds)),factor_cutoff=L,support_cutoff=Q),sort_keys=True))
