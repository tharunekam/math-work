"""Core 6, degree four: exact squarefree non-singleton capacity census."""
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
def quotient(ls):
    a=b=1
    for i in range(len(ls)+1):
        for sub in combinations(ls,i):
            f,g=fib(3*math.prod(sub)); t=2*g-f
            if (len(ls)-i)%2:b*=t
            else:a*=t
    assert a%b==0
    return a//b
def supports(i=0,ls=(),q=1):
    for j in range(i,len(ps)):
        p=ps[j]
        if q*p>=Q:break
        yield ls+(p,)
        yield from supports(j+1,ls+(p,),q*p)
rows=[]
for ls in supports():
    q,v=math.prod(ls),math.prod(p-1 for p in ls)
    if len(ls)==1:continue
    n=quotient(ls);found=[]
    assert n>0
    for p in range(2*q+1,L+1,2*q):
        if sieve[p] and n%p==0:
            found.append(p)
            while n%p==0:n//=p
    h=len(found)+(n.bit_length()-1)//24
    rows.append([q,v,h,found,n.bit_length()])
rows.sort()
assert len(rows)==len({r[0] for r in rows})==1815
exc=[r[:3] for r in rows if 256*r[2]>27*r[1]]
assert exc==[[35,24,4],[65,48,7],[95,72,8],[155,120,13]]
assert all(q%5==0 for q,_,_ in exc)
ps=sorted((F(h,v) for _,v,h in exc),reverse=True)
bounds=[sum(ps[:k])*F(4,3)**(5-k) for k in range(1,5)]
assert all(t<1 for t in bounds)
B=2*Q*27*2600//(3*256)
assert 4**7>5**6 and 2600**7<Q**6
assert B**27*1000**768*2600**512>1619**768*2601**512
assert 1619**2-1619*1000-1000**2>0
print(json.dumps(dict(rows=len(rows),rows_sha256=hashlib.sha256(json.dumps(rows,separators=(',',':')).encode()).hexdigest(),exceptions=exc,conditional_union_bounds=list(map(str,bounds)),large_base=B,factor_cutoff=L,support_cutoff=Q),sort_keys=True))
