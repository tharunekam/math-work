"""Independent census by SPF factorization, linear Lucas recurrence, odd sieve."""
import hashlib,json,math
from fractions import Fraction
Q=10000; L=16777216
spf=list(range(Q))
for d in range(2,math.isqrt(Q-1)+1):
    if spf[d]==d:
        for j in range(d*d,Q,d):
            if spf[j]==j:spf[j]=d
# Index k denotes 2k+1, independent odd-only sieve.
odd=bytearray(b'\1')*(L//2);odd[0]=0
for d in range(3,math.isqrt(L)+1,2):
    if odd[d//2]:
        st=d*d//2;odd[st::d]=b'\0'*((len(odd)-1-st)//d+1)
# Retain just L_(3j), calculated by addition, not fast doubling.
a,b=2,1; luc=[]
for k in range(3*Q):
    if k%3==0:luc.append(a)
    a,b=b,a+b
rows=[]
for q in range(2,Q):
    t=q;fs=[]
    while t>1:
        d=spf[t];fs.append(d);t//=d
    if len(fs)<2 or min(fs)<5 or len(set(fs))!=len(fs):continue
    pos=neg=1
    for mask in range(1<<len(fs)):
        e=1;selected=0
        for i,d in enumerate(fs):
            if mask>>i&1:e*=d;selected+=1
        if (len(fs)-selected)%2:neg*=luc[e]
        else:pos*=luc[e]
    n,rem=divmod(pos,neg);assert rem==0 and n>0
    found=[]
    for k in range(1,(L-1)//(2*q)+1):
        p=2*q*k+1
        if odd[p//2] and n%p==0:
            found.append(p)
            while True:
                z,r=divmod(n,p)
                if r:break
                n=z
    v=math.prod(d-1 for d in fs)
    # Exact equivalent of floor(log_2(n)/24).
    h=len(found)+(n.bit_length()-1)//24
    rows.append([q,v,h,found,n.bit_length()])
assert len(rows)==len({r[0] for r in rows})==1815
exc=[r[:3] for r in rows if Fraction(r[2],r[1])>Fraction(27,256)]
assert exc==[[35,24,4],[65,48,7],[95,72,8],[155,120,13]]
assert math.gcd(*[q for q,_,_ in exc])==5
weights=sorted([Fraction(h,v) for _,v,h in exc],reverse=True)
bounds=[sum(weights[:k])*Fraction(4,3)**(5-k) for k in range(1,5)]
assert bounds==[Fraction(128,243),Fraction(20,27),Fraction(61,81),Fraction(383,540)]
B=1828125
assert B==2*Q*27*2600//(3*256)
assert 4**7>5**6 and 2600**7<Q**6
assert Fraction(B)**27>Fraction(1619,1000)**768*Fraction(2601,2600)**512
assert Fraction(1619,1000)**2-Fraction(1619,1000)-1>0
print(json.dumps(dict(rows=len(rows),rows_sha256=hashlib.sha256(json.dumps(rows,separators=(',',':')).encode()).hexdigest(),exceptions=exc,conditional_union_bounds=list(map(str,bounds)),large_base=B,factor_cutoff=L,support_cutoff=Q),sort_keys=True))
