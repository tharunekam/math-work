"""Independent finite replay: linear Fibonacci, integer support census, odd sieve."""
import hashlib
import json
import math

L = 1048576
Q = 3000
odd = bytearray(b'\1') * (L//2)
odd[0] = 0
for k in range(3, math.isqrt(L)+1, 2):
    if odd[k//2]:
        for j in range(k*k//2, len(odd), k):
            odd[j] = 0
ps = [2] + [2*i+1 for i in range(1,len(odd)) if odd[i]]
small = [p for p in ps if p < Q]
f = [0,1]
for _ in range(2,6*Q):
    f.append(f[-1]+f[-2])
rows = []
for q in range(5,Q):
    rest, ls = q, []
    for p in small:
        if p*p > rest:
            break
        if rest % p == 0:
            ls.append(p)
            rest //= p
            if rest % p == 0:
                break
    if rest > 1:
        ls.append(rest)
    if any(p < 5 or p not in small for p in ls) or len(set(ls)) != len(ls) or math.prod(ls)!=q:
        continue
    # For squarefree q, divisors and their signs from exact masks.
    num, den = 1, 1
    for mask in range(1<<len(ls)):
        e = math.prod(p for i,p in enumerate(ls) if mask>>i&1)
        if (len(ls)-mask.bit_count()) & 1:
            den *= f[6*e]
        else:
            num *= f[6*e]
    n, rem = divmod(num,den)
    assert rem==0 and n>0
    v = math.prod(p-1 for p in ls)
    found = []
    for p in ps:
        if (p == 5 and q == 5) or p%(2*q) in (1,2*q-1):
            if n%p==0:
                found.append(p)
                while n%p==0:
                    n//=p
    if q==65:
        for p in (37928281,14736206161):
            assert p>L and p%(2*q) in (1,2*q-1)
            assert all(p%d for d in ps if d*d<=p)
            assert n%p==0
            found.append(p)
            while n%p==0:
                n//=p
    k=0
    while n >= (1 << (20*(k+1))):
        k+=1
    h=len(found)+k
    rows.append([q,v,found,n.bit_length(),h])
assert len(rows)==910
assert 4**7 > 5**6 and 900**7 < Q**6
assert 225000*1000**24*900**8 > 1619**24*901**8
assert 1619**2-1619*1000-1000**2 > 0
exception=[r for r in rows if r[1]<4*r[4]]
assert [r[0] for r in exception]==[5,7,11,13,17,19,23,29]
assert all(r[1]>2*r[4] for r in exception if r[0]>7)
assert [r[4] for r in exception[:2]]==[4,4]
assert all(r[0]==35 for r in rows if r[0] not in small and r[1]==4*r[4])
print(json.dumps({"rows":len(rows), "rows_sha256":hashlib.sha256(json.dumps(rows,separators=(',',':')).encode()).hexdigest(), "exceptions":exception, "quarter_equal":[r[0] for r in rows if 4*r[4]==r[1]], "cutoff":Q,"factor_cutoff":L},sort_keys=True))
