"""Independent finite replay: linear Lucas, integer support census, odd sieve."""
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
f = [2,1]
for _ in range(2,3*Q):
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
            den *= f[3*e]
        else:
            num *= f[3*e]
    n, rem = divmod(num,den)
    assert rem==0 and n>0
    v = math.prod(p-1 for p in ls)
    found = []
    for p in ps:
        if p%(2*q)==1:
            if n%p==0:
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
B=8*Q*900//81
assert B**4*1000**81*900**54 > 1619**81*901**54
assert 1619**2-1619*1000-1000**2 > 0
bad=[r for r in rows if r[0] not in small and 27*r[4]>4*r[1]]
assert len(bad)==1 and bad[0][0]==35 and bad[0][4]==4
singles=[r for r in rows if r[0] in small and r[1]<4*r[4]]
assert [r[0] for r in singles]==[5,7] and [r[4] for r in singles]==[2,2]
print(json.dumps({"rows":len(rows), "rows_sha256":hashlib.sha256(json.dumps(rows,separators=(',',':')).encode()).hexdigest(), "exception":bad, "charged_singletons":singles, "cutoff":Q,"factor_cutoff":L,"large_base":B},sort_keys=True))
