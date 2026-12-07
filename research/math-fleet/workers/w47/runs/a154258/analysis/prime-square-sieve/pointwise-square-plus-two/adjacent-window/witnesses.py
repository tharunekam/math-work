"""Choose the smallest admissible positive shift producing an odd prime in the preceding square gap."""
import hashlib
import json
from pathlib import Path
from sympy import isprime, primerange
base, cap = 23, 2_000_000
alp = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"
out = Path(__file__).resolve().parent
fib = [0,1]
while fib[-1] <= 2 * cap:
    fib.append(fib[-1]+fib[-2])
shifts={}
for i in range(2,len(fib)):
    for j in range(2,len(fib)):
        d=fib[i]+fib[j]**2-2
        if 0<d<2*cap-1 and fib[i]%2 and fib[j]%2:
            shifts.setdefault(d,(i,j))
delta=sorted(shifts)
pairs=[]
last=None
for m in primerange(base,cap+1):
    for d in delta:
        assert d<2*m-1
        p=m*m-d
        if isprime(p):
            i,j=shifts[d]
            assert p+fib[i]+fib[j]**2==m*m+2 and (m-1)**2<p<m*m
            pairs.append(alp[i]+alp[j])
            last=m,p
            break
    else:
        raise ValueError(f"missing witness at root {m}")
s="".join(pairs)
assert len(pairs)==148925
raw=("\n".join(s[k:k+128] for k in range(0,len(s),128))+"\n").encode()
(out/"index-pairs.txt").write_bytes(raw)
print(json.dumps(dict(first_root=base,last_root=last[0],last_witness_prime=last[1],end=cap,
                      roots=len(pairs),sha256=hashlib.sha256(raw).hexdigest(),bytes=len(raw))))
