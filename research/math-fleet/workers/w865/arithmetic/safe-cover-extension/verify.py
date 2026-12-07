"""Independent exact-integer replay of the full signed-base interval cover."""
import json
from pathlib import Path
from math import isqrt
p=Path(__file__).resolve().parent
rows=json.loads((p/'cover.json').read_text())
n=1024
trial=order=0
for row in rows:
    p=int(row['p']);q=(p-1)//2
    assert 4*n-1<=p<6*n-6
    if row.get('trial'):
        assert q>=2 and p<10**9
        assert all(q%d for d in range(2,isqrt(q)+1)) and all(p%d for d in range(2,isqrt(p)+1))
        trial+=1
    else:
        e=row['e']; b=int(row['base']);f=2**e
        assert isinstance(e,int) and 0<e<=100000 and (q-1)%f==0 and f*f>q
        assert pow(b,(q-1)//2,q)==q-1
        assert q>=5 and p%3!=0 and q*q>p and pow(2,q,p)==p-1
        order+=1
    n=(p+1)//4+1
print(json.dumps(dict(first='1024',last=str(n-1),safePrimes=len(rows),trial=trial,
                     orderCertificates=order,rootLeanVerdict=None),indent=2))
