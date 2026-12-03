"""Check both explicit two-parameter examples by integer arithmetic and Pocklington certificates."""
from pathlib import Path
from math import gcd,isqrt
import json

r=json.loads((Path(__file__).parent/'examples.json').read_text())
assert r['format']=='recursive-prime-factor-order-v1'
proofs=r['nodes'];used=set();checked=set()

def prime(n):
    assert isinstance(n,int) and n>=2
    if n in checked:return
    if n<=10000:
        assert all(n%d for d in range(2,isqrt(n)+1))
    else:
        factors=proofs[str(n)];used.add(str(n));F=1
        for s,term in factors.items():
            q=int(s);e=term['e'];a=term['a'];assert str(q)==s and 2<=q<n and type(e) is int and 1<=e<=n.bit_length() and 1<a<n
            prime(q);F*=q**e
            assert (n-1)%q==0 and pow(a,n-1,n)==1 and gcd(pow(a,(n-1)//q,n)-1,n)==1
        assert (n-1)%F==0 and F*F>n
    checked.add(n)

for row in r['examples']:
    d,e=row['d'],row['e']
    assert row['parity'] in ('odd','even') and e>0 and e%2==1
    if row['parity']=='odd':
        assert d==501==3*167
        prime(3);prime(167)
        D=d*d
    else:
        assert d==147==3*7**2
        prime(3);prime(7)
        D=2*d*d
    k=(2*d*e)**2+1;u=D*k;A=2*u*u-1;Q=A+2
    assert e**4<=D and [row[key] for key in ('D','k','u','A','Q')]==[D,k,u,A,Q]
    prime(A);prime(Q)
    assert gcd(k,D)==1 and 1+A*Q==(2*u*u)**2 and A+Q==(2*u)**2
    print(row['parity'], 'd=',d,'e=',e,'floor(k/D)=',k//D,'prime pair=',A,Q)
assert len(r['examples'])==2 and set(proofs)==used
print(len(used),'recursive certificates;',len(checked)-len(used),'trial-divided primes')
