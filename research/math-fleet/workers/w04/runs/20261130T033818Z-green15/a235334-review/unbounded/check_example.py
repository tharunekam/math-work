"""Verify the Artin-order/Pocklington certificates, parameters and complementary square sums."""
from pathlib import Path
from math import gcd,isqrt
import json

root=Path(__file__).resolve().parent
r=json.loads((root/'example.json').read_text());assert r['format']=='recursive-prime-factor-order-v1' and r['trial_division_threshold']==10000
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

t=r['t'];assert t==5852==2**2*7*11*19
T=6*t**2;D=T**2;L=6*t+24*t**3;k=L*L+1;u=D*k;A=2*u*u-1;Q=A+2
assert [D,k,u,A,Q]==[int(r[key]) for key in ['D','k','u','A','Q']]
prime(A);prime(Q);assert used==set(proofs) and Q>A and gcd(k,D)==1
n=A*Q;assert 1+n==(2*u*u)**2 and A+Q==(2*u)**2
print(f't={t}; floor(k/D)={k//D}; {len(used)} large primality certificates; {len(checked)-len(used)} trial-division primes; both normalized factors prime; all complementary sums square')
