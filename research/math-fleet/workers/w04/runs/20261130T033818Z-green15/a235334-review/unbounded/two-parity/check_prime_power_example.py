"""Check the prime-power parameter example by integer arithmetic and Pocklington certificates."""
from pathlib import Path
from math import gcd,isqrt
import json

r=json.loads((Path(__file__).parent/'prime-power-example.json').read_text())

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

d=3**4;e=185;D=d*d;k=(2*d*e)**2+1;u=D*k;A=2*u*u-1;Q=A+2
assert (D,k,u,A,Q)==tuple(r[key] for key in ('D','k','u','A','Q'))
assert 2*D<=e**4<=D**3 and e%2==1 and k//D==136900
prime(A);prime(Q)
assert used==set(proofs) and 1+A*Q==(2*u*u)**2 and A+Q==(2*u)**2
print('Both normalized factors prime;',len(used),'recursive certificates;',len(checked)-len(used),'trial primes; all complementary sums square.')
