"""Check every CRT shift and the exact count in the two finite tower applications."""
from math import gcd, prod, isqrt
import json
from pathlib import Path
P=Path(__file__).resolve().parent
for r in json.loads((P/'degree72-120.json').read_text()):
    n,m,c=r['ambient_degree'],r['ground_degree'],r['odd_index_subfield']//2
    assert n==2*m and m==3*c and c%4==0
    mod=(1<<c)-1
    b=((1<<(m//2))+(1<<(m//4))+1)%mod
    invorbit={-(1<<i)%mod for i in range(c)}
    assert str(b)==r['base_BL_projection'] and b not in invorbit and pow(b,-1,mod) not in invorbit
    allowed=[k for k in range(m) if pow(2,k,mod)==1]
    assert allowed==r['ground_shifts']==[0,c,2*c]
    assert ((1<<m)+1)%((1<<c)+1)==0
    factors=r['prime_factors']
    assert len({p for p,e in factors})==len(factors)
    assert all(all(p%v for v in range(2,isqrt(p)+1)) and e>0 for p,e in factors)
    assert prod(p**e for p,e in factors)==(1<<m)-1
    assert prod((p-1)*p**(e-1) for p,e in factors)==int(r['all_permutation_orbits'])
    print(n,allowed,r['all_permutation_orbits'])
