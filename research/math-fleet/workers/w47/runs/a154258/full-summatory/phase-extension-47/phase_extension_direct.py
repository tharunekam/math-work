from fractions import Fraction as F
from math import prod, factorial
import json, sys
import numpy as np
P=10080
primes=[2,3,5,7,11,13,17,19,23,29,31,41,47,61,71,83,107,167,181,211,241,281,421,503,541,631,911,1009,1427]
Q=prod(primes); tot=prod(p-1 for p in primes)
rows=json.load(open(sys.argv[1]))
low,high=F(4812118,10**7),F(4812119,10**7)
phi_low,phi_high=F(1618033988749,10**12),F(1618033988750,10**12)
assert (2*phi_low-1)**2<5<(2*phi_high-1)**2
assert sum(low**k/factorial(k) for k in range(14))+2*low**14/factorial(14)<phi_low
assert phi_high<sum(high**k/factorial(k) for k in range(14))
# Separate recurrence and full lifted grid, with no grouped residue matrix.
tables={}
for p in primes:
    f=np.zeros(P+2,dtype=np.int64);f[1]=1
    for j in range(2,P+2): f[j]=(f[j-1]+f[j-2])%p
    assert (f[P],f[P+1])==(0,1)
    tables[p]=(f[:P],f[:P]**2%p)
results=[]
for row,threshold in zip(rows,[F(3655,1000),F(3714,1000),F(754,1000),F(821,1000)],strict=True):
    b=row['best'];r=int(b['residue']); assert b['p']==47 and b['period']==P
    assert r%47==b['residue_mod_p']
    assert r%(Q//47)==int(row['old_residue'])
    blocks=[]
    for start in range(0,P,120):
        s=np.arange(start,start+120);t=np.arange(P)
        mask=(s[:,None]%3!=0)|(t[None,:]%3!=0)
        for p,(f,g) in tables.items(): mask &= (f[s,None] != ((r%p-g)%p)[None,:])
        blocks.append(int(mask.sum()))
    n=sum(blocks); assert n==b['surviving']
    rat=F(Q*n,2*tot*P**2);assert rat==F(int(b['numerator']),int(b['denominator']))
    assert rat>threshold*high**2 if row['high'] else rat<threshold*low**2
    results.append(dict(residue=str(r),count=n,blocks=blocks,threshold=str(threshold),high=row['high'],rational=str(rat)))
print(json.dumps(dict(period=P,modulus=str(Q),totient=str(tot),results=results),indent=2))
