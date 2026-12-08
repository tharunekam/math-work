from collections import Counter
from itertools import product
from math import gcd, isqrt, prod
import json
W=720720
P=(17,19,31)
M=W*prod(P)

def tau(n):
    return sum(1+(k*k<n) for k in range(1,isqrt(n)+1) if n%k==0)

cut=2*tau(M)-2
base=[2*tau(gcd(W,j)) for j in range(1,cut)]
A=[{a for a in range(q) if all(v*(2 if j%q==a else 1)<=j+2 for j,v in enumerate(base,1))} for q in P]
V=set()
fail=Counter()
for cell in product(*map(sorted,A)):
    for j,v in enumerate(base,1):
        if v*prod(2 if j%q==a else 1 for q,a in zip(P,cell))>j+2:
            fail[j]+=1
            break
    else:
        V.add(cell)

T=[t for t in range(720) if t%30 in (19,29)]
counts=Counter()
independent_p=set()
joint_p=set()
for t in T:
    tables=[{b:Counter((2*pow(5460*b,(t-1)%(q-1),q)+2*pow(a,6,q)-2)%q for a in range(1,q)) for b in range(1,q)} for q in P]
    tables=[{b:{x:v for x,v in c.items() if x in allowed} for b,c in z.items()} for z,allowed in zip(tables,A)]
    for bs in product(*(range(1,q) for q in P)):
        maps=[z[b] for z,b in zip(tables,bs)]
        single=prod(sum(m.values()) for m in maps)
        if not single:continue
        independent_p.add(bs)
        counts['single_p_t']+=1
        counts['single_pairs']+=single
        joint=sum(maps[0][x]*maps[1][y]*maps[2][z] for x,y,z in product(*maps) if (x,y,z) in V)
        if joint:
            joint_p.add(bs)
            counts['joint_p_t']+=1
            counts['joint_pairs']+=joint
assert len(V)==404 and counts=={'single_p_t':271872,'single_pairs':213166080,'joint_p_t':263040,'joint_pairs':118990080}
assert independent_p==joint_p and len(joint_p)==6912
example=[sorted({(2*pow(5460*b,28,q)+2*pow(a,6,q)-2)%q for a in range(1,q)}&allowed) for q,b,allowed in zip(P,(1,3,13),A)]
assert example==[[14,15],[15],[17]]
assert not any(c in V for c in product(*example))
# Cofactor margins with at least two new primes. j>=3*tau(M)-2 cannot qualify.
from functools import lru_cache
tau=lru_cache(None)(tau)
rows={}
for c in V:
    for j in range(1,3*tau(M)-2):
        mask=tuple(q for q,a in zip(P,c) if j%q==a)
        if len(mask)<2:continue
        d=gcd(W,j)*prod(mask)
        if j+2<3*tau(d) and all(j+2<2*tau(d*q) for q in (2,3,5,7,11,13,*P) if d%q==0):
            rows.setdefault((j,d),set()).add(c)
assert sorted(rows)==[(17,10013),(52,30628),(150,300390)]
assert [len(rows[x]) for x in sorted(rows)]==[1,4,1]
# Pocklington-style order certificate; no probable-prime assumption.
ell=1080319476566039639939309
small=[23,29,37,41,43,47,53,59,61]
Q=prod(small)
assert Q*Q>ell and (ell-1)%Q==0
assert all(tau(q)==2 for q in small)
assert pow(2,ell-1,ell)==1
assert all(gcd(pow(2,(ell-1)//q,ell)-1,ell)==1 for q in small)
assert ell%720==29 and ell%11==3 and ell%13==1
assert 2**(2**len(small))>ell**6+1
p=43
assert tau(p)==2
cell=tuple((2*pow(5460*p,ell-1,q)+2*pow(ell,6,q)-2)%q for q in P)
assert cell==(11,13,25) and cell in V
assert (2*pow(5460*p,ell-1,W)+2*pow(ell,6,W)-2)%W==0
out={'modulus':M,'cutoff':cut,'single_cells':list(map(sorted,A)),'joint_cells':len(V),'first_failure_counts':[[j,fail[j]] for j in sorted(fail)],'t_classes':len(T),'initial_p_t':len(T)*prod(q-1 for q in P),'initial_pairs':len(T)*prod(q-1 for q in P)**2,'counts':dict(sorted(counts.items())),'p_triples_without_t':len(joint_p),'example':example,'joint_cofactor_rows':[[j,d,2*tau(d),j+2,[list(c) for c in sorted(rows[(j,d)])]] for j,d in sorted(rows)],'prime_certificate':{'ell':str(ell),'Q':str(Q),'factors':small,'witness':2,'cell':list(cell),'oddpart_divisor_lower':2**len(small),'budget_bits':(ell**6-1).bit_length()}}
print(json.dumps(out,separators=(',',':')))
