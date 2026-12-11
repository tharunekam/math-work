# Finite exact regression of multi-protected normalized CRT, not analytic estimates.
from math import gcd,comb,prod
from collections import Counter
from itertools import combinations
from random import Random
qs=[2161,2521,3571,4969,5779,6709,7879,9349,9901,10711,12301,13159,13451]
Y=96

def prime(q):
    return q>=2 and all(q%d for d in range(2,1+int(q**0.5)))
def fpair(n,q):
    if not n:return (0,1)
    a,b=fpair(n//2,q);c=a*(2*b-a)%q;d=(a*a+b*b)%q
    return (d,(c+d)%q) if n%2 else (c,d)
def period(q):
    a,b=0,1
    for i in range(1,q):
        a,b=b,(a+b)%q
        if (a,b)==(0,1):return i
    raise AssertionError('no split period')
def exact_weight(d):
    assert d!=0
    return prod(p-1 if d%p==0 else p-2 for p in (3,5,7,11,13,17,19))
periods={}
for q in qs:
    assert prime(q)
    p=period(q);assert (q-1)%p==0 and fpair(p,q)==(0,1)
    assert all(fpair(d,q)!=(0,1) for d in range(1,p) if p%d==0)
    periods[q]=(p,(q-1)//p)
f=[0,1]
for i in range(Y):f.append(f[-1]+f[-2])
c=[comb(2*t,t)//(t+1) for t in range(1,9)]
rng=Random(154404)
scenarios=steps=skips=survivor_checks=parity_checks=conductor_checks=0
min_protected=10**9;max_family=0
for T in range(1,9):
    eligible=[q for q in qs if periods[q][1]>2*T]
    assert eligible
    inventory=[(s,t,f[s]+c[t-1]) for t in range(1,T+1) for s in range(2,Y+1)]
    for scenario in range(24):
        fam_size=min(1+scenario,3*T+5)
        chosen=rng.sample([(s,t,f[s]+c[t-1]) for s in range(4*T+4,Y+1) for t in range(1,T+1)],fam_size)
        H={h for s,t,h in chosen};assert len(H)==fam_size
        assert all(sum(z==h for s,t,z in inventory)==1 for h in H)
        competitors=[z for s,t,z in inventory if z not in H]
        weights=[sum(exact_weight(h-z) for h in H) for z in competitors]
        # Two mock endpoint conductors per protected shift, including divisors with 2 and nondivisors.
        pool=2*prod(eligible);deletions=set();conductors=[]
        for _ in range(2*fam_size):
            k=rng.randint(1,min(3,len(eligible)))
            d=prod(rng.sample(eligible,k))*rng.choice([1,2,4,23])
            conductors.append(d)
            if pool%d==0:
                q=next(q for q in eligible if d%q==0);deletions.add(q)
        # Keep at least one full undeleted run in half the scenarios, while auditing all deletions.
        left=[q for q in eligible if q not in deletions]
        pool_after=2*prod(left)
        for d in conductors:
            assert pool_after%d!=0;conductor_checks+=1
        if scenario%2==0:left=eligible[:]
        M=1;R=0;phi=1;alive=list(range(len(competitors)))
        for q in left:
            P,J=periods[q]
            residues={z%q for s,t,z in inventory};assert len(residues)<=T*P
            forbidden={h%q for h in H};bins=Counter()
            for j in alive:bins[competitors[j]%q]+=weights[j]
            W=sum(bins.values());protected=sum(bins[b] for b in forbidden)
            if not W:break
            if 4*protected>W:
                skips+=1;continue
            b,mass=max(((b,w) for b,w in bins.items() if b not in forbidden),key=lambda x:(x[1],-x[0]))
            assert 4*T*(q-1)*mass>=3*J*W
            R2=R+M*((b-R)*pow(M,-1,q)%q);M2=M*q
            nxt=[j for j in alive if competitors[j]%q!=b]
            oracle=[j for j,z in enumerate(competitors) if gcd(R2-z,M2)==1]
            assert nxt==oracle and all(gcd(R2-h,M2)==1 for h in H)
            W2=sum(weights[j] for j in nxt)
            assert W2==W-mass and 4*T*q*W2<=(4*T*(q-1)-J)*W
            survivor_checks+=len(competitors);steps+=1
            alive,M,R,phi=nxt,M2,R2,phi*(q-1)
        W=sum(weights[j] for j in alive)
        for h in H:
            e=(h+1)%2;R2=R+M*((e-R)%2);M2=2*M
            assert gcd(R2-h,M2)==1
            wi=sum(exact_weight(h-z) for z in competitors if gcd(R2-z,M2)==1)
            assert wi<=W  # normalized weight for each parity is <= twice the aggregate.
            parity_checks+=len(competitors)
        scenarios+=1;max_family=max(max_family,fam_size)
        if alive:min_protected=min(min_protected,len(alive))
print('periods',periods)
print('scenarios',scenarios,'max_family',max_family,'contractions',steps,'protected_mass_skips',skips,'survivor_checks',survivor_checks,'parity_checks',parity_checks,'mock_conductor_checks',conductor_checks,'min_nonempty_survivor_count',min_protected,'PASS')
