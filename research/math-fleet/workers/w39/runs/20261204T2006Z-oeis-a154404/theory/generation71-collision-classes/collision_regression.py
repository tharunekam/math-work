"""Finite exact tests for whole shift-class protection and CRT contraction.
This is not a test of the asymptotic Chebotarev or prime-counting inputs.
"""
from collections import defaultdict
from fractions import Fraction as Q
from math import comb, gcd

def primes(N):
    p=bytearray(b'\1')*(N+1); p[:2]=b'\0\0'
    for d in range(2,int(N**0.5)+1):
        if p[d]: p[d*d::d]=b'\0'*((N-d*d)//d+1)
    return [d for d in range(2,N+1) if p[d]]

def period(q):
    a,b=0,1
    for k in range(1,q-1+1):
        a,b=b,(a+b)%q
        if (a,b)==(0,1): return k
    raise AssertionError(q)

ps=primes(16000)
choices=[]
for q in ps:
    if q<7 or q%5 not in (1,4): continue
    P=period(q); assert (q-1)%P==0
    J=(q-1)//P
    if J>4: choices.append((q,P,J))
small=[q for q in ps if 2<q<=97]
Y=180
f=[0,1]
while len(f)<=Y: f.append(f[-1]+f[-2])
scenarios=steps=guard_skips=collision_pairs=0
for T in (2,3,4,6,8):
    c=[comb(2*t,t)//(t+1) for t in range(T+1)]
    inv=[(s,t,f[s]+c[t]) for s in range(2,Y+1) for t in range(1,T+1)]
    classes=defaultdict(list)
    for s,t,z in inv: classes[z].append((s,t))
    assert {h:classes[h] for h in (2,3,4,5)}=={2:[(2,1)],3:[(2,2),(3,1)],4:[(3,2),(4,1)],5:[(4,2)]}
    for hs in ({2,3,4,5},{2,3,4,5,f[50]+c[T],f[77]+c[1]}):
        hs=sorted(hs); scenarios+=1
        remaining=[(s,t,z) for s,t,z in inv if z not in hs]
        removed=[(s,t,z) for s,t,z in inv if z in hs]
        assert len(removed)==sum(len(classes[h]) for h in hs)
        collision_pairs+=sum(len(classes[h]) for h in hs if len(classes[h])>1)
        def weight(d):
            assert d!=0
            a=Q(1)
            for q in small:
                if d%q==0: a*=Q(q-1,q-2)
            return a
        ws={z:max(weight(h-z) for h in hs) for _,_,z in remaining}
        M=1; a=0; norm=Q(1); alive=remaining[:]; used=0
        for q,P,J in choices:
            if J<=2*T: continue
            if not alive or used>=5: break
            masses=defaultdict(Q)
            for _,_,z in alive: masses[z%q]+=ws[z]
            total=sum(masses.values()); assert len(masses)<=T*P
            protected={h%q for h in hs}
            pm=sum(masses[r] for r in protected)/total
            if pm>Q(1,4): guard_skips+=1; continue
            residue=max((r for r in masses if r not in protected),key=lambda r:(masses[r],-r))
            mu=masses[residue]/total
            assert mu>=Q(3*J,4*T*(q-1))
            before=norm*total/Y
            a+=M*((residue-a)*pow(M,-1,q)%q); M*=q; norm*=Q(q,q-1)
            alive=[v for v in alive if v[2]%q!=residue]
            assert alive==[v for v in remaining if gcd(a-v[2],M)==1]
            assert all(gcd(a-h,M)==1 for h in hs)
            after=norm*sum(ws[z] for _,_,z in alive)/Y
            assert after/before==Q(q,q-1)*(1-mu)
            assert after/before<=1-Q(J,4*T*(q-1))
            steps+=1; used+=1
        assert used>0
print('PASS scenarios',scenarios,'protected_collision_pairs',collision_pairs,'split_period_choices',len(choices),'accepted_contractions',steps,'guard_skips',guard_skips,'truncated_weight_prime_limit',97)
