"""Exact finite checks for the maximum-weight contraction and polynomial-period filter.
Not a test of Chebotarev, exceptional zeros, or prime distribution.
"""
from collections import defaultdict
from fractions import Fraction
from math import comb,gcd,isqrt,prod
import random

LIMIT=24000
rng=random.Random(650154404)
flags=bytearray(b'\1')*(LIMIT+1);flags[:2]=b'\0\0'
for p in range(2,isqrt(LIMIT)+1):
    if flags[p]:flags[p*p::p]=b'\0'*((LIMIT-p*p)//p+1)
ps=[p for p in range(3,LIMIT+1) if flags[p]]
# Compute pair period via divisor reduction in F_q, independently compare recurrence.
def fibpair(n,q):
    if n==0:return 0,1
    a,b=fibpair(n//2,q)
    c=a*(2*b-a)%q;d=(a*a+b*b)%q
    return (d,(c+d)%q) if n%2 else (c,d)
def factors(n):
    out=[];p=2
    while p*p<=n:
        if n%p==0:
            out.append(p)
            while n%p==0:n//=p
        p+=1
    if n>1:out.append(n)
    return out

def period(q):
    assert fibpair(q-1,q)==(0,1)
    p=q-1
    for d in factors(p):
        while p%d==0 and fibpair(p//d,q)==(0,1):p//=d
    a,b=0,1
    for i in range(1,p+1):
        a,b=b,(a+b)%q
        assert (a,b)!=(0,1) or i==p
    assert (a,b)==(0,1)
    return p

# In a split field q!=5, eigenvalues both k-th powers iff pair period | (q-1)/k.
# Primary tests roots by modular exponentiation, audit by independently determined period.
Ts=(1,2,3,4,6,8,10);bins={T:sorted({k for j in range(3) for k in range(2*(2**j)*T+1,4*(2**j)*T,2)}) for T in Ts}
allk=sorted(set().union(*map(set,bins.values())))
qualified={T:[] for T in Ts};tests=0;periods=0;removed=0;period_steps=0
for q in ps:
    if q<101 or q%5 not in (1,4):continue
    candidates=[k for k in allk if (q-1)%(2*k)==0]
    if not candidates:continue
    root=next(x for x in range(1,q) if x*x%q==5)
    a=(1+root)*pow(2,-1,q)%q;b=(1-root)*pow(2,-1,q)%q
    good={k for k in candidates if pow(a,(q-1)//k,q)==pow(b,(q-1)//k,q)==1}
    p=period(q);periods+=1;period_steps+=p
    assert good=={k for k in candidates if (q-1)//k%p==0};tests+=len(candidates)
    if not good:continue
    assert all(q%d for d in range(2,isqrt(q)+1))
    for T in Ts:
        ks=good.intersection(bins[T]);J=max(ks,default=0)
        if not J:continue
        # Verify the dyadic weight inequality and support bound for every bin.
        assert J>=sum((2**j)*T for j in range(3) if any(2*(2**j)*T<k<4*(2**j)*T for k in ks))
        assert (q-1)%(J*p)==0 and J>2*T
        if p**3<=q:
            removed+=1;assert fibpair(p,q)[0]==0
        else:qualified[T].append((q,J,p))

small=[p for p in ps if p<=43];D=prod(p-2 for p in small)
Wcache={}
def weight(mask):
    if mask not in Wcache:
        u=D
        for j,p in enumerate(small):
            if mask>>j&1:u=u//(p-2)*(p-1) if u%(p-2)==0 else None
            if u is None:break
        # Individual exact denominators divide D, but intermediate reductions need not.
        Wcache[mask]=D*prod(p-1 for j,p in enumerate(small) if mask>>j&1)//prod(p-2 for j,p in enumerate(small) if mask>>j&1)
        if u is not None:assert u==Wcache[mask]
    return Wcache[mask]

F=[0,1]
for _ in range(1,225):F.append(F[-1]+F[-2])
C={t:comb(2*t,t)//(t+1) for t in range(1,max(Ts)+1)}
scenarios=0;family_max=0;envelope_checks=0;support_checks=0;contractions=0;guard_skips=0;refilters=0;protected_checks=0;conductor_checks=0;strict_max_savings=0;both_modes_final=0
for T in Ts:
    primes=qualified[T];assert primes
    for j in range(18):
        Y=96+j%3*24
        inv=[(s,t,F[s]+C[t]) for s in range(2,Y+1) for t in range(1,T+1)]
        family=rng.sample([z for z in inv if z[0]>=4*T+4],min((1,2,4,8,16,32)[j%6],Y-4*T-3))
        protected={z for _,_,z in family};r=len(family);family_max=max(r,family_max)
        assert len(protected)==r and all(sum(z==h for _,_,z in inv)==1 for h in protected)
        vals=[z for s,t,z in inv if (s,t,z) not in family];assert vals
        # Primary computes maximum via residue masks; audit computes each weight from integer differences.
        weights=[];sumweights=[]
        hmods=[[h%p for p in small] for h in protected]
        for z in vals:
            zs=[z%p for p in small]
            row=[weight(sum(1<<k for k in range(len(small)) if zs[k]==hm[k])) for hm in hmods]
            aud=[]
            for h in protected:
                d=h-z;assert d
                selected=[p for p in small if d%p==0]
                q=Fraction(D*prod(p-1 for p in selected),prod(p-2 for p in selected))
                assert q.denominator==1;aud.append(q.numerator)
            assert row==aud
            w=max(row);sm=sum(row);assert all(D<=a<=w<=sm for a in row)
            weights.append(w);sumweights.append(sm);envelope_checks+=r
            strict_max_savings+=w<sm
        # Mock conductor avoidance: each divisor of the initial product loses an odd factor.
        sel=primes[:min(len(primes),24)];allprod=2*prod(q for q,J,P in sel);deleted=set();mock=[]
        for k in range(2*r):
            subset=rng.sample(sel,min(len(sel),1+k%3));d=prod(q for q,J,P in subset)
            if k%2:d*=2
            if k%5==0:d*=3 # 3 is not in the selected list
            mock.append(d)
            if allprod%d==0:deleted.add(subset[0][0])
        assert len(deleted)<=2*r
        Q=min(q for q,J,P in sel);H=4*T
        loss=sum((Fraction(J,q) for q,J,P in sel if q in deleted),Fraction(0))
        assert loss<=Fraction(8*r*H,Q)
        remaining=[row for row in sel if row[0] not in deleted]
        newprod=2*prod(q for q,J,P in remaining)
        for d in mock:
            assert newprod%d!=0;conductor_checks+=1
        # Stress both original and conductor-deleted candidate lists in alternating scenarios.
        chosen=remaining if j%2 else sel
        alive=list(range(len(vals)));M=phi=1;R=0
        for q,J,P in chosen:
            if not alive:break
            masses=defaultdict(int)
            for i in alive:masses[vals[i]%q]+=weights[i]
            total=sum(masses.values());forbidden={h%q for h in protected}
            assert len(masses)<=T*P<=T*(q-1)//J;support_checks+=1
            blocked=sum(masses.get(b,0) for b in forbidden)
            if 4*blocked>total:guard_skips+=1;continue
            b,m=max(((b,v) for b,v in masses.items() if b not in forbidden),key=lambda x:x[1])
            assert 4*T*(q-1)*m>=3*J*total
            N=M*q;R=R+M*((b-R)*pow(M,-1,q)%q)
            new=[i for i in alive if vals[i]%q!=b]
            direct=[i for i,z in enumerate(vals) if gcd(R-z,N)==1];refilters+=len(vals)
            assert new==direct
            newtotal=sum(weights[i] for i in new)
            assert newtotal==total-m
            assert Fraction(q*newtotal,(q-1)*total)<=1-Fraction(J,4*T*(q-1))
            for h in protected:
                assert gcd(R-h,N)==1;protected_checks+=1
                for parity in (0,1):
                    a=R+N*((parity-R)%2)
                    assert gcd(a-h,2*N)==1 if parity!=(h%2) else gcd(a-h,2*N)==2
                    protected_checks+=1
            M=N;phi*=q-1;alive=new;contractions+=1
        # Bound every individual survivor potential by the max-envelope potential.
        for h in protected:
            hmod=[h%p for p in small]
            score=sum(weight(sum(1<<k for k,p in enumerate(small) if vals[i]%p==hmod[k])) for i in alive)
            assert score<=sum(weights[i] for i in alive)
            both_modes_final+=1
        scenarios+=1
print('period_audits',periods,'period_steps',period_steps,'splitting_tests',tests,'polynomial_filter_deletions',removed)
print('qualified',[(T,len(qualified[T])) for T in Ts])
print('scenarios',scenarios,'max_family',family_max,'envelope_checks',envelope_checks,'strict_max_savings',strict_max_savings,'support_checks',support_checks,'contractions',contractions,'guard_skips',guard_skips,'full_refilter_checks',refilters,'protected_and_parity_checks',protected_checks,'mock_conductor_checks',conductor_checks,'final_individual_bounds',both_modes_final,'PASS')
# Genuine larger split primes from Fibonacci factors, deliberately exercising the
# polynomial cutoff. Verify primes by full trial division, exact period twice,
# and every supplied index by the matrix criterion, not probabilistic primality.
fixtures=[(55945741,212,[3,5,15,73]),(3010349,62,[11]),(35239681,252,[5,19,23,95,115]),(14736206161,260,[3,9,29,87]),(54018521,74,[5,17,19,85,95,113])]
fixture_divisions=0;fixture_indices=0
for q,P,ks in fixtures:
    assert q%5 in (1,4)
    for d in range(2,isqrt(q)+1):
        assert q%d;fixture_divisions+=1
    assert period(q)==P and P**3<=q
    for k in ks:
        assert k%2==1 and (q-1)%(2*k)==0 and fibpair((q-1)//k,q)==(0,1)
        fixture_indices+=1
print('large_cutoff_fixtures',len(fixtures),'exact_trial_divisions',fixture_divisions,'qualified_indices',fixture_indices,'PASS')
