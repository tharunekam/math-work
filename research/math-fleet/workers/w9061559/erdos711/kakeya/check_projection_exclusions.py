import json
from math import gcd, prod, isqrt
from random import Random


def factor(n):
    out = []
    p = 2
    while p*p <= n:
        if n % p == 0:
            a = 0
            while n % p == 0:
                n //= p
                a += 1
            out.append((p,a))
        p += 1 if p == 2 else 2
    if n > 1:
        out.append((n,1))
    return out


def phi(n, fs=None):
    return prod((p-1)*p**(a-1) for p,a in (factor(n) if fs is None else fs))


def divisors(fs):
    ds = [(1, [])]
    for p,a in fs:
        ds = [(d*p**b, f+([(p,b)] if b else [])) for d,f in ds for b in range(a+1)]
    return ds


def subset_products(ps):
    vals = [1]
    for p in ps:
        vals += [x*p for x in vals]
    return vals


def unit_prefix(a, ps):
    return sum((-1 if i.bit_count()%2 else 1)*(a//d) for i,d in enumerate(subset_products(ps)))


def exclusion_floor(M, ell, fs):
    u = phi(M,fs)
    return min(u - 2*(u//phi(t,f))*unit_prefix((ell*t-1)//M,[p for p,_ in f])
               for t,f in divisors(fs) if t>1)


def bounds(M, ell, fs):
    ps = [p for p,_ in fs]
    ds = subset_products(ps)
    r = len(ps)
    U = [-(ell//d) if i.bit_count()%2 else (ell+d-1)//d for i,d in enumerate(ds)]
    # Subset zeta transform; each U[mask] is an exact upper bound on holes.
    for i in range(r):
        for mask in range(1<<r):
            if mask & (1<<i):
                U[mask] += U[mask^(1<<i)]
    proper = [phi(M//p, [(q,b-(q==p)) for q,b in fs if b-(q==p)>0]) for p in ps]
    C = [sum(proper[i] for i in range(r) if not mask&(1<<i)) for mask in range(1<<r)]
    return [min(ell,v) for v in U], C


def cert(M, ell, fs=None):
    assert 1<=ell<=M//2
    fs = factor(M) if fs is None else fs
    E = exclusion_floor(M,ell,fs)
    U,C = bounds(M,ell,fs)
    return min(E+c+1-v for v,c in zip(U,C))


def max_cert(M,fs):
    lo,hi = 1,M//2+1
    assert cert(M,lo,fs)>=0
    while hi-lo>1:
        mid=(lo+hi)//2
        if cert(M,mid,fs)>=0:
            lo=mid
        else:
            hi=mid
    return lo,cert(M,lo,fs),None if lo==M//2 else cert(M,lo+1,fs)


def full_eligible(M,ell,B,d):
    # In direction coordinates, all holes must fit in an ell-term block.
    inv = pow(d,-1,M)
    z = sorted(b*inv%M for b in B)
    if len(z)<=1:
        return True
    gaps = [b-a for a,b in zip(z,z[1:])] + [M+z[0]-z[-1]]
    return max(gaps)>=M-ell+1


def audit():
    rng=Random(71120261208)
    counts=dict(prefix_checks=0,pair_checks=0,normalized_supports=0,projection_bounds=0,proper_checks=0,certificate_hall_checks=0,negative_controls=0)
    for M in range(2,121):
        fs=factor(M); ps=[p for p,_ in fs]; u=phi(M,fs)
        units=[d for d in range(1,M) if gcd(d,M)==1]
        for t,f in divisors(fs):
            for a in range(t+1):
                assert unit_prefix(a,[p for p,_ in f])==sum(gcd(j,t)==1 for j in range(1,a+1))
                counts['prefix_checks']+=1
        for ell in range(1,M//2+1):
            E=exclusion_floor(M,ell,fs); U,C=bounds(M,ell,fs)
            if M<=45:
                vals=[]
                for delta in range(1,M):
                    actual=sum(min(delta*pow(d,-1,M)%M,-delta*pow(d,-1,M)%M)>=ell for d in units)
                    t=M//gcd(delta,M); expected=u-2*(u//phi(t))*unit_prefix((ell*t-1)//M,[p for p,_ in factor(t)])
                    assert actual==expected
                    vals.append(actual); counts['pair_checks']+=1
                assert E==min(vals)
            if M<=22:
                supports=([i for i in range(ell) if mask>>i&1] for mask in range(1<<ell))
            else:
                supports=([i for i in range(ell) if rng.randrange(4)==0] for _ in range(5))
            for B in supports:
                counts['normalized_supports']+=1
                mask=sum(1<<i for i,p in enumerate(ps) if len({b%p for b in B})<p)
                assert len(B)<=U[mask]; counts['projection_bounds']+=1
                proper=sum(phi(M//g) for g,_ in divisors(fs) if g>1 and g<M and len({b%g for b in B})==g)
                assert proper>=C[mask]; counts['proper_checks']+=1
                if len(B)>=2:
                    excluded=sum(not full_eligible(M,ell,B,d) for d in units)
                    assert excluded>=E
                    if min(e+c+1-v for e,c,v in [(E,c,v) for c,v in zip(C,U)])>=0:
                        assert excluded+proper>=len(B)-1
                        counts['certificate_hall_checks']+=1
    # Sharp obstruction at M=9, ell=4 (k=5): holes {0,3} admit all directions.
    assert all(full_eligible(9,4,[0,3],d) for d in range(1,9) if gcd(d,9)==1)
    assert cert(9,4)<0; counts['negative_controls']+=1
    # Explicit larger squarefree examples; the factorization is supplied, not trial division.
    ps=[2,3,5,7,11,13,17,19,23,29,31,37]
    examples=[]
    for r in range(4,len(ps)+1):
        fs=[(p,1) for p in ps[:r]]; M=prod(ps[:r]); u=phi(M,fs)
        ell,margin,next_margin=max_cert(M,fs)
        examples.append(dict(M=M,phi=u,certified_complement=ell,margin=margin,next_margin=next_margin,previous_raw_complement=M*u//(M+2*u)))
    return dict(scope='Exact finite Python checks of new projection criterion; not Lean or stock acceptance',counts=counts,primorials=examples,failures=0)

if __name__=='__main__':
    print(json.dumps(audit(),indent=2))
