from math import gcd, lcm
from collections import Counter
import json
W=360360
mods=(8,9,5,7,11,13)
primes=(2,3,5,7,11,13)
# For ell>13, replace ell by congruent representative ell+W to keep exponents positive.
units={m:[u for u in range(m) if gcd(u,m)==1] for m in mods}
# precompute variable prime power residues for each exponent modulo component Euler phi.
powers={m:{e:{pow(u,e,m) for u in units[m]} for e in range(len(units[m]))} for m in mods}
def test(fixed, free, k):
    for m in mods:
        a=1
        for p,e in fixed:
            a=a*pow(p,e,m)%m
        want=(-k)%m
        if free is None:
            if a!=want:return False
        elif not any(a*u%m==want for u in powers[m][free%len(units[m])]):return False
    return True

def patterns(ell, forced):
    if len(forced)>3:return []
    out=[]
    # Single prime impossible: 2,3 forced. Two prime patterns.
    if len(forced)==2:
        out += [('two_A',[(2,ell*ell-1),(3,1)],None),('two_B',[(2,2*ell-1),(3,ell-1)],None),('two_C',[(2,ell-1),(3,2*ell-1)],None)]
        out += [('free_odd',[(2,ell-1),(3,ell-1)],1),('free_even',[(2,ell-1),(3,1)],ell-1)]
    elif len(forced)==3:
        for q in forced[1:]:
            out.append((f'fixed_odd_{q}',[(p,1 if p==q else ell-1) for p in forced],None))
    return out

def analyze():
    counts=Counter(); by=Counter(); examples={}; rows=[]; rejects=Counter(); mod5_class=0
    for a in range(W):
        if gcd(a,W)!=1:continue
        ell=a+W;k=2*(ell*ell-1)
        forced=tuple(p for p in primes if k%p==0)
        assert forced[:2]==(2,3)
        counts['units']+=1
        if ell*ell%9!=1 and ell*ell%5==4:mod5_class+=1
        candidates=patterns(ell,forced)
        passed=[name for name,fix,free in candidates if test(fix,free,k)]
        if not passed:
            rejects['too_many_forced' if len(forced)>3 else 'local_residue']+=1
        else:
            counts['survives']+=1
            rows.append([a,passed])
            for name in passed:
                by[name]+=1;examples.setdefault(name,a)
    return dict(W=W,counts=dict(counts),rejects=dict(rejects),mod5_class=mod5_class,patterns=dict(sorted(by.items())),examples=dict(sorted(examples.items())),rows=rows)
def prime_small(p):
    return p>=2 and all(p%d for d in range(2,__import__('math').isqrt(p)+1))
def summary():
    import hashlib
    j=analyze(); Q=10131543907; ps=[17,19,23,29,31,37,41]; seeds=[]
    for a,ell,b,q in [(2999,13100430744243839,10,3),(431,15457595223470831,6,5),(17,235538132749937,6,75479)]:
        assert ell%W==a and __import__('math').prod(ps)==Q and Q*Q>ell and (ell-1)%Q==0
        for p in ps:
            z=3 if a==17 and p==17 else 2
            assert prime_small(p) and pow(z,ell-1,ell)==1 and gcd(pow(z,(ell-1)//p,ell)-1,ell)==1
        assert prime_small(q) and gcd(q,b)==1
        k=2*(ell*ell-1); T=2*ell*ell
        assert (q*pow(b,ell-1,W)+k)%W==0 and (ell-1)%2==0 and 2**256>T+q
        seeds.append(dict(ell=str(ell),q=str(q),base=str(b),budget=str(T+q)))
    return dict(W=W,units=j['counts']['units'],survives=j['counts']['survives'],patterns=j['patterns'],mod5_class=j['mod5_class'],row_sha256=hashlib.sha256(json.dumps(j['rows'],separators=(',',':')).encode()).hexdigest(),seeds=seeds)
if __name__=='__main__':print(json.dumps(summary(),separators=(',',':')))
