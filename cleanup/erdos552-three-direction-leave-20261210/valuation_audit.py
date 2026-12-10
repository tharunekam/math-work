"""Independent exact searches for upper-square directional-leave parameters.
Run: python valuation_audit.py [bound]. Requires sympy for prime enumeration
and the CRT search's factorizations. No graph construction or Lean verdict.
"""
import json, sys
from math import isqrt
from sympy import primerange, factorint, primepi


def upper_square(q, k):
    if not (4 <= k < q and k % 2 == 0):
        return False
    e, rem = divmod(k * (q-k), q-1)
    if rem:
        return False
    s = isqrt(q+e)
    return s*s == q+e and k % (2*s) == 0


def crt_search(p, a):
    q = p**a
    # Factor p^a-1 using p-1 separately. Shared factors must be combined.
    f = factorint(p-1)
    for r, e in factorint((q-1)//(p-1)).items():
        f[r] = f.get(r, 0) + e
    M = q-1
    roots = [0]
    prod = 1
    for r, e in sorted(f.items()):
        modulus = int(r)**int(e)
        assert modulus > 1 and prod % int(r)
        inv = pow(prod, -1, modulus)
        roots = [x + prod*((y-x)*inv % modulus) for x in roots for y in (0,1)]
        prod *= modulus
    assert prod == M
    assert all(x*(x-1)%M == 0 for x in roots)
    # 0 represents the endpoint M, not a characteristic-divisible candidate.
    return sorted(k for k in roots if k%p == 0 and upper_square(q,k)), len(roots)


def valuation_search(p, a):
    q = p**a
    hits, tests, residues = [], 0, 0
    for b in range(a//4+1, (a-1)//2+1):
        P, Q = p**b, p**(a-2*b)
        assert P*P*Q == q
        # Strict Q < R^2 < 4Q/3, with p not dividing R.
        for R in range(isqrt(Q)+1, isqrt((4*Q-1)//3)+1):
            if R%p == 0:
                continue
            tests += 1
            s = P*R
            E = s*s-q
            D = q*q-4*(q-1)*E
            if D < 0:
                continue
            z = isqrt(D)
            if z*z != D:
                continue
            for num in {q-z,q+z}:
                if num%2:
                    continue
                k = num//2
                if upper_square(q,k):
                    assert k%p == 0 and k%(2*s)==0
                    t=k//s
                    assert t%Q in (1,Q-1)
                    assert (q-1+k)%(R*R)==0
                    hits.append(k)
                    residues+=1
    return sorted(set(hits)), tests, residues


def main(bound):
    # a=1 excluded by the prior proof; a=2 and 4 by the new valuation window.
    # For a>=3 enumerate every prime base, exactly up to the bound.
    counts, roots, tests, matches, survivors = {}, 0, 0, 0, []
    lo,hi=0,isqrt(bound)+1
    while hi-lo>1:
        mid=(lo+hi)//2
        if mid**3<=bound:lo=mid
        else:hi=mid
    for p in primerange(3, lo+1):
        p=int(p)
        a=3
        q=p**a
        while q<=bound:
            counts[a]=counts.get(a,0)+1
            first, n=crt_search(p,a)
            second, m, r=valuation_search(p,a)
            assert first==second,(p,a,first,second)
            roots+=n; tests+=m; matches+=r
            if first:
                survivors.append([p,a,first])
            q*=p; a+=1
    # Check exact enumeration counts independently.
    assert counts.get(3,0)==int(primepi(lo))-1
    assert counts.get(4,0)==int(primepi(isqrt(isqrt(bound))))-1
    print(json.dumps(dict(bound=bound, fields_exp_ge_3=sum(counts.values()), counts_by_exponent=counts,
        square_fields_exp_2=int(primepi(isqrt(bound)))-1, crt_roots=roots,
        valuation_candidates=tests, matches=matches, survivors=survivors), sort_keys=True))

if __name__=='__main__':
    main(int(sys.argv[1]) if len(sys.argv)>1 else 10**15)
