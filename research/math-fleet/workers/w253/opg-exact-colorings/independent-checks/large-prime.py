"""Independent direct-integer audit of the large-prime triangle construction."""
from hashlib import sha256
from itertools import product
import json
from math import gcd, isqrt, prod

def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n) + 1))

def factors(p):
    if p <= 44:
        return (13, 17, 19, 23)
    if p <= 205:
        return (31, 37, 41, 43)
    if p < 512:
        return (181, 191, 193, 197)
    n = (p - 1) // 16
    return tuple(next(q for q in range(x + 1, 2 * x + 1) if prime(q))
                 for x in (n, 2*n, 4*n, 8*n))

def audit():
    prime_inputs = [29,31,37,41,43,47,53,97,193,197,199,211,223,251,
                    401,503,509,521,523,541,769,1021,1031]
    cases = []
    selected_repetitions = 0
    for p, variant, u in product(prime_inputs, range(3), range(3)):
        assert prime(p)
        q4 = factors(p)
        assert len(set(q4)) == 4 and all(prime(q) and 5 <= q < p for q in q4)
        P = prod(q4)
        assert 48*p*p <= P
        g0 = prod(q for q in range(3,p) if prime(q))
        extra = (1, 2**3 * 3**2, q4[0] * q4[-1])[variant]
        g = g0 * extra
        assert g % p and all(g % q == 0 for q in range(3,p) if prime(q))
        m, c = g+u, 2*g+u
        z, rem = divmod(g,P)
        assert rem == 0 and z > 0
        M = 2*z
        N = 5*M
        assert gcd(p,M)==1 and 4*p*p*(N+1) <= g
        r = (c-1)%p
        h0 = ((m-r-2)*pow(p,-1,M))%M
        hits = []
        for j in range(5):
            h = h0+j*M
            d = r+p*h
            assert h<N and d<p*N and (d+2-m)%M==0
            if all((d+1-m)%q for q in q4 if M%q):
                hits.append(d)
        assert hits
        d = hits[0]
        b, rem = divmod(c-1-d,p)
        assert rem==0
        L = 2*((b//3-1)//2)+1
        e = b-3*L
        assert L>0 and L%2==1 and d<=L and 0<=e<=5
        assert c==p*(3*L+e)+d+1 and 3*L+e+d+1<m and p*(L+e)+d+1<m
        assert all((m-1-d)%i for i in range(2,p+1))
        selected_repetitions += any(M%q==0 for q in q4)
        cases.append([p,variant,u,q4,str(g),str(d),len(hits)])
    digest=sha256(json.dumps(cases,separators=(',',':')).encode()).hexdigest()
    return {'ordered_cases':len(cases),'dependent_auxiliary_factor_cases':selected_repetitions,
            'p_min':prime_inputs[0],'p_max':prime_inputs[-1],'case_output_sha256':digest}

if __name__=='__main__':
    print(json.dumps(audit(),sort_keys=True))
