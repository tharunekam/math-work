"""Exact Euler interval and congruence-lattice certificate for three-prime supports."""
from fractions import Fraction as Q
from functools import cache
from itertools import combinations
from math import gcd, isqrt, prod
import argparse

SCALE = 10**45


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def ceil(x):
    return -(-x.numerator // x.denominator)


def powers(q, height):
    values = [1]
    while values[-1]*q < 2**height:
        values.append(values[-1]*q)
    return values


def make_grid(r, s, height, limit):
    rp, sp = powers(r,height), powers(s,height)
    strips = Q(r*s, (r-1)*(s-1)) * (Q(1, 2**height) + Q(1, rp[-1]*r) + Q(1, sp[-1]*s))
    mass = ceil(SCALE*strips)
    candidates = []
    trial = [q for q in range(2, 150) if prime(q)]
    assert 2**height > limit
    for a in range(1, height+1):
        for x in rp:
            for y in sp:
                p = 1+(1<<a)*x*y
                if p in (3, r, s) or any(q != p and p % q == 0 for q in trial):
                    continue
                if pow(2,p-1,p) != 1 or pow(3,p-1,p) != 1:
                    continue
                if p <= limit:
                    candidates.append(p)
                else:
                    mass += (SCALE+p-1)//p
    candidates.sort()
    assert len(candidates) == len(set(candidates))
    remaining = [0]*(len(candidates)+1)
    remaining[-1] = mass
    for j in range(len(candidates)-1,-1,-1):
        remaining[j] = remaining[j+1]+(SCALE+candidates[j]-1)//candidates[j]
    return candidates, remaining


@cache
def log_row(r, s, p):
    # Optional modular certificate. Never discard a grid value lacking a certificate.
    n, rest, factors = p-1, p-1, []
    for q in (2,r,s):
        power = 1
        while rest % q == 0:
            power *= q
            rest //= q
        if power > 1:
            factors.append((q,power))
    assert rest == 1
    for g in range(2,min(p,800)):
        if pow(g,n,p) == 1 and all(pow(g,n//q,p) != 1 for q,_ in factors):
            break
    else:
        return None

    def logarithm(x):
        answer, modulus = 0, 1
        for q, qe in factors:
            digit_sum, place = 0, 1
            root = pow(g,n//q,p)
            digits = {pow(root,j,p):j for j in range(q)}
            while place < qe:
                residue = pow(x*pow(g,-digit_sum,p) % p,n//(q*place),p)
                digit_sum += place*digits[residue]
                place *= q
            answer += modulus*((digit_sum-answer)*pow(modulus,-1,qe) % qe)
            modulus *= qe
        assert modulus == n and pow(g,answer,p) == x % p
        return answer

    return n, tuple(logarithm(x) for x in (2,r,s))


def bezout(a,b):
    if not b:
        return a,1,0
    d,x,y = bezout(b,a%b)
    return d,y,x-(a//b)*y


def dot(v,w):
    return sum(x*y for x,y in zip(v,w))


def determinant(B):
    (a,b,c),(d,e,f),(g,h,i) = B
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)


def forces(B,row):
    n,v = row
    return all(dot(b,v) % n == 0 for b in B)


def intersect(B,row):
    n,v = row
    a = [dot(b,v) % n for b in B]
    index = n//gcd(n,*a)
    C = list(B)
    for j in (1,2):
        if a[j] == 0:
            continue
        d,x,y = bezout(a[0],a[j])
        u,w = C[0],C[j]
        C[0] = tuple(x*i+y*k for i,k in zip(u,w))
        C[j] = tuple((a[0]//d)*k-(a[j]//d)*i for i,k in zip(u,w))
        a[0],a[j] = d,0
    C[0] = tuple(index*i for i in C[0])
    assert forces(C,row) and abs(determinant(C)) == index*abs(determinant(B))
    return C


def verify(r,s):
    assert 5 <= r < s and prime(r) and prime(s)
    limit, height = (10**19,80) if (r,s)==(11,29) else (10**16,64)
    grid, remaining = make_grid(r,s,height,limit)

    def small_row(n,order):
        return order,tuple(next(i for i in range(order) if pow(2,i,n)==q%n) for q in (2,r,s))

    B = intersect([(1,0,0),(0,1,0),(0,0,1)],small_row(3,2))
    forbidden = [small_row(9,6)]
    nodes = prunes = 0
    completions = set()

    def visit(j,A,D,B,excluded):
        nonlocal nodes,prunes
        nodes += 1
        if 4*A <= 3*D:
            return
        if 4*A == 3*D+1 and (3*D+1) % (r*s) == 0:
            completions.add(D)
        next_p = grid[j] if j<len(grid) else limit+1
        M = max((8*r*s+1)//3,D*next_p)
        if 4*M*A*(SCALE-remaining[j]) > (3*M+1)*D*SCALE:
            return
        assert j<len(grid), ("unresolved interval",r,s,A,D)
        p = grid[j]
        row = log_row(r,s,p)
        if row is None:
            visit(j+1,A*(p-1),D*p,B,excluded)
            visit(j+1,A,D,B,excluded)
            return
        C = intersect(B,row)
        if any(forces(C,w) for w in excluded):
            prunes += 1
        else:
            visit(j+1,A*(p-1),D*p,C,excluded)
        if forces(B,row):
            prunes += 1
        else:
            visit(j+1,A,D,B,excluded+[row])

    visit(0,1,1,B,forbidden)
    expected = {27874645,2330987557377365} if (r,s)==(11,29) else set()
    assert completions == expected, (r,s,completions)
    return len(grid),nodes,prunes,sorted(completions)


def verify_witnesses():
    for primes_m, exponents in [
        ([5,17,353,929], (18,1,1)),
        ([5,17,353,929,83623937], (36,2,2)),
    ]:
        assert all(prime(p) for p in primes_m) and len(primes_m)==len(set(primes_m))
        m, phi = prod(primes_m), prod(p-1 for p in primes_m)
        t,b,c = exponents
        assert 4*phi == 3*m+1 == 2**t*11**b*29**c
        print("witness",m,phi,t,b,c)


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("bases",nargs="*",type=int)
    args = cli.parse_args()
    if args.bases:
        assert len(args.bases)==2
        pairs = [tuple(args.bases)]
    else:
        pairs = combinations([q for q in range(5,32) if prime(q)],2)
    total = count = 0
    for r,s in pairs:
        result = verify(r,s)
        count += 1
        total += result[1]
        print(r,s,*result,flush=True)
    print("pairs and visited nodes",count,total)
    verify_witnesses()
