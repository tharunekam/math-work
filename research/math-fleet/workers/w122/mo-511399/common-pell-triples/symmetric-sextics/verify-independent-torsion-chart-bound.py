"""Certify the maximum number of named sections on a single positive integral chart."""
from itertools import combinations
from math import gcd, prod
from collections import Counter

from sympy import Poly, cancel, factorint, gcd as poly_gcd, resultant, symbols

t = symbols("t")
a = (t**2 + 2*t - 1) / (1+t**2)
c = (1 + 2*t - t**2) / (1+t**2)
u = cancel(a*c)
v = cancel((c**2-a**2)/2)
H = t**4-6*t**2+1
B = (1+t**2)**2
L = cancel(4*(4*u**2-1)/u)
A = cancel((4*u**2+1)**2/u**2)
scale = (H*B)**2
offset = 32*H*(4*H**2-B**2)*t*(1-t**2)
E = (4*H**2+B**2)**2-offset
F = (4*H**2+B**2)**2+offset
gap_factors = [t, t-1, t+1, t*t-3, 3*t*t-1, t*t-4*t+1,
               t*t-2*t-1, t*t+2*t-1, t*t+4*t+1]
assert abs(Poly((F-E).expand(),t).LC()) == abs(Poly(64*prod(gap_factors),t).LC())
assert Poly(F-E,t) in (Poly(64*prod(gap_factors),t), Poly(-64*prod(gap_factors),t))

def coefficients(f):
    return tuple(map(int, f.all_coeffs()))

def value(coeffs, x, modulus):
    y = 0
    for a in coeffs:
        y = (x*y+a) % modulus
    return y

def local_exponent(f,g,p):
    # Primitive projective pairs have a unit second coordinate, or else a unit
    # first coordinate and the other affine ratio is divisible by p.
    direct = (coefficients(f),coefficients(g))
    patches = [direct, tuple(a[::-1] for a in direct)]
    residues = [(0,0), (1,0)]
    modulus = 1
    for exponent in range(1,65):
        next_residues = []
        for patch,r in residues:
            for x in range(r,p*modulus,modulus):
                if patch and x % p:
                    continue
                if all(value(a,x,p*modulus)==0 for a in patches[patch]):
                    next_residues.append((patch,x))
        if not next_residues:
            return exponent-1
        modulus *= p
        residues = next_residues
    raise ArithmeticError("valuation unresolved")

def gcd_bound(f,g):
    res = int(resultant(f,g))
    assert res
    return prod(int(p)**local_exponent(f,g,int(p)) for p in factorint(abs(res)))

marks = [a,-a,1,-1,c,-c,1/(4*u)]
sections = []
rows = []
branches = (0,E,F)
for mark in marks:
    X = cancel(L*(mark-u))
    Z = cancel(scale*(A+X+L**2*v**2/X))
    sections.append(coefficients(Poly(Z,t)))
    for j,r in enumerate(branches):
        s,w = branches[(j+1)%3], branches[(j+2)%3]
        num,den = cancel(r+(r-s)*(r-w)/(Z-r)).as_numer_denom()
        num,den = Poly(num,t),Poly(den,t)
        assert num.degree()==den.degree()+16 and den.degree() in (4,16)
        rows.append((num,den,gcd_bound(num,den)))

def homogeneous(coeffs,m,n):
    z = coeffs[0]
    power = 1
    for a in coeffs[1:]:
        power *= n
        z = z*m+a*power
    return z

branch_forms = [coefficients(Poly(pol,t)) for pol in (E,F)]
counts = Counter()
for n in range(2,256):
    for m in range(1,n):
        if gcd(m,n)!=1:
            continue
        p,q = sorted(homogeneous(f,m,n) for f in branch_forms)
        roots = (0,p,q)
        assert 0<p<q
        possible = set()
        for i,section in enumerate(sections):
            Z = homogeneous(section,m,n)
            for j,r in enumerate(roots):
                den = Z-r
                if den==0:
                    continue
                num = r*den+(r-roots[(j+1)%3])*(r-roots[(j+2)%3])
                if den<0:
                    num,den = -num,-den
                if num<=2*q*den:
                    continue
                cancel_by = gcd(num,den)
                num //= cancel_by
                den //= cancel_by
                if q*(q-p)*den**2 < gcd(num,p)*num:
                    possible.add(i)
        counts[len(possible)] += 1
assert counts=={0:19210,1:609}
print("finite denominators",dict(counts),flush=True)

def bounds(coeffs,J,w):
    # Coefficients of J^d*f((w+s)/J), for s in [0,1].
    terms = [coeffs[0]]
    power = 1
    for a in coeffs[1:]:
        nxt = [0]*(len(terms)+1)
        for j,h in enumerate(terms):
            nxt[j] += w*h
            nxt[j+1] += h
        power *= J
        nxt[0] += a*power
        terms = nxt
    lo = terms[0]+sum(x for x in terms[1:] if x<0)
    hi = terms[0]+sum(x for x in terms[1:] if x>0)
    return max(0,lo,-hi), max(abs(lo),abs(hi))

gap_coeffs = [coefficients(Poly(f,t)) for f in gap_factors]
int_rows = [(coefficients(N),coefficients(D),C) for N,D,C in rows]

def possible_rows(w,J):
    lower = [bounds(f,J,w)[0] for f in gap_coeffs]
    gap = []
    for omit in range(-1,len(lower)):
        degree = 0 if omit<0 else len(gap_coeffs[omit])-1
        g = 64*prod(x for j,x in enumerate(lower) if j!=omit)
        gap.append((g,degree))
    q_lower = (J**2+w**2)**8
    active = set()
    for i,(num,den,C) in enumerate(int_rows):
        D = bounds(den,J,w)[0]
        N = bounds(num,J,w)[1]
        k = len(den)-1
        if N < 2*q_lower*D:
            continue
        if any(g*D**2*J**(k+16)*256**(k-d) >= C*N*J**(15-d+2*k)
               for g,d in gap):
            continue
        active.add(i)
    return active

def pairs_on(w,J):
    return {(i,j) for i,j in combinations(sorted(possible_rows(w,J)),2) if i//3!=j//3}

pairs = set()
coarse_cells = []
for w in range(512):
    if w in (180,181,243,244):
        coarse_cells.append(w)
    else:
        pairs |= pairs_on(w,512)
for w in coarse_cells:
    for sub in range(w*64,(w+1)*64):
        pairs |= pairs_on(sub,32768)
expected = {(4,17):(0,1,25600), (5,13):(0,1,25600), (7,11):(4,12,6400),
            (7,18):(16,196608,4), (11,18):(16,196608,4)}
assert pairs == set(expected)
for i,j in sorted(pairs):
    U,V = rows[i][0],rows[j][0]
    G = poly_gcd(U,V)
    h = G.degree()
    size = sum(map(abs,coefficients(G)))
    C = gcd_bound(U.exquo(G),V.exquo(G))
    assert (h,size,C)==expected[i,j]
    if h<16:
        assert C*size < 256**(16-h)
    else:
        assert j==18
        D = rows[18][1]
        assert D==Poly(16*(t*t-2*t-1)**4*(t*t+2*t-1)**4,t)
        assert rows[18][2]==4096
        assert C*size*256 < 256**8
print("large denominators: five possible pairs, all common origins excluded",flush=True)
