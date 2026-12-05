"""Certify possible characteristics of ≥5 Fibonacci torus hits at prime order q."""
import argparse
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations
from math import comb, gcd, prod
import json
from pathlib import Path

ALL_PHASES = False

from sympy import factorint


@cache
def factors(n):
    f = {int(p): int(e) for p, e in factorint(n).items()}
    assert n == prod(p**e for p, e in f.items())
    return f


@cache
def certify_prime(n):
    if n == 2:
        return True
    if n < 3 or n % 2 == 0:
        return False
    fs = factors(n - 1)
    if not all(certify_prime(r) for r in fs):
        return False
    for r in fs:
        a = 2
        while a < n and not (pow(a, n - 1, n) == 1 and gcd(pow(a, (n - 1)//r, n)-1, n) == 1):
            a += 1
        if a == n:
            return False
    return True


def allowed(points, q):
    xs, ys = zip(*points)
    return all(max(Counter(v).values()) <= 2 for v in
               (xs, ys, [(x+y) % q for x, y in points], [(x-y) % q for x, y in points]))


def representatives(q):
    n=q*q-1
    seen=bytearray(comb(n,3))
    pairs=[comb(i,2) for i in range(n)]
    triples=[comb(i,3) for i in range(n)]
    def index(a,b,c):
        return a-1+pairs[b-1]+triples[c-1]
    for nonzero in combinations(range(1, q*q), 3):
        if seen[index(*nonzero)]:
            continue
        points = [(0, 0)] + [divmod(i, q) for i in nonzero]
        for x0, y0 in points:
            for g in range(1, q):
                xs = [(g * (x-x0)) % q for x, _ in points]
                ys = [(g * (y-y0)) % q for _, y in points]
                for s in (1, -1):
                    transformed = sorted(x*q + (s*y) % q for x, y in zip(xs, ys))
                    assert transformed[0] == 0
                    seen[index(*transformed[1:])]=1
        yield points


def det_int(matrix):
    a = [r.copy() for r in matrix]
    n, prev, sign = len(a), 1, 1
    for j in range(n - 1):
        if not a[j][j]:
            k = next((k for k in range(j+1, n) if a[k][j]), None)
            if k is None:
                return 0
            a[j], a[k] = a[k], a[j]
            sign = -sign
        pivot = a[j][j]
        for k in range(j+1,n):
            for i in range(j+1,n):
                z = a[k][i]*pivot - a[k][j]*a[j][i]
                assert z % prev == 0
                a[k][i] = z//prev
        prev = pivot
    return sign*a[-1][-1]


def real_minimal(q):
    """C_j(Z)=z^j+z^-j, M(Z)=1+sum C_j through (q-1)/2."""
    n = (q-1)//2
    cs = [[2]+[0]*n, [0,1]+[0]*(n-1)]
    for _ in range(2,n+1):
        cs.append([a-b for a,b in zip([0]+cs[-1][:-1],cs[-2])])
    m = [int(i == 0) + sum(c[i] for c in cs[1:]) for i in range(n+1)]
    assert m[-1] == 1
    return cs,m


def real_norm(u, cs, m):
    q=len(u); n=(q-1)//2
    assert all(u[i]==u[-i] for i in range(1,n+1))
    v = [u[0]*int(i==0)+sum(u[j]*cs[j][i] for j in range(1,n+1)) for i in range(n+1)]
    v = [v[i]-v[-1]*m[i] for i in range(n)]
    rows=[]
    for _ in range(n):
        rows.append(v)
        w = [0]+v
        v = [w[i]-w[-1]*m[i] for i in range(n)]
    return abs(det_int(rows))


PERMS = [(s, (-1)**sum(s[i]>s[j] for i,j in combinations(range(4),2)))
         for s in permutations(range(4))]


def cofactors(pts,q):
    rows=[(0,x,-x,y,-y) for x,y in pts]
    us=[]
    for j in range(5):
        cols=[i for i in range(5) if i!=j]
        u=[0]*q
        for perm,sgn in PERMS:
            power=sum(rows[i][cols[perm[i]]] for i in range(4))%q
            u[power]+=sgn*(-1)**j
        us.append(u)
    return us


def conv(a,b):
    q=len(a);res=[0]*q
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                res[(i+j)%q] += x*y
    return res


def pair_mul(a,b,p):
    x,y=a; z,t=b
    return ((x*z+y*t)%p,(x*t+y*z+y*t)%p)


def pair_pow(a,n,p):
    result=(1,0)
    while n:
        if n&1:
            result=pair_mul(result,a,p)
        a=pair_mul(a,a,p)
        n//=2
    return result


@cache
def primitive(q,p):
    """Represent split or nonsplit Binet algebra by α²=α+1."""
    if p < 7 or p == q:
        return None
    leg=pow(5,(p-1)//2,p)
    assert leg in (1,p-1)
    order_bound=p-1 if leg==1 else 2*(p+1)
    if order_bound%q:
        return None
    while order_bound%q==0:
        order_bound//=q
    z=pair_pow((0,1),order_bound,p)
    if z==(1,0):
        return None
    while pair_pow(z,q,p)!=(1,0):
        z=pair_pow(z,q,p)
    powers=[(1,0)]
    for _ in range(1,q):
        powers.append(pair_mul(z,powers[-1],p))
    assert len(set(powers))==q and pair_mul(powers[-1],z,p)==(1,0)
    return powers


@cache
def squared_alpha_order(p):
    leg=pow(5,(p-1)//2,p)
    bound=p-1 if leg==1 else 2*(p+1)
    order=bound
    for r,e in factors(bound).items():
        assert certify_prime(r)
        for _ in range(e):
            candidate=order//r
            if pair_pow((0,1),candidate,p)!=(1,0):
                break
            order=candidate
    return order//gcd(2,order)


def fibonacci_phase(p,c,vals):
    # On the quadratic Binet algebra, conjugation exchanges U1,U2 and U3,U4.
    # The common normalization lambda must belong to F_p. Once lambda²=U3U4,
    # both phase tests lie in the cyclic norm-one group, even in the split algebra.
    from sympy import sqrt_mod
    yprod=pair_mul(vals[3],vals[4],p)
    assert yprod[1]==0 and yprod[0]
    if pow(yprod[0],(p-1)//2,p)!=1:
        return False
    root=int(sqrt_mod(yprod[0],p))
    d=squared_alpha_order(p)
    inv5=pow(5,-1,p)
    invw=(-inv5%p,2*inv5%p)
    if c==5:
        invw=pair_mul(invw,(-1,1),p) # alpha inverse for an odd base index
    for lam in (root,p-root):
        t=pow(lam,-1,p)
        a=pair_mul(vals[1],invw,p)
        x=(a[0]*t%p,a[1]*t%p)
        y=(vals[3][0]*t%p,vals[3][1]*t%p)
        if pair_pow(x,d,p)==(1,0) and pair_pow(y,d,p)==(1,0):
            return True
    return False


def reduced_maximum(q,p,us,c):
    powers=primitive(q,p)
    if powers is None:
        return 0
    best=0
    for g in range(1,q):
        phase=[powers[(g*i)%q] for i in range(q)]
        vals=[tuple(sum(a*xy[k] for a,xy in zip(u,phase))%p for k in (0,1)) for u in us]
        xprod=pair_mul(vals[1],vals[2],p);yprod=pair_mul(vals[3],vals[4],p)
        assert xprod[1]==yprod[1]==0
        if yprod[0]==0 or (xprod[0]-c*yprod[0])%p:
            continue
        if not ALL_PHASES and not fibonacci_phase(p,c,vals):
            continue
        traces=[]
        for a,b in [(vals[1],vals[2]),(vals[3],vals[4])]:
            vec=[]
            for j in range(q):
                t=pair_mul(a,phase[j],p);u=pair_mul(b,phase[-j],p)
                assert (t[1]+u[1])%p==0
                vec.append((t[0]+u[0])%p)
            traces.append(Counter(vec))
        assert vals[0][1]==0
        hits=sum(v*traces[1][(-vals[0][0]-x)%p] for x,v in traces[0].items())
        assert hits>=4
        best=max(best,hits)
    return best


def run(q):
    assert q>=7 and certify_prime(q)
    cs,m=real_minimal(q);counts=Counter(); candidates=defaultdict(set);exceptional=defaultdict(dict); witnesses={}
    for pts in representatives(q):
        counts['representatives']+=1
        if not allowed(pts,q):
            counts['three_on_line']+=1
            continue
        us=cofactors(pts,q)
        if any(len(set(v))==1 for v in us[1:]):
            counts['identically_zero_cofactor']+=1
            continue
        ab=conv(us[1],us[2]);cd=conv(us[3],us[4])
        for c in (-5,5):
            norm=real_norm([x-c*y for x,y in zip(ab,cd)],cs,m)
            assert norm
            fs=factors(norm)
            assert all(certify_prime(p) for p in fs)
            for p in fs:
                if primitive(q,p) is None:
                    continue
                candidates[c].add(p)
                hits=reduced_maximum(q,p,us,c)
                if hits>4 and hits>exceptional[c].get(p,4):
                    exceptional[c][p]=hits
                    witnesses[c,p]=pts
    return {'q':q,'phases':'all coefficient phases' if ALL_PHASES else 'actual Fibonacci phases','counts':dict(counts),'candidate_period_primes':{c:sorted(s) for c,s in candidates.items()},
            'exact_exceptions':{c:dict(sorted(s.items())) for c,s in exceptional.items()},
            'examples':{f'{c},{p}':pts for (c,p),pts in sorted(witnesses.items())},
            'norm_factorizations':factors.cache_info().misses,'proved_prime_certificates':certify_prime.cache_info().misses}


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('q',type=int)
    ap.add_argument('output',type=Path)
    ap.add_argument('--all-phases',action='store_true')
    args=ap.parse_args()
    ALL_PHASES=args.all_phases
    result=run(args.q)
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(result['q'],result['counts'],result['exact_exceptions'],flush=True)
