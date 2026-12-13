"""Independent Cartesian replay of overlap.mjs; exact Python integers."""
import itertools
import json
import math
from collections import defaultdict, Counter


def mul(a, b):
    return a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]


def norm(a):
    return a[0]**2+a[1]**2


def conj(a):
    return a[0], -a[1]


def split(p):
    return next((x, math.isqrt(p-x*x)) for x in range(1, math.isqrt(p)+1)
                if x*x+math.isqrt(p-x*x)**2 == p)


def product(xs):
    z = (1, 0)
    for x in xs:
        z = mul(z, x)
    return z


def divide(z, h):
    a, b = mul(z, conj(h))
    d = norm(h)
    assert a % d == b % d == 0
    return a//d, b//d


def run():
    results = []
    for ps, r, m in [([5,13,17],9,12), ([5,13,101,109],25,16),
                     ([13,17,1009,1013],100,24), ([5,13,101,109,1009,1013],400,16)]:
        P = math.prod(ps)
        s = len(ps)
        factors = [split(p) for p in ps]
        choices = sorted(((x,y) for x in range(1,r+1) for y in range(r+1)
                          if r*r//4 <= x*x+y*y <= r*r and math.gcd(x*x+y*y,P)==1), key=norm)
        U = [choices[i*(len(choices)-1)//(m-1)] for i in range(m)]
        def word(w, mask):
            return product(conj(z) if (w>>k)&1 else z for k,z in enumerate(factors) if (mask>>k)&1)
        words = [word(w, (1<<s)-1) for w in range(1<<s)]
        D = [math.prod(p for k,p in enumerate(ps) if (w>>k)&1) for w in range(1<<s)]
        for kind in ('parity','split-largest','split-smallest'):
            def side(w):
                return w.bit_count()%2 if kind=='parity' else ((w>>(s-1))&1 if kind=='split-largest' else w&1)
            A = [(w,u,mul(words[w],U[u])) for w in range(1<<s) if not side(w) for u in range(m)]
            B = [(w,u,mul(words[w],U[u])) for w in range(1<<s) if side(w) for u in range(m)]
            assert len(A)==len(B) and len({z for _,_,z in A+B})==len(A)+len(B)
            palette = set()
            groups = defaultdict(Counter)
            fibersB = [defaultdict(list) for _ in B]
            maxpin = maxpinB = collisions = gcdchecks = 0
            spectrum_gcd = 0
            def check_fibers(pin, opp, fibers):
                nonlocal collisions
                w,u,_ = pin
                for fs in fibers.values():
                    for j,k in itertools.combinations(fs,2):
                        w1,u1,_ = opp[j]
                        w2,u2,_ = opp[k]
                        assert w1==w2
                        mismatch = w^w1
                        h = word(w,mismatch)
                        delta = (U[u1][0]-U[u2][0],U[u1][1]-U[u2][1])
                        divide(delta,mul(h,(1,1)))
                        assert norm(delta)>=2*D[mismatch] and norm(delta)%(2*D[mismatch])==0
                        collisions += 1
            for i,(w,u,a) in enumerate(A):
                fibers = defaultdict(list)
                for j,(v,t,b) in enumerate(B):
                    L = (a[0]-b[0])**2+(a[1]-b[1])**2
                    assert L>0 and math.gcd(L,P)==P//D[w^v]
                    gcdchecks += 1
                    palette.add(L)
                    spectrum_gcd = math.gcd(spectrum_gcd,L)
                    fibers[L].append(j)
                    fibersB[j][L].append(i)
                    groups[w,v][L] += 1
                maxpin = max(maxpin,max(map(len,fibers.values())))
                check_fibers(A[i],B,fibers)
            for j,fs in enumerate(fibersB):
                maxpinB = max(maxpinB,max(map(len,fs.values())))
                check_fibers(B[j],A,fs)
            # For every pin, large mismatch word classes are fully injective
            # and have disjoint palettes from the other word classes.
            boundA = max(sum(m for v in range(1<<s) if side(v) and D[w^v]>2*r*r)
                         for w in range(1<<s) if not side(w))
            boundB = max(sum(m for w in range(1<<s) if not side(w) and D[w^v]>2*r*r)
                         for v in range(1<<s) if side(v))
            assert len(palette)>=max(boundA,boundB)
            results.append(dict(ps=ps,r=r,m=m,type=kind,n=len(A),K=len(palette),
                                maxPin=maxpin,maxPinB=maxpinB,gcdLabels=str(spectrum_gcd),
                                gcdchecks=gcdchecks,collision_pairs=collisions,
                                large_mismatch_bound=max(boundA,boundB)))
    return results


if __name__ == '__main__':
    print(json.dumps(run(),indent=2))
