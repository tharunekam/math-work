"""Exact hyperbolic principal conjugacy classes and odd girth for the registered marking."""
from functools import lru_cache
from math import isqrt


@lru_cache(maxsize=None)
def alpha_bound_fourth(length):
    # tr(C3^k), C3=[[3,1],[1,0]], is floor(lambda^k+lambda^-k) for k>=1.
    p, q = 2, 3
    for _ in range(length):
        p, q = q, 3*q + p
    return p


def admissible(trace, length):
    return (trace*trace-2)**2 - 2 <= alpha_bound_fourth(length)


def divisors(m):
    if m < 1:
        return []
    rem = m
    values = [1]
    p = 2
    while p*p <= rem:
        if rem % p == 0:
            q = 1
            old = list(values)
            while rem % p == 0:
                q *= p
                rem //= p
                values.extend(d*q for d in old)
        p = 3 if p == 2 else p + 2
    if rem > 1:
        values += [d*rem for d in values]
    return values


def positive_cycle(matrix):
    """Canonical cyclic lengths starting at L, modulo orientation-preserving conjugacy."""
    a,b,c,d = matrix
    assert a*d-b*c == 1 and min(a,b,c,d)>0
    runs = []
    while (a,b,c,d) != (1,0,0,1):
        if b>=a and d>=c:
            k=min(v//u for v,u in ((b,a),(d,c)) if u)
            b,d=b-k*a,d-k*c
            sign=0  # L = T
        else:
            assert a>=b and c>=d
            k=min(v//u for v,u in ((a,b),(c,d)) if u)
            a,c=a-k*b,c-k*d
            sign=1  # P = S T^-1 S projectively
        assert k>0
        runs.append((sign,k))
    runs.reverse()
    if runs[0][0] == runs[-1][0]:
        runs[0] = runs[0][0],runs[0][1]+runs[-1][1]
        runs.pop()
    assert len(runs)%2==0
    return min(tuple(k for _,k in (runs[i:]+runs[:i])) for i,(s,_) in enumerate(runs) if s==0)


def stratum(n, k, ell, odd=False):
    """Emit possibly repeated PSL2(Z) classes with tr=2*sign+k*n^2 and length <=ell."""
    for sign in (-1,1):
        tr=2*sign+k*n*n
        if tr<3 or not admissible(tr,ell) or (odd and tr%2):
            continue
        # Both diagonal entries are positive. x,y>=1 when sign=-1.
        low = 1 if sign==-1 else 0
        for x in range(max(low,(k*n+1)//2),k*n-low+1):
            y=k*n-x
            t=x*y+sign*k
            for q in divisors(t):
                r=t//q
                M=(sign+n*x,n*q,n*r,sign+n*y)
                # Pick a cyclic starting run L and final run P. Then the first
                # row dominates the second, and the first column the second.
                if min(M[1],M[2]) < M[3] or max(M[1],M[2]) > M[0]:
                    continue
                if odd and (M[0]%2,M[1]%2,M[2]%2,M[3]%2)==(1,0,0,1):
                    continue
                cyclic=positive_cycle(M)
                cost=sum(cyclic)+len(cyclic)
                if cost<=ell and (not odd or cost%2):
                    yield cost,cyclic,sign,M


def spectrum(n, ell):
    """Return all hyperbolic PSL2(Z) conjugacy classes of principal loops through ell."""
    if n<2 or ell<1:
        raise ValueError('n>=2 and ell>=1 required')
    classes={}
    k=1
    while admissible(k*n*n-2,ell):
        for cost,word,sign,m in stratum(n,k,ell):
            classes[word]=(cost,sign,m)
        k+=1
    return classes


def first_odd(n):
    """Exact odd systole. For even levels the marked graph is bipartite."""
    if n<2:
        raise ValueError('n>=2 required')
    if n%2==0:
        return None
    best=n
    winners={}
    k=2
    while admissible(k*n*n-2,best):
        for cost,word,sign,m in stratum(n,k,best,odd=True):
            if cost<best:
                best=cost
                winners={}
            if cost==best:
                winners[word]=(sign,m)
        k+=2
    return {'n':n,'odd_girth':best,'parabolic_tie':best==n,'hyperbolic_classes':len(winners),
            'example':next(iter(winners.items()),None),'largest_tested_even_stratum':k-2}


if __name__=='__main__':
    import argparse,json
    ap=argparse.ArgumentParser()
    ap.add_argument('levels',nargs='+',type=int)
    ap.add_argument('--spectrum',type=int)
    args=ap.parse_args()
    for n in args.levels:
        if args.spectrum is None:
            print(json.dumps(first_odd(n),separators=(',',':')),flush=True)
        else:
            v=spectrum(n,args.spectrum)
            rows=[{'cost':c,'cyclic':w,'sign':s,'matrix':m} for w,(c,s,m) in v.items()]
            print(json.dumps({'n':n,'limit':args.spectrum,'hyperbolic':rows},separators=(',',':')),flush=True)
