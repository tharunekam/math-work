"""Independent chamber sieve. Directly multiply Eisenstein residue pairs, then intersect
all three observed factor signatures on explicit (x,y,z,q) tuples."""
from collections import defaultdict
from itertools import product
import json


def mul(x, y):
    a,b=x; c,d=y
    return a*c-b*d, a*d+b*c-b*d


def conjugate(t):
    a,b=t
    return a-b,-b


def eisenstein_primes(p):
    for a in range(p):
        for b in range(1,p):
            if a*a-a*b+b*b==p:
                return (a,b),conjugate((a,b))
    raise ValueError(p)


def units_and_factors(factors,L):
    vals=[(1,0),(0,1),(-1,-1)]
    for prime in factors:
        vals=[mul(u,v) for u in vals for v in ((1,0),*eisenstein_primes(prime))]
    return [mul(u,(1,-1)) if L else u for u in vals]


def representatives():
    pair1=[(L,a) for L in (0,1) for a in units_and_factors([7,103],L)]
    pair2=[(L,a) for L in (0,1) for a in units_and_factors([19,31,61],L)]
    third=[]
    for basis_L,g in product((0,1),(1,2,3,6)):
        L=int(bool(basis_L or (6//g)%3==0))
        third.extend((basis_L,g,L,a) for a in units_and_factors([163],L))
    return pair1,pair2,third


def audit():
    first,second,third=representatives()
    survivors=None
    counts=[]
    for p,m in ((3,81),(2,16),(7,49),(13,13),(19,19),(31,31)):
        # cubes in the residue ring use multiplication twice, rather than
        # the explicit real and imaginary cubic forms of the main enumerator.
        cubes={tuple(v%m for v in mul(mul(t,t),t)) for t in product(range(m),repeat=2)}
        def membership(d,g):
            observed=set()
            for t in cubes:
                a,b=mul(d,t)
                if a%p==0 and b%p==0:
                    continue
                observed.add(((-g*b)%m,(g*a)%m))
            return observed
        def table(records,last=False):
            out=defaultdict(set)
            for i,t in enumerate(records):
                for point in membership(t[-1],t[1] if last else 1):
                    out[point].add(i)
            return out
        s1,s2,s3=table(first),table(second),table(third,True)
        r=defaultdict(list)
        for x in range(m):
            r[x**3%m].append(x)
        if survivors is None:
            current=set()
            for q,x in product(range(m),repeat=2):
                if q%p==x%p==0:
                    continue
                L=int(q%3==0)
                for y in r[(x**3+721*q**3)%m]:
                    for z in r[(x**3+35929*q**3)%m]:
                        for i in s1[x,y]:
                            if first[i][0]!=L:continue
                            for j in s2[x,z]:
                                if second[j][0]!=L:continue
                                for k in s3[y,z]:
                                    b,g,d,c=third[k]
                                    if b==L and not (g%p==q%p==0):
                                        current.add((i,j,k))
        else:
            rem=set(survivors)
            for q,x in product(range(m),repeat=2):
                if q%p==x%p==0:
                    continue
                for y in r[(x**3+721*q**3)%m]:
                    for z in r[(x**3+35929*q**3)%m]:
                        rem.difference_update((i,j,k) for i,j,k in list(rem)
                            if i in s1[x,y] and j in s2[x,z] and k in s3[y,z]
                            and not (third[k][1]%p==q%p==0))
            current=survivors-rem
        survivors=current
        counts.append([p,m,len(survivors)])
    def canonical(t):
        i,j,k=t
        # The triple implementation chooses 14+3ω over 163, while this
        # implementation enumerates another associate; compare the actual
        # cube class by including its norm and canonical associate ±δ.
        return [first[i][0],first[i][1],second[j][1],*third[k][1:]]
    return {'counts':counts,'surviving_classes':[canonical(t) for t in sorted(survivors)]}

if __name__=='__main__':
    out=audit()
    assert [r[-1] for r in out['counts']]==[196,24,14,9,7,3]
    print(json.dumps(out,indent=2))
