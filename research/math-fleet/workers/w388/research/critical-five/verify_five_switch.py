from fractions import Fraction as F
from itertools import combinations, product
from math import prod
import json
from pathlib import Path


def rank(rows):
    a = [[F(t) for t in row] for row in rows]
    n = 0
    for j in range(len(a[0])):
        k = next((k for k in range(n, len(a)) if a[k][j]), None)
        if k is None:
            continue
        a[n], a[k] = a[k], a[n]
        z = a[n][j]
        a[n] = [q/z for q in a[n]]
        for k in range(len(a)):
            if k != n:
                z = a[k][j]
                a[k] = [v-z*t for v,t in zip(a[k],a[n])]
        n += 1
    return n


def forms(kind, x):
    if kind == 'edge':
        p,q = x
        return p,q,10*p-q
    u,v1,v2 = x
    if kind == 'shared_p':
        return u,v1,10*u-v1,v2,10*u-v2
    return u,v1,10*v1-u,v2,10*v2-u


def shifted_classes(kind):
    if kind == 'edge':
        return [(p,2) for p in (2,3)]
    if kind == 'shared_p':
        return [(p,2,2) for p in (2,3)]
    shared = 2 if kind == 'shared_q' else 3
    return [(shared,p1,p2) for p1,p2 in product((2,3), repeat=2)]


def acceptable_count(kind, ell, classes):
    return sum(all(f%ell for f in forms(kind,tuple(5*a+b for a,b in zip(xs,classes))))
               for xs in product(range(ell), repeat=len(classes)))


checks = {}
for kind in ('edge','shared_p','shared_q','shared_r'):
    dim = 2 if kind == 'edge' else 3
    fs = tuple(zip(*(forms(kind,tuple(int(i==j) for i in range(dim))) for j in range(dim))))
    assert rank(fs) == dim and all(rank([a,b]) == 2 for a,b in combinations(fs,2))
    partitions = []
    for i,v in enumerate(fs):
        others = [k for k in range(len(fs)) if k != i]
        for mask in range(1,2**len(others)-1):
            left = [k for j,k in enumerate(others) if mask & 1<<j]
            right = [k for k in others if k not in left]
            if all(rank([fs[k] for k in part]+[v]) > rank([fs[k] for k in part])
                   for part in (left,right)):
                partitions.append([left,right])
                break
        else:
            raise AssertionError((kind,i,'no complexity-one partition'))
    local = {}
    for ell in (2,3,5,7,11,13,17,19,23,29,31):
        found = {acceptable_count(kind,ell,classes) for classes in shifted_classes(kind)}
        expect = (1 if ell==2 else ell**dim if ell==5 else
                  (ell-1)*(ell-2)**(dim-1))
        assert found == {expect}, (kind,ell,expect,found)
        local[str(ell)] = {'good':expect,'total':ell**dim,
                           'factor':str(F(expect,ell**dim)*F(ell,ell-1)**len(fs))}
    checks[kind] = {'directions':fs,'rank':rank(fs),'partitions':partitions,'local':local}

# Exact integral of the kth power of an affine function on a rational segment.
def piece(a,b,f0,f1,k):
    return (b-a)*sum(f0**i*f1**(k-i) for i in range(k+1))/(k+1)

def Ip(k):
    return (piece(F(1),F(6,5),F(3,5),F(4,5),k)
            +piece(F(6,5),F(2),F(4,5),F(0),k))/10

def Iq(k):
    return (piece(F(1,5),F(4,5),F(1,50),F(2,25),k)
            +piece(F(4,5),F(1),F(2,25),F(2,25),k))

I,Jp,Jq = Ip(1),Ip(2),Iq(2)
assert I == Iq(1) == F(23,500)
assert (Jp,Jq)==(F(101,3750),F(37,12500))
M = I**2/(4*(Jp/2+2*Jq))
K = F(2,5)*(1+2*M)
assert (M,K) == (F(1587,58160),F(30667,72700)) and 2*M<F(1,10)
checks['archimedean']={'area':str(I),'shared_p_volume':str(Jp),'shared_q_volume':str(Jq),
                        'shared_r_volume':str(Jq),'matching':str(M),'liminf':str(K)}
print(json.dumps(checks,indent=2))
