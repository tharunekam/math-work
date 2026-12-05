"""All puncture gluings of a cyclic index-three carrier with a degree-five carrier.

Python 3.9+; integer bit masks represent actual vertices. Every reported minor
uses literal incident tetrahedra. A tree row has exactly two ±1 coefficients;
the residual one- or two-row determinant is exact after integral leaf pivots.
"""
import itertools
import json
import random
from collections import Counter, defaultdict

def mask(vertices):
    return sum(1 << i for i in vertices)

def members(t):
    return [i for i in range(t.bit_length()) if t >> i & 1]

def oriented_boundary(t):
    return [(t ^ (1 << i), (-1)**j) for j, i in enumerate(members(t))]

def cyclic_three():
    full = 255
    conjugates = lambda t: [tuple((i+k)%7 if i<7 else i for i in t) for k in range(7)]
    families = [conjugates(t) for t in [(0,1,2),(0,1,4),(0,2,7),(0,3,7)]]
    columns = sorted(full ^ mask(t) for orb in families for t in orb)
    punctures = [full ^ mask(orb[0]) for orb in families]
    assert len(set(columns)) == 28
    return columns,punctures

def double_suspended_five():
    # Base circle 0,1,2; rim of degree-five cover 3..17; split tip 18..20.
    tips = (18,19,20)
    families = [[],[],[]]
    for i in range(15):
        b,j = i%3,(i+1)%3
        r,s = 3+i,3+(i+1)%15
        families[0].append(mask((r,s,*tips)))
        for pair in itertools.combinations(tips,2):
            families[1].append(mask((b,j,s,*pair)))
            families[2].append(mask((b,r,s,*pair)))
    assert [len(x) for x in families] == [15,45,45]
    return sorted(t for family in families for t in family),[a[0] for a in families]

def glue(A,B,hole_A,hole_B,perm):
    av,bv = members(hole_A),members(hole_B)
    relabel = {u:av[i] for u,i in zip(bv,perm)}
    for j,u in enumerate(i for i in range(21) if i not in relabel):
        relabel[u] = 8+j
    tops = [t for t in A if t!=hole_A]
    tops += [mask(relabel[u] for u in members(t)) for t in B if t!=hole_B]
    assert len(tops) == len(set(tops)) == 131
    return sorted(tops)

def incidence(tops):
    rows = defaultdict(list)
    for i,t in enumerate(tops):
        for ridge,sgn in oriented_boundary(t):
            rows[ridge].append((i,sgn))
    return rows

def choose_witness(tops, seed):
    rows = incidence(tops)
    ordinary = sorted(r for r,x in rows.items() if len(x)==2)
    singular = sorted(set(rows)-set(ordinary))
    if any(len(rows[r])<2 for r in singular):
        raise ValueError("carrier did not close")
    order = ordinary[:]
    if seed:
        random.Random(seed).shuffle(order)
    parent = list(range(len(tops)))
    def root(i):
        while i != parent[i]:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i
    tree = [[] for _ in tops]
    for ridge in order:
        (i,a),(j,b) = rows[ridge]
        p,q = root(i),root(j)
        if p!=q:
            parent[q] = p
            tree[i].append((j,-a*b,ridge))
            tree[j].append((i,-a*b,ridge))
    if len({root(i) for i in range(len(tops))})!=1:
        return None
    orient = [0]*len(tops); orient[0] = 1
    tour = [0]; incoming = {0:(-1,0)}
    for i in tour:
        for j,flip,r in tree[i]:
            if j not in incoming:
                incoming[j]=(i,r)
                orient[j]=orient[i]*flip
                tour.append(j)
    totals = [sum(orient[i]*a for i,a in rows[r]) for r in singular]
    for j,d in enumerate(totals):
        if abs(d)==1:
            return seed,0,singular[j],0,d
    # Sums on each descendant subtree; deleting its incoming tree edge leaves
    # two connected ordinary trees and a 2 by 2 signed physical quotient.
    sums = [[0]*len(singular) for _ in tops]
    for j,r in enumerate(singular):
        for i,a in rows[r]:
            sums[i][j] = orient[i]*a
    for i in reversed(tour[1:]):
        p,edge = incoming[i]
        values = sums[i]
        for j,x in enumerate(values):
            for k in range(j):
                d = x*totals[k] - values[k]*totals[j]
                if abs(d)==1:
                    return seed,edge,singular[j],singular[k],d
        sums[p] = [x+y for x,y in zip(sums[p],values)]
    return None

def main():
    A,aa=cyclic_three(); B,bb=double_suspended_five()
    witnesses=[]; counts=Counter(); failed=[]
    for i,a in enumerate(aa):
        for j,b in enumerate(bb):
            for perm in itertools.permutations(range(5)):
                T=glue(A,B,a,b,perm)
                for seed in range(15):
                    w=choose_witness(T,seed)
                    if w is not None:
                        witnesses.append([i,j,list(perm),*w])
                        counts[(i,j,seed)]+=1
                        break
                else:
                    failed.append([i,j,perm])
            print(i,j,"certified",len(witnesses),"pending",len(failed),flush=True)
    print("total",len(witnesses),"pending",len(failed),"seeds",Counter(row[3] for row in witnesses))
    with open("puncture-unit-rows.json","w") as f:
        json.dump(witnesses,f,separators=(",",":"))
    with open("puncture-unresolved.json","w") as f:
        json.dump(failed,f,separators=(",",":"))
if __name__ == "__main__":
    main()
