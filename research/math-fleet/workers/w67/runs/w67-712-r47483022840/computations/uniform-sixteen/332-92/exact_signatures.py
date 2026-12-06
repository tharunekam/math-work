"""Independent exact degree and hole-geometry check for E=332, A=92 on 16 points."""
from collections import defaultdict
from functools import cache
from itertools import combinations, product
import sys


@cache
def patterns(h):
    def visit(n,low,total,squares,prefix):
        if n==0:
            if total==0 and squares==0:
                yield prefix
            return
        for u in range(low,4):
            if u*u<=squares and n*u<=total:
                yield from visit(n-1,u,total-u,squares-u*u,prefix+(u,))
    return tuple(visit(16,-3,-4,20-2*h,()))


@cache
def point(pattern,h_i,blank):
    result=[]
    for u in set(pattern):
        others=list(pattern)
        others.remove(u)
        subset={(0,0)}
        for w in others:
            subset |= {(k+1,s+w) for k,s in subset}
        degree=9-blank-u
        base=5*blank-16-h_i-u*(u+1)//2
        choices=tuple(g for g in range(8-u) if (degree,base-g) in subset and g>=5*blank-24+(20-sum(w*w for w in pattern))//2-h_i)
        if choices: result.append((u,choices))
    return tuple(result)


@cache
def outsider_weights(others,exempt):
    # Each outsider may send 0 to 3 arcs. Up to exempt arbitrary outsiders may
    # send fewer than 2. Bit w+4*d represents signed weight w at arc count d.
    states={(0,0):1}
    for u in others:
        new=defaultdict(int)
        for (d,scarce),values in states.items():
            for r in range(4):
                n=scarce+(r<2)
                if n<=exempt: new[d+r,n] |= values<<((u+4)*r)
        states=new
    result=defaultdict(int)
    for (d,n),values in states.items(): result[d] |= values
    return dict(result)


@cache
def feasible(pattern,types,exempt):
    for data in product(*(point(pattern,h,b) for h,b in types)):
        us=[u for u,gs in data]
        degree=27-sum(b for h,b in types)-sum(us)
        if degree<2*(13-exempt): continue
        others=list(pattern)
        for u in us:
            if u not in others: break
            others.remove(u)
        else:
            bits=outsider_weights(tuple(others),exempt).get(degree,0)
            for gs in product(*(choices for u,choices in data)):
                w=sum(5*b-16-h-u*(u+1)//2-g for (h,b),u,g in zip(types,us,gs))
                bit=w+4*degree
                if bit>=0 and bits>>bit & 1: return True
    return False


@cache
def possible(h,incidences,exempt):
    for blank in product(range(2,7),repeat=3):
        types=tuple(sorted(zip(incidences,blank)))
        if any(feasible(p,types,exempt) for p in patterns(h)): return True
    return False




def check_trace(h, trace):
    count = 0
    survivors = []
    for line in trace.splitlines():
        fields = line.split()
        if fields[0] == "excluded":
            a, b, c, exempt = map(int, fields[1:])
            assert not possible(h, (a, b, c), exempt), (h, fields)
            count += 1
        else:
            survivors.append(tuple(map(int, fields)))
    expected = [(21,26,38,41,3,12,48,0,0,0,0,0,0,0,0,0)] if h == 6 else []
    assert survivors == expected, (h, survivors)
    for masks in survivors:
        # The covers use disjoint vertices; each needs blank-degree sum >= 15.
        lhs = (0,1,2)
        rhs = (4,5,6)
        assert not set(lhs) & set(rhs)
        for i,j,k in [lhs,rhs]:
            assert masks[i] | masks[j] | masks[k] == (1<<h)-1
        misses = sum(h-masks[i].bit_count() for i in (*lhs,*rhs))
        assert 5*30 - 6*24 + misses == 27 > 20
    return count
