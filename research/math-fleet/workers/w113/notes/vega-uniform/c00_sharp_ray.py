"""Exact coefficient checks for a sharp, strictly admissible ray in C00."""
from fractions import Fraction as Q
from itertools import combinations
import json
from uniform_vega import adjacent


def original_form(x,y):
    return sum(x[i]*y[j] for i in range(13) for j in range(13) if adjacent(2,i,j))


def certify():
    vertices=range(13)
    cycle=(0,5,6,7,8)
    c=[Q(i in cycle,5) for i in vertices]
    u=[Q(1,13)]*13
    s0=[Q(v,10) for v in (2,0,0,0,0,0,2,0,1,0,0,0,0)]
    su=[Q(v,26) for v in (2,2,0,0,2,0,2,0,1,0,2,2,0)]
    def valid_half(x,w):
        return sum(x)==Q(1,2) and all(0<=a<=b for a,b in zip(x,w))
    assert valid_half(s0,c) and valid_half(su,u)
    assert all(adjacent(2,i,j)==((s-t)%5 in (1,4))
               for s,i in enumerate(cycle) for t,j in enumerate(cycle))
    independent=[]
    for mask in range(2**13):
        ids=[i for i in vertices if mask >> i & 1]
        if not any(adjacent(2,i,j) for i,j in combinations(ids,2)):
            independent.append(ids)
    assert len(independent)==177
    max_independent=lambda w:max(sum(w[i] for i in v) for v in independent)
    assert [max_independent(w) for w in (c,u)]==[Q(2,5),Q(5,13)]
    for w in (c,u):
        assert sum(w)==1 and min(w)>=0 and sum(w[:5])<=Q(1,2)
        assert w[6]<=w[5] and w[8]<=w[5] and w[9]<=w[8]
        assert all(w[i]+w[(i+1)%5]<=Q(1,5)<Q(11,50) for i in range(5))
    assert u[4]>0 and sum(abs(a-b) for a,b in zip(c,u))==Q(16,13)
    energy=[original_form(c,c),original_form(c,u),original_form(u,u)]
    half=[original_form(s0,s0),original_form(s0,su),original_form(su,su)]
    assert energy==[Q(2,5),Q(23,65),Q(56,169)] and min(energy)>Q(4,25)
    assert half==[Q(1,25),Q(3,130),Q(6,169)] and max(half[1:])<Q(1,25)
    corners={}
    for mask in range(32):
        chosen=[i for i in range(5) if mask>>i&1]
        edges=sum(i in chosen and (i+1)%5 in chosen for i in range(5))
        coeff=2+edges-len(chosen)
        assert coeff>=0
        corners[str(mask)]=coeff
    return {'support':cycle,'c':[str(q) for q in c],'uniform':'1/13',
            'half_at_c':[str(q) for q in s0],'half_at_uniform':[str(q) for q in su],
            'full_ordered_cc_cu_uu':list(map(str,energy)),'half_ordered_cc_cu_uu':list(map(str,half)),
            'l1_endpoints':'16/13','max_independent_at_endpoints':['2/5','5/13'],
            'uniform_interior_core_pair_bound':'1/5','all_independent_sets':len(independent),
            'cycle_multiaffine_corner_coefficients':corners}


if __name__=='__main__':
    print(json.dumps(certify(),indent=2))
