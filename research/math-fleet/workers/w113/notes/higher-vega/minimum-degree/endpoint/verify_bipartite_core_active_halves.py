"""Exact replay of bipartite phase layouts and the two tight-six selectors."""
import json
from fractions import Fraction as F
from itertools import combinations, product


def layouts():
    out = []
    for sides in product([1, 2, 3], repeat=3):
        blocks = [(i, b) for i in range(3) for b in range(2) if sides[i] >> b & 1]
        def edge(u, v):
            return u[0] != v[0] and u[1] != v[1]
        if any(not any(edge(u, v) for u in blocks for v in blocks if (u[0],v[0]) == (i,j))
               for i,j in combinations(range(3), 2)):
            continue
        if any(sides[i] == sides[j] == 3 for i,j in combinations(range(3), 2)):
            continue
        degrees = sorted(sum(edge(u, v) for v in blocks) for u in blocks)
        assert len(blocks) == 4 and degrees == [1, 1, 2, 2] and sides.count(3) == 1
        out.append(sides)
    assert len(out) == 6
    return out


def profiles():
    # Scale by 2160. Exact integer operations test every indexed rate on the grid.
    N = 2160
    ct = {2:0, 3:0}
    for d,h_min in [(2,N//15),(3,N//27)]:
        for h in range(h_min,N//12+1,2):
            s, r = N//3-h,N//6+h
            for a in range((d-1)*h+1,s//3+1,2):
                for b in range(a,(s-a)//2+1,2):
                    c = s-a-b
                    if 6*c >= N:
                        continue
                    t = [a,b,c]
                    for active in combinations(range(3),d):
                        q = [h if i in active else 0 for i in range(3)]
                        L = [2*y-z for y,z in zip(t,q)]
                        assert 3*(2*d*h+min(L)) > N
                        if any(2*t[i]+sum(q)-q[i] > N//3 for i in range(3)):
                            continue
                        if c < b+q[2]:
                            continue
                        if d == 2:
                            assert 2 not in active and c <= N//6-h
                        for j in [0,1]:
                            pure = min(r,t[j]+h)
                            twice_cost = pure*(2*t[j]-q[j])+(r-pure)*(2*c-q[2])
                            bound = F(17,900) if d==2 else F(163,8748)
                            assert twice_cost*bound.denominator <= 2*N*N*bound.numerator
                        ct[d] += 1
    return ct


def local_five_cycle():
    cyc = [{(i-1)%5,(i+1)%5} for i in range(5)]
    for i,j in combinations(range(5),2):
        assert cyc[i].isdisjoint(cyc[j]) == ((i-j)%5 in [1,4])
    for a,b,c in product(range(1,11),repeat=3):
        h = F(1,3)-F(a+b+c,120)
        s = F(a+b+c,120)
        lhs = 1-2*s - (F(2,3)-3*F(a+b,120)/2+h)
        assert lhs == (s-3*F(c,120))/2


def identities():
    for i in range(30):
        h = F(i,360)
        c = F(1, 8)
        r = F(1,6)+h
        expr = r*(c-h/2)-3*h*(2*c-F(1,3)+3*h)
        assert expr == (F(1,6)-5*h)*c+11*h/12-19*h*h/2
        z = F(1,9)+h/3
        expr = (F(1,6)-5*h)*z+11*h/12-19*h*h/2
        assert expr == F(1,54)+5*h/12-67*h*h/6
    h = F(1,27)
    assert F(1,54)+5*h/12-67*h*h/6 == F(163,8748)
    assert F(1,50)-F(163,8748) == F(299,218700)
    assert F(5,12)-67*h/3 == -F(133,324)
    assert F(1,36)-2*F(1,15)**2 == F(17,900) < F(1,50)


if __name__ == '__main__':
    identities()
    local_five_cycle()
    print(json.dumps({'bipartite_layouts':layouts(), 'profile_grid_denominator':2160,
        'surviving_profile_counts':profiles(), 'two_active_bound':'17/900',
        'three_active_bound':'163/8748'}, indent=2, sort_keys=True))
