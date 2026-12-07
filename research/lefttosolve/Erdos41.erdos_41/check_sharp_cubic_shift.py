from collections import Counter
from itertools import combinations_with_replacement
from math import gcd
from functools import reduce

P = (0, 357, 2142, 7140)
Q = (320, 1637, 7262, 420)
R = (-5, 6, -1, 0)


def moments(row, k):
    return sum(x**k for x in row)


def assert_base():
    tally = Counter(map(sum, combinations_with_replacement(P + Q, 4)))
    assert len(tally) == 329 and sum(tally.values()) == 330
    assert {s:k for s,k in tally.items() if k>1} == {9639:2}
    assert moments(P,1) == moments(Q,1) == 9639
    assert moments(P,2) == moments(Q,2)
    assert sum(x*y for x,y in zip(P,R)) == sum(R) == 0
    assert moments(R,2) == 62
    co = (moments(R,3), 3*sum(x*y*y for x,y in zip(P,R)),
          3*sum(x*x*y for x,y in zip(P,R)), moments(P,3)-moments(Q,3))
    assert co == (90,44982,-11470410,-13599456000)
    print("base: 330 quartets, 329 physical sums, coefficients", co)


def check(t):
    a = tuple(t*x+r+5 for x,r in zip(P,R))
    b = tuple(t*x+5 for x in Q)
    sites = a+b
    assert reduce(gcd,sites) == 1 and min(sites) == 0
    triples = list(map(sum,combinations_with_replacement(sites,3)))
    assert len(set(triples)) == len(triples) == 120
    assert moments(a,2)-moments(b,2) == 62
    delta = moments(a,3)-moments(b,3)
    z, rem = divmod(-delta,186)
    assert z>0 and rem == 0
    assert moments(tuple(x+z for x in a),3) == moments(tuple(x+z for x in b),3)
    for v,target in ((z,329),(z-1,330),(z+1,330)):
        points = {(sum(tup),sum((x+v)**3 for x in tup))
                  for tup in combinations_with_replacement(sites,4)}
        assert len(points) == target
    print("parameter",t,"diameter",max(sites),"exceptional integer shift",z)


assert_base()
for value in (68,130,192,62*101**3+6):
    check(value)
