"""Produce generator-order semantic records, zero-based, for the exact Fin 16 case rows."""
from itertools import combinations

def geometric_records(first: bool, second: bool):
    pts = range(16)
    def pack(tag, *points, flag=0):
        return tag + sum(x << (4*(i+1)) for i,x in enumerate(points)) + (flag << 28)
    for t in combinations(pts,4):
        for slot in range(4):
            for bit in (False, True):
                yield pack(0, *t, flag=slot+4*bit)
    for t in combinations(pts,5):
        yield pack(1,*t)
    for t in combinations(pts,6):
        yield pack(2,*t)
    for a,b in combinations(pts,2):
        yield pack(7,a,b)
        yield pack(8,a,b)
        inside=range(a+1,b)
        for x,y in combinations(inside,2):
            yield pack(4,a,x,y,b)
            yield pack(5,a,x,y,b)
        for x in inside:
            yield pack(3,a,x,b)
        for x,y,z in combinations(inside,3):
            yield pack(6,a,x,y,z,b)
    for t,bit in [((6,7,8),False),((7,8,9),False),((5,6,7),True),((8,9,10),True),
                  ((12,13,14),first),((10,11,12) if first else (6,9,11),second)]:
        yield pack(9,*t,flag=int(bit))

def pack_wire(literals):
    assert 1 <= len(literals) <= 4
    assert all(0 < abs(l) <= 1040 for l in literals)
    return sum((2*abs(l)+int(l>0)) << (12*j) for j,l in enumerate(literals))
