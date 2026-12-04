"""Apply the earlier certified degree bounds after the new half-index exclusion."""
from pathlib import Path
from fractions import Fraction as F
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'global'))
import height_maps as hm


def halves(values):
    left,right=[],[]
    while values:
        left.append(values[0])
        right.append(values[-1])
        values=[(a+b)/2 for a,b in zip(values,values[1:])]
    return left,right[::-1]


def bound_pair(a,b,depth=0):
    lower=max(hm.spread(a),hm.spread(b))
    if depth>=5 and lower:
        return lower
    if depth>=25:
        raise RuntimeError("subdivision failed")
    la,ra=halves(a)
    lb,rb=halves(b)
    return min(bound_pair(la,lb,depth+1),bound_pair(ra,rb,depth+1))


def bound(A,B):
    def chart(a,b):
        return bound_pair(hm.bernstein(a,F(-1),F(1)),hm.bernstein(b,F(-1),F(1)))
    return min(chart(A,B),chart(A[::-1],B[::-1]))

if __name__=='__main__':
    hm.real_bound=bound
    hm.all_neighbors(4,[3,-3,5,-5,6,-6])
