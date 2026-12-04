"""Exact positive six-root maximal-axis configuration on a proved rank-one gap."""
from fractions import Fraction as F
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'global'))
from fixed_t_heights import primitive_certificates


def double(upper,lower):
    upper3,lower3=upper**3,lower**3
    total=upper3+lower3
    return (lower*(2*upper3-lower3)/total,
            upper*(2*lower3-upper3)/total)


def height(value):
    return max(abs(value.numerator),value.denominator)


def triple(N):
    a,b=N+1,N
    d=a**3-b**3
    X,Y=12*d//(a-b),36*d*(a+b)//(a-b)
    w=F(a**3+b**3,d)
    cert=primitive_certificates(d,(X,Y),w)
    points=[(F(a),F(b))]
    for j in range(4):
        points.append(double(*points[-1]))
    u1,l1=points[0]
    u4,l4=points[2]
    u16,l16=points[4]
    grid=[(F(1),u16/l16),(l1/l16,u1/l16),(l4/l16,u4/l16)]
    pivot=grid[0][1]
    for x,y in grid:
        assert y**3-x**3==pivot**3-1
    assert 1<grid[2][0]<grid[1][0]
    assert min(min(row) for row in grid)>0
    assert len(set(sum(map(list,grid),[])))==6
    assert all(height(x)<height(pivot) for x,y in grid[1:])
    return grid,cert


if __name__=='__main__':
    grid,(cap,cert)=triple(10000)
    assert cert is not None
    print("N=10000 gap=300030001 full-generator-index-cap",cap,"indivisibility certificates",cert)
    for row in grid:
        print("row numeric approximation",*[float(x) for x in row])
        print("projective height in bits",*[height(x).bit_length() for x in row])
    print("All three rational gap identities, positivity, distinctness and both exact height inequalities verified.")
