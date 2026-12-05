"""Check real-log Laurent coefficients by differentiating the exact chord-law abscissas."""
import json
import sys
from functools import lru_cache
from itertools import product
from conic_log_jet import Quad, basis, lift, tail
from conic_sections import Rat, X, Q
from pell_group_sections import add, marks_x, marks_y

G = Q(X*X-33)
t = Rat(13-4*X-X**2,X**2-33)
s = 2+Rat(X)*(t+1)
w = Rat(1)/t


def scalar(v):
    return Rat(int(v.p),int(v.q))


def derivative(r):
    return Rat(r.n.derivative()*r.d-r.n*r.d.derivative(),r.d**2)


def at_infinity(r):
    gcd, inverse, _ = Q(r.d).xgcd(G)
    assert gcd == 1
    a = (Q(r.n)*inverse)%G
    return Quad(a[0],a[1])


def positive_mark(j):
    y = marks_y[j]
    if y.n(5)*y.d(5)<0:
        y = -y
    return marks_x[j],y


generators = [positive_mark(j) for j in (1,3,4)]


@lru_cache(maxsize=100)
def word_point(i,j,k):
    values=[i,j,k]
    for idx,n in enumerate(values):
        if n:
            sign=1 if n>0 else -1
            values[idx]-=sign
            x,y=generators[idx]
            return add(word_point(*values),(x,sign*y))
    return None


def run(R):
    checked=0
    nulls=0
    for v in product(range(-R,R+1),repeat=3):
        if sum(map(abs,v))>R or not any(v) or next(a for a in v if a)<0:
            continue
        expected=tail(v)
        if expected is None:
            nulls+=1
            continue
        L=sum((n*row[0] for n,row in zip(v,basis)),lift(0))
        polar=1/L**2
        point=word_point(*v)
        remainder=point[0]-scalar(polar.a)*t-scalar(polar.b)*s
        actual=at_infinity(derivative(remainder))/at_infinity(derivative(w))
        assert (actual-expected).is_zero(),v
        checked+=1
    return dict(radius=R,off_line_exact_chord_derivatives=checked,cancelling_line=nulls)


if __name__ == '__main__':
    print(json.dumps(run(int(sys.argv[1])),indent=2))
