"""Compute the first post-polar Laurent coefficient for the three free marked directions."""
import json
from dataclasses import dataclass
from itertools import product
from flint import fmpq


@dataclass(frozen=True)
class Quad:
    a: fmpq = fmpq(0)
    b: fmpq = fmpq(0)

    def __add__(self, other):
        q = lift(other)
        return Quad(self.a+q.a, self.b+q.b)

    __radd__ = __add__

    def __neg__(self):
        return Quad(-self.a,-self.b)

    def __sub__(self, other):
        return self + (-lift(other))

    def __rsub__(self, other):
        return lift(other) + (-self)

    def __mul__(self, other):
        q = lift(other)
        return Quad(self.a*q.a+33*self.b*q.b,self.a*q.b+self.b*q.a)

    __rmul__ = __mul__

    def inverse(self):
        norm = self.a*self.a-33*self.b*self.b
        return Quad(self.a/norm,-self.b/norm)

    def __truediv__(self, other):
        return self*lift(other).inverse()

    def __rtruediv__(self, other):
        return lift(other)*self.inverse()

    def __pow__(self,n):
        return lift(1) if n == 0 else self*(self**(n-1))

    def is_zero(self):
        return not self.a and not self.b


def lift(x):
    return x if isinstance(x,Quad) else Quad(fmpq(x))


def log_jet(k, a1, a2, q0):
    assert (k*q0**2-1).is_zero()
    q1 = -q0*a1/(2*k)
    q2 = q0*(3*a1**2/(8*k**2)-a2/(2*k))
    return q0, q1-q0**3/6, q2-q0**2*q1/2+3*q0**5/40-q0**3/72


sqrt33 = Quad(fmpq(0),fmpq(1))
s1 = 23/sqrt33
s2 = 16/(33*sqrt33)
basis = [
    log_jet(lift(1),lift(0),lift(0),lift(1)),
    log_jet(lift(4),lift(1),lift(0),lift(1)/2),
    log_jet((21+3*sqrt33)/2,(13+3*s1)/2,3*s2/2,(sqrt33-3)/12),
]


def tail(word):
    L,U,V = [sum((a*basis[j][m] for j,a in enumerate(word)),lift(0)) for m in range(3)]
    if L.is_zero():
        assert word[2] == 0 and 2*word[0]+word[1] == 0
        return None
    r1 = U+L**3/6
    r2 = V+L**2*U/2+L**5/120+L**3/72
    polar = 1/L**2
    return 3*r1**2/L**4-2*r2/L**3-polar.b*s2


def run(radius):
    zeros = []
    line = 0
    screened = 0
    for word in product(range(-radius,radius+1),repeat=3):
        if sum(map(abs,word))>radius or not any(word) or next(k for k in word if k)<0:
            continue
        q = tail(word)
        if q is None:
            line += 1
        else:
            screened += 1
            if q.is_zero():
                zeros.append(word)
    return dict(radius=radius,off_line=screened,cancelling_line=line,
                off_line_first_tail_coefficient_zero=zeros)


if __name__=='__main__':
    import sys
    print(json.dumps(run(int(sys.argv[1])),indent=2))
