"""Exact two-variable coefficient and small modular tests. Python standard library."""
from collections import defaultdict
from math import gcd


class Polynomial:
    """An integer polynomial in x,y represented by its nonzero monomials."""
    def __init__(self, value=0):
        if isinstance(value, dict):
            self.c = {exp: c for exp,c in value.items() if c}
        else:
            self.c = {(0,0): value} if value else {}

    def __add__(self, other):
        if not isinstance(other, Polynomial):
            other = Polynomial(other)
        out = defaultdict(int, self.c)
        for exp, c in other.c.items():
            out[exp] += c
        return Polynomial(out)

    __radd__ = __add__

    def __neg__(self):
        return Polynomial({exp:-c for exp,c in self.c.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        if not isinstance(other, Polynomial):
            other = Polynomial(other)
        out = defaultdict(int)
        for (i,j), c in self.c.items():
            for (u,v), a in other.c.items():
                out[i+u,j+v] += c*a
        return Polynomial(out)

    __rmul__ = __mul__

    def __pow__(self, n):
        assert isinstance(n,int) and n >= 0
        result = Polynomial(1)
        for _ in range(n):
            result = result*self
        return result


def obstruction(d,j):
    a, b = j*(d+3)-3, d+j
    W = (d+3)*b**4-(3*d+3+j)*b*b*a+b*a*a
    return (a-b*b)*W**2 + (a+b*b)*a**4


def positive(poly, count, constant, y_degree=None):
    assert (len(poly.c), min(poly.c.values()), poly.c[(0,0)]) == (count,1,constant)
    if y_degree is not None:
        # Strict positivity after taking the limit y -> infinity and dividing by (1+y)^10.
        assert poly.c[(0,y_degree)] > 0
    return f"{count} positive coefficients, minimum 1, constant {constant}"


def sector_tests():
    x, y = Polynomial({(1,0):1}), Polynomial({(0,1):1})
    j = 3+y
    d = j+x
    a = j*(d+3)-3
    lower6 = a*(d+2)*(d*d+2*d-2)**5
    H = obstruction(d,j)
    for sign, const in [(-1,47371296),(1,8322654)]:
        print("Linear sector stage 6", sign, positive(lower6+sign*H,104,const))

    # j = J/z parametrizes [3,d^2) for real y>=0; clearing z^10 suffices.
    d = 3+x
    z = 1+y
    J = 3+d*d*y
    A = (d+3)*J-3*z
    B = d*z+J
    W = (d+3)*B**4-((3*d+3)*z+J)*B*B*A+B*A*A*z
    H_scaled = (A*z-B*B)*W**2+(A*z+B*B)*A**4*z**4
    lower7_scaled = A*z**9*(d+2)*(d*d+2*d-2)**6
    for sign, const in [(-1,381534996),(1,342486354)]:
        poly = lower7_scaled+sign*H_scaled
        print("Quadratic sector stage 7",sign,positive(poly,185,const,10))


def terminal_two(u,t,i):
    d,j = t*u+2,t-u+3
    a = d+1
    k_old,k = -2,a*t+1
    for _ in range(1,i):
        k_old,k = k,(a*a-2)*k-k_old+a*(2*d+j-1)-2
    D = (j*(d+3)-3)*k+(d+j)**2
    v = (k+1)*((k+2)*d+3*k+j)-d
    return D,(k+1)*v*v-k+1


def local_product(t,u,stage):
    # Repeat the two coordinate changes directly to recover p and r.
    d,j=t*u+2,t-u+3
    h,k=t,(d+1)*t+1
    for step in range(1,stage):
        h=(d+1)*k+2*d+j-1-h
        k=(d+1)*h-1-k
    p=k+1+h
    r=k+1+(d+1)*k+2*d+j-1-h
    M=(p*r)**2
    S=(p*p+p+1)*(r*r+r+1)
    D=(k+1)*M-k*S
    E=k*(S-1)+1
    recurrence_D,euler_numerator=terminal_two(u,t,stage)
    assert D==recurrence_D and D+E==euler_numerator
    return p*r*D*E


def modular_compatibility():
    for stage,last in [(1,(3,9)),(3,(3,9)),(5,(1,0))]:
        samples = [(0,0),(3,3),last]
        products = [local_product(t,u,stage) for t,u in samples]
        successive = []
        current = 0
        for z in products:
            current = gcd(current,z)
            successive.append(current)
        assert current==1 and gcd(products[1],6)==1
        print(f"Stage {stage}, samples {samples}, successive gcds {successive}")


def main():
    sector_tests()
    modular_compatibility()
    for i,l,t,expected in [(1,11,3,6),(3,2,0,1),(5,2,0,1)]:
        D,P = terminal_two(3,t,i)
        assert (D%l,P%l) == (0,expected)
        print(f"u=3, stage {i}, modulus {l}, t={t}, D=0 and P={expected} modulo {l}")


if __name__ == "__main__":
    main()
