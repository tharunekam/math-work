"""Differentiate W24's exact triangular transform recurrence in both side reciprocals."""
from fractions import Fraction as F
from math import prod


def add(a, b):
    return tuple(x+y for x,y in zip(a,b))


def mul(a, b):
    u, ux, uy = a
    v, vx, vy = b
    return u*v, ux*v+u*vx, uy*v+u*vy


def divide(a, b):
    u, ux, uy = a
    v, vx, vy = b
    w = u/v
    return w, (ux-w*vx)/v, (uy-w*vy)/v


def recurrence(k, z):
    # Scale the original W24 quantity in cell (i,j) by m^(i-j).
    # Each jet consists of value, partial_x, partial_y at x=y=0.
    O, I = (F(0),)*3, (F(1),F(0),F(0))
    table = {(0,0): I}
    for i in range(1,k+1):
        for j in range(i+1):
            row = (F(1),F(j),F(0))            # 1/(1-j*x)
            col = (F(1),F(0),F(k-i))          # 1/(1-(k-i)*y)
            right = mul(table[i-1,j],row) if j<i else O
            if j:
                right = add(right,table[i-1,j-1])
                w = z*F(i-j+1,k)
                right = add(right,mul(table[i,j-1],tuple(w*t for t in col)))
            w = -z*F(i-j,k)
            den = add(I,tuple(w*t for t in mul(row,col)))
            table[i,j] = divide(right,den)
    return table[k,k]


def expected(k,z):
    b = 1/prod((1-F(a,k)*z) for a in range(1,k+1))
    correction = sum((k-a)*a*z/(k-a*z) for a in range(1,k))
    return b, b*correction, b*correction


def main():
    points = 0
    for k in range(1,13):
        dimension = (k+1)*(k+2)//2
        # The recurrence is a finite triangular affine pencil in z. Its
        # output numerator and denominator have degree <=dimension.
        # First side derivatives have both degrees <=2*dimension.
        # The proposed B*H has both degrees <=2*k. Thus more than
        # 2*dimension+2*k matching nonsingular arguments prove identity.
        count = 2*dimension+2*k+1
        for i in range(1,count+1):
            z = -F(i,13)
            assert recurrence(k,z) == expected(k,z), (k,z)
        points += count
        print(f"rank {k}: both rectangular derivative rational functions agree at {count} exact arguments")
    print(f"{points} exact arguments in total; the degree bounds certify the identities in z for each rank 1 through 12.")
    # Rank-two check directly from the minimum of three independent clocks.
    for z in [F(-7,5),F(3,4),F(11,10)]:
        D = 1-z/2
        f = 1+(z/2)/D
        dx = (z/2)/(D*D)
        assert (f,dx,dx) == tuple((1-z)*entry for entry in expected(2,z))
    print("The independent three-clock rank-two formula gives the same function and both linear coefficients.")


if __name__ == "__main__":
    main()
