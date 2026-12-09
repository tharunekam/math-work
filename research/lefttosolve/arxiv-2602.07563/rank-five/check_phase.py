"""An exact orientation certificate for a common-phase obstruction at rank five."""
from fractions import Fraction as F
from math import gcd
from rank5_coefficients import offset,degree

def diagonal_coeff(board):
    a=board-5
    return [sum(row[i]*a**(j+k) for (j,k),row in offset().items())
            for i in range(degree+1)]

def value(p,x,y,D):
    re,im=0,0
    for j,c in enumerate(reversed(p)):
        re,im=re*x-im*y+c*D**j,re*y+im*x
    g=gcd(re,im)
    return re//g,im//g

def test(x,y,D,boards):
    vectors=[value(diagonal_coeff(board),x,y,D) for board in boards]
    return vectors,[a*d-b*c for (a,b),(c,d) in zip(vectors,vectors[1:]+vectors[:1])]

if __name__=='__main__':
    import sys
    x,y,D,*boards=map(int,sys.argv[1:]) if len(sys.argv)>1 else (25,7,25,5,6,35)
    v,det=test(x,y,D,boards)
    assert all(t>0 for t in det) or all(t<0 for t in det)
    print('point',x,y,D,'squared modulus',F(x*x+y*y,D*D))
    for b,w,t in zip(boards,v,det): print(b,*w,t)
