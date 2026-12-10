from fractions import Fraction as F
# Independent rearrangement of the fixed-core threshold comparisons.
x=F(1619,1000)
assert x*x-x-1>0 and x**10<128
assert F(17,16)**4<2
for level,num in ((1,33),(2,17)):
    q=271**level;v=(270*271**(level-1));A=F(num,50)
    base=4*q*int(A*v/3)
    assert F(base)**num > (x**15*(1+F(1,v))**2)**50
    print(level,base,'pass')
# Explicit harmonic bounds on small dyadic endpoints; large endpoints are symbolic.
h=F(0);target=1
for i in range(1,4097):
    h+=F(1,i)
    if i==target:
        assert h<=1+i.bit_length()-1
        target*=2
for d in (1,3,5,15,75,135,225,1155,15015):
    C=2
    while F(7*C,4)<F(7*d,10)+1:C+=1
    for k in (max(16,C),max(16,C)+C,max(16,C)+2*C):
        assert F(C,k)*(k//C)<=1
    print('core',d,'C',C)
print('independent rational comparison pass')
from math import prod
def fib(n):
    if n==0:return (0,1)
    a,b=fib(n//2);c=a*(2*b-a);d=a*a+b*b
    return (d,c+d) if n%2 else (c,d)
def luc(n):
    a,b=fib(n);return 2*b-a
for l,h1,H in ((7,6,37),(11,7,80),(13,10,107)):
    q=l*l;candidates=[2*q*k+1 for k in range(1,6*(H+1)) if (2*q*k+1)%5 in (1,4)]
    assert prod(candidates[:H])*luc(15*l)<=luc(15*q)<prod(candidates[:H+1])*luc(15*l)
    assert F(h1,l-1)+F(H,q-l)<2
    print('small square',l,H,'pass')
