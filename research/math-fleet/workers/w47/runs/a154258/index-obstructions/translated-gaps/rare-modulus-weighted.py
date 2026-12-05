"""Check the weighted tail and order-32 divisor-moment bounds with integers."""
from math import comb, factorial, prod
from fractions import Fraction as F
import json

def exp_lower(x, terms):
    return sum((x**j/factorial(j) for j in range(terms+1)),F(0))

small=[3,5,7,11,13,17,19,23,29,31]
assert exp_lower(F(2303,1000),20)>10
assert exp_lower(F(5139,1000),35)>74*F(2303,1000)
assert F(5139,1000)+F(262,1000)-F(1,2)+F(1,148**2)<F(2451,500)
P=prod(small)
D=500*P
A=2451*P-sum(D//p for p in small)
assert A>0 and all(D%p==0 for p in small)
assert 8*A*100 < 45*69*D
E=[1]
for p in small:
    E.append(0)
    for j in range(len(E)-1,0,-1):
        E[j]+=E[j-1]*(D//p)
head=F(sum(e*A**(32-i)*(factorial(32)//factorial(32-i)) for i,e in enumerate(E)),
       D**32*factorial(32)*comb(36,32))
tail=F(2304*2**45*prod(p+8 for p in small),10**37*148*P)
assert comb(36,32)==58905
assert head+tail<F(1,10**19)
print(json.dumps({'D':D,'A':A,'head':str(head),'tail':str(tail),'strict_upper':'1/10^19'}))
