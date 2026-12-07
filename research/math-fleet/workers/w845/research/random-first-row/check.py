"""Check the parity density and an optional short real-zero obstruction exactly."""
from fractions import Fraction as Q
from math import prod
T=10080
den=1
for w in range(1,10):
    den ^= den << w
n=(1<<T)+1
quot=0
while n.bit_length()>=den.bit_length():
    j=n.bit_length()-den.bit_length()
    quot^=1<<j
    n^=den<<j
assert n==0 and quot.bit_count()==4860
print("period density",Q(quot.bit_count(),T))
x=Q(16,29)
upper=(1-2*x+2*x**5)/(1-x)
A=[1]+[0]*14
for w in range(1,10):
    for j in range(w,15):A[j]+=A[j-w]
unsigned=prod(1/(1-x**w) for w in range(1,10))
target_lower=2-unsigned+sum((A[j]-(A[j]%2))*x**j for j in range(1,15))
assert upper<0<target_lower
print("four-minus first row upper",upper)
print("all targets flat to 14 lower",target_lower)
