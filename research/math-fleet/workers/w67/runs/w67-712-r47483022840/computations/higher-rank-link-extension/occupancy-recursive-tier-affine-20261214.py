from fractions import Fraction as F
from itertools import combinations
from functools import reduce
from operator import xor
from math import comb, factorial, prod

def beta(s,n):
    return prod((F(s*h,1+s*h) for h in range(1,n+1)),start=F(1))

def certificate(q):
    r=q-4
    m=comb(q,3)//4
    b1=m*r
    b0=comb(q,5)-b1
    assert b0>=0
    return (factorial(r)*(comb(q,4)-m)+F(factorial(r)*(r-1),2)*(b0*beta(r-2,5)+b1*beta(r-2,4)))/(q**r-q)

q=8;r=4;t=4
H={B for B in combinations(range(q),4) if reduce(xor,B)==0}
assert len(H)==14
assert all(sum(set(A)<=set(B) for B in H)==1 for A in combinations(range(q),3))
assert all(sum(set(B)<=set(P) for B in H)==1 for P in combinations(range(q),5))
f=[beta(r,t-j) for j in range(t+1)]
g=[beta(r-2,t+1-j) for j in range(t+2)]
A=(f[4]-f[0])/4; B=g[1]-g[0]; R=F(r-1,2)
K=(g[5]-g[0]-5*B)/10
assert all(f[j]<=f[0]+j*A for j in range(5))
assert all(g[j]<=g[0]+j*B+comb(j,2)*K for j in range(6))
L=-f[0]+r*(4*A+R*B); P=(r+1)*(A-R*K/2)
assert L==F(96372,85085) and P==F(126829,408408)
assert L>0 and P>L/4 and L-4*P==-F(23,210)
assert certificate(8)==F(1352,2555)
assert certificate(8)>F(51878198622086753297331680605801254659375569099288,10**50)
print('rank 4:',certificate(8),'L:',L,'P:',P,'L-4P:',L-4*P)
for q in (8,16,32,64):
    print('q',q,'lower',float(certificate(q)))
