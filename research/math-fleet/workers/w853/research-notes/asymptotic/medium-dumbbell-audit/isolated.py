from fractions import Fraction as F
from collections import Counter
from itertools import permutations
from math import factorial, prod

def blocks(p):
    seen=set(); cycles=[]
    for i in range(len(p)):
        if i in seen:continue
        cycle=set()
        while i not in seen:
            seen.add(i);cycle.add(i);i=p[i]
        cycles.append(cycle)
    return cycles

cs=[blocks(p) for p in permutations(range(5)) if all(i!=v for i,v in enumerate(p))]
count=0
for a in cs:
    for b in cs:
        if sorted(map(len,a))!=[2,3] or sorted(map(len,b))!=[2,3]:continue
        r,s=sorted(a,key=len);t,u=sorted(b,key=len)
        if [len(r&t),len(r&u),len(s&t),len(s&u)]==[0,2,2,1]:count+=1
assert count==120 and F(count,factorial(5))==1

# Isolate an actual monomial of the degree-five signed polynomial. Mark two
# cycles on each side, allow two site labels per side, and take the 2x2
# entry matrix [[0,x],[z,y]]. Only x² y z² survives in the requested bin.
from itertools import product
wanted=0
for a in cs:
    if len(a)!=2:continue
    for b in cs:
        if len(b)!=2:continue
        al=[next(t for t,g in enumerate(a) if e in g) for e in range(5)]
        bl=[next(t for t,g in enumerate(b) if e in g) for e in range(5)]
        for images in permutations(range(2)):
            for targets in permutations(range(2)):
                hist=Counter((images[al[e]],targets[bl[e]]) for e in range(5))
                if hist=={(0,1):2,(1,0):2,(1,1):1}:wanted-=1
assert F(wanted,factorial(5))==-1

# Explicit positive stochastic zero-diagonal example in the audited dimension.
# u has n_A=44 entries one and 22 entries minus two, invariant under reversal.
n,na=66,44
u=[1]*22+[-2]*22+[1]*22
def entry(i,j):
    outer_i,outer_j=(u[i]==1),(u[j]==1)
    po=int(outer_i and outer_j)*(int(i==j)-F(1,na))
    simplex=(int(i==j)-F(1,n))/(n-1)
    return F(15,16)*(F(u[i]*u[j],4*n)+po/86)+simplex/16
B=[[entry(i,j) for j in range(n)] for i in range(n)]
assert all(sum(row)==0 for row in B)
assert all(B[i][j]==B[n-1-i][n-1-j]==B[j][i] for i in range(n) for j in range(n))
assert all(B[i][i]==F(1,n) for i in range(n))
assert all(B[i][j]<F(1,n) for i in range(n) for j in range(n) if i!=j)
d=[n*sum(v*v for v in row) for row in B]
mean=sum(d)/n;center=[v-mean for v in d]
v=F(15,32)+F(1,16*(n-1))
assert all(sum(b*x for b,x in zip(row,center))==v*z for row,z in zip(B,center))
assert F(15,16*86)+F(1,16*(n-1))<v
U=max(d);var=sum(x*x for x in center)/n
actual=sum(d[i]*d[j]*B[i][j] for i in range(n) for j in range(n))/(n*n)
assert actual==v*var/n
# Even choosing [0,U] and its worst variance U²/4, the additional 1/4 fails.
wrong=v*U**2/(16*n)
assert actual>wrong
print('labelled degree-5 dumbbell sector:',count,'/ 5! = 1')
print('signed coefficient of x² y z² with cycle marking (2,2):',F(wanted,factorial(5)))
print('actual',actual,'old loose-range cap',wrong,'ratio',actual/wrong)
print('correct exact centered bound',v*var/n)
