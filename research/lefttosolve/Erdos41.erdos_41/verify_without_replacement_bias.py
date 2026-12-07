"""Integer Newton-positivity audit for signed vectors, including mixed signs."""
from itertools import product
from math import factorial
from random import Random

def check(values,scale):
    K=len(values);P=sum(values);top=P*P//(8*K*scale*scale) if P>0 else 0
    if top==0:return 0
    # Compute elementary symmetric coefficients without introducing divisions.
    e=[1]+[0]*top
    for x in values:
        for r in reversed(range(1,top+1)):
            e[r]+=x*e[r-1]
    s=[factorial(r)*e[r] for r in range(top+1)]
    powers=[None]+[sum(x**i for x in values) for i in range(1,top+1)]
    for r in range(1,top+1):
        assert 2*s[r]>=P*s[r-1]
        assert s[r]==sum((-1)**(i-1)*(factorial(r-1)//factorial(r-i))*powers[i]*s[r-i] for i in range(1,r+1))
    return top

if __name__=='__main__':
    rng=Random(41);count=0;vertices=0
    for K in range(8,161,4):
        for negatives in range(0,K//3+1):
            row=[1]*(K-negatives)+[-1]*negatives
            count+=check(row,1);vertices+=1
        for _ in range(25):
            row=[rng.choice((-2,-1,1,2,2,2,2,2,2,2)) for _ in range(K)]
            count+=check(row,2);vertices+=1
    print(vertices,'mixed signed rows and',count,'simultaneous exact Newton recurrence/ratio checks passed')
