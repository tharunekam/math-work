from math import gcd, isqrt, prod
from itertools import combinations
import json
ps=[p for p in range(5,5001,4) if all(p%d for d in range(2,isqrt(p)+1))]
blocks=[[p] for p in ps]+[list(x) for x in combinations(ps[:30],2)]+[[ps[i],ps[i+100],ps[i+200]] for i in range(100)]+[[5,13,17,29,37,1009,1013,1021,1033,1049]]
count=0; biggest=0; examples=[]
for P in blocks:
    q=prod(P); t=0; m=1
    for p in P:
        root=next(x for x in range(1,p) if (x*x+1)%p==0)
        t+=m*((root-t)*pow(m,-1,p)%p); m*=p
    assert m==q and (t*t+1)%q==0
    s=(2*t*pow(t-1,-1,q))%q
    A=[(1,t),(1+q,t-q)]; B=[(1-s,t-q+s),(1-s+q,t+s)]
    assert len(set(A+B))==4 and all((x*x+y*y)%q==0 and gcd(q,x,y)==1 for x,y in A+B)
    matrix=[[sum((u-v)**2 for u,v in zip(a,b)) for b in B] for a in A]
    k,l=matrix[0][0],matrix[1][0]
    assert matrix==[[k,k],[l,l]] and l-k==4*q*s and gcd(k,l)==gcd(k,q)==gcd(l,q)==1
    D2=sum((u-v)**2 for u,v in zip(*B)); assert D2==2*q*q
    count+=4; biggest=max(biggest,q)
    if len(P)>1 and len(examples)<3 or len(P)==10:
        examples.append(dict(P=P,q=str(q),t=str(t),s=str(s),A=[list(map(str,a)) for a in A],B=[list(map(str,b)) for b in B],palette=[str(k),str(l)]))
print(json.dumps(dict(splitPrimes=len(ps),moduli=len(blocks),completeMixedPairs=count,largestModulus=str(biggest),examples=examples),indent=2))
