from itertools import product, combinations
from math import gcd, factorial, prod
from collections import Counter
import json
from search import weights, norm, mul, digest

def group_words(q,L,r):
    h=L*(q-1)//2
    S=[x for x in product(range(q),repeat=L) if sum(x)==h]
    local=[tuple(v for xy in zip(x,y) for v in xy) for x in S for y in S]
    A=[];B=[]
    for g in product(local,repeat=r):
        d=sum(g,())
        bit=sum(d[2*j] for j in range(L*r) if (j%L)%2==0)%2
        (B if bit else A).append(d)
    n=min(len(A),len(B));return A[:n],B[:n],len(local),h

def evaluate(q,L,r,t,A,B,h):
    b=L*r;slopes=[(1,j) for j in range(1,b+1)]
    g,w=weights(slopes,t);Q=[norm(v) for v in g];P=prod(Q)
    if any(gcd(a,b)!=1 for a,b in combinations(Q,2)):return None
    if min(Q)<=8*(q-1)**2:return None
    def p(d):
        x=y=0
        for j,(u,v) in enumerate(w):
            a,c=d[2*j:2*j+2];x+=u*a-v*c;y+=v*a+u*c
        x-=r*h;y-=r*h
        assert x%t==y%t==0
        return (x//t,y//t)
    a=list(map(p,A));c=list(map(p,B));R2=max(map(norm,a+c))
    if len(set(a+c))!=len(a)+len(c) or t*t*R2>=P:return None
    D=set();G=0;am=bm=0
    for x,y in a:
        C=Counter((x-u)**2+(y-v)**2 for u,v in c);D.update(C);am=max(am,max(C.values()))
    for u,v in c:
        C=Counter((x-u)**2+(y-v)**2 for x,y in a);bm=max(bm,max(C.values()))
    for v in D:G=gcd(G,v)
    return dict(q=q,L=L,r=r,t=str(t),n=len(a),K=len(D),gcd=G,R2=str(R2),P=str(P),hash=digest(D),a_max=am,b_max=bm)

def main():
    out=[]
    for q,L,r in [(3,3,1),(3,3,2),(3,4,1),(3,5,1),(4,2,2),(4,2,3),(4,4,1),(5,3,1)]:
        A,B,U,h=group_words(q,L,r);b=L*r
        low=None
        for t in range(1,121):
            low=evaluate(q,L,r,t,A,B,h)
            if low is not None:break
        M=factorial(2*b)*prod(1+j*j for j in range(1,b+1))
        C=2*(q-1)*sum(prod(2+j for j in range(1,b+1) if j!=k) for k in range(1,b+1))
        T=M*(1+(1+2*C*C)//M)
        high=evaluate(q,L,r,T,A,B,h)
        assert high is not None and high['gcd']==1
        out.append(dict(q=q,L=L,r=r,group_U=U,low=low,high=high))
    print(json.dumps(out,separators=(',',':')))
if __name__=='__main__':main()
