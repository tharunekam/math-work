from itertools import combinations, product
from math import isqrt, prod, gcd
import json

def norm(z):return z[0]**2+z[1]**2
def sub(a,b):return a[0]-b[0],a[1]-b[1]
def tag(a,p):return a[0]%p,a[1]%p
def reps(L):
    for x in range(-isqrt(L),isqrt(L)+1):
        y=isqrt(L-x*x)
        if x*x+y*y==L:
            yield x,y
            if y:yield x,-y

def find(ps):
    P=prod(ps);tested=0
    for L in range(P,P*P,P):
        S=list(reps(L))
        if len(S)<3:continue
        for B in combinations(S,3):
            tested+=1;C=[];same=[]
            for p in ps:
                T=sorted(set(tag(b,p) for b in B))
                if len(T)>2 or (0,0) in T:break
                if len(T)==2 and norm(sub(*T))%p==0:break
                if len(T)==1:
                    same.append(p);T.append((T[0][0],(-T[0][1])%p))
                C.append(tuple((T[0][i]+T[1][i])%p for i in (0,1)))
            else:
                if not same or len(same)==len(ps):continue
                W=[(P//p)*pow(P//p,-1,p) for p in ps]
                A=[tuple((sum(t*w*c[i] for t,w,c in zip(bits,W,C))+P//2)%P-P//2 for i in (0,1)) for bits in product((0,1),repeat=len(ps))]
                A=sorted(A,key=norm)[:3]
                if len(set(A+list(B)))!=6:raise AssertionError
                labels=sorted(set(norm(sub(a,b)) for a,b in product(A,B)))
                R2=max(map(norm,A+list(B)))
                if R2>=P*P:continue
                u,v=sub(B[1],B[0]),sub(B[2],B[0]);det=abs(u[0]*v[1]-u[1]*v[0]);D=2*P*prod(p*p for p in same)
                assert det and det%D==0 and all(d%P==0 for d in labels)
                return dict(ps=ps,P=P,L=L,tested=tested,A=A,B=B,labels=labels,R2=R2,same=same,det=det,D=D,sharp=det==D,gcd=gcd(*labels))
    return dict(ps=ps,P=P,tested=tested,not_found=True)
if __name__=='__main__':
    print(json.dumps([find(ps) for ps in ([5,13],[5,17],[5,29],[5,13,29])],indent=2))
