from math import isqrt,gcd
from collections import defaultdict
from itertools import combinations
import json

def prime(p):return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
def split(p):
    for a in range(1,isqrt(p)+1):
        b=isqrt(p-a*a)
        if a*a+b*b==p:return a,b
    raise ValueError(p)
def mul(z,w):return z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0]
def add(z,w):return z[0]+w[0],z[1]+w[1]
def norm(z):return z[0]*z[0]+z[1]*z[1]
def conj(z):return z[0],-z[1]
def sc(z,m):return z[0]*m,z[1]*m
def reduce(z,q):
    g=gcd(gcd(*z),q);return (z[0]//g,z[1]//g,q//g)
def squarefree(q):
    for p in range(2,isqrt(q)+1):
        if q%(p*p)==0:return False
    return True

def roots(a,r,z):
    aa=mul(a,a); B=add(mul(z,a),conj(aa)); M=norm(z); m=M-r
    N=norm(B); delta=4*N-m*m
    if N==0 or delta<=0:return None
    t=isqrt(delta)
    if t*t!=delta:return None
    x=reduce((m*B[0]-t*B[1],m*B[1]+t*B[0]),2*N)
    y=reduce((m*B[0]+t*B[1],m*B[1]-t*B[0]),2*N)
    assert norm(x[:2])==x[2]**2 and norm(y[:2])==y[2]**2
    X,Y=x[2],y[2]
    if min(X,Y)<=1 or gcd(X,Y)!=1 or gcd(X*Y,r)!=1:return None
    # Verify d=x+y+a*x*y, all denominators cleared.
    lhs=sc(mul(z,a),X*Y)
    rhs=add(add(sc(x[:2],r*Y),sc(y[:2],r*X)),mul(aa,mul(x[:2],y[:2])))
    if lhs!=rhs:return None
    if not squarefree(X) or not squarefree(Y):return None
    return tuple(sorted((conj(x[:2])+(X,),conj(y[:2])+(Y,))))

def main(limit=5000):
    stars=[]; total=0; residue=0; scopes=0; hist=defaultdict(int); best=0
    for r in range(5,limit+1,4):
        if not prime(r):continue
        scopes+=1;a=split(r); groups=defaultdict(set); R=isqrt(9*r)
        for x in range(-R,R+1):
            for y in range(-isqrt(9*r-x*x),isqrt(9*r-x*x)+1):
                M=x*x+y*y
                if M==0:continue
                total+=1
                t=roots(a,r,(x,y))
                if t is not None:
                    residue+=1;groups[M].add(t)
        for M,S in groups.items():
            S=sorted(S); hist[len(S)]+=1
            if len(S)>1:
                # enumerate all mutually disjoint private denominator products.
                good=[]
                for k in range(len(S),0,-1):
                    for T in combinations(S,k):
                        d=[u[2]*v[2] for u,v in T]
                        if all(gcd(p,q)==1 for p,q in combinations(d,2)):
                            good=list(T);break
                    if good:break
                if len(good)>=2:
                    stars.append({'r':r,'a':a,'M':M,'pairs':good,'all_pairs':len(S)})
                    best=max(best,len(good))
    print(json.dumps({'limit':limit,'scopes':scopes,'numerators_tested':total,'admissible_pairs_before_dedup':residue,'group_hist':dict(hist),'best_disjoint_pairs':best,'stars':stars},indent=2))
if __name__=='__main__':main()
