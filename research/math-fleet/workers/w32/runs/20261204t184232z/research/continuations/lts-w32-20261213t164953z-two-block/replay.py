from math import isqrt, gcd
from itertools import product
import json

def mul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def conj(a): return (a[0],-a[1])
def norm(a): return a[0]*a[0]+a[1]*a[1]
def prime_after(t):
    p=max(5,t+((1-t)%4))
    while True:
        if all(p%d for d in range(2,isqrt(p)+1)):
            for a in range(1,isqrt(p)+1):
                b=isqrt(p-a*a)
                if a*a+b*b==p: return (a,b)
        p+=4

def cases():
    for q in (4,6,8,10,12,16,20):
        for mode, x,y in [('compact',q,3*q),('intermediate',q,q*q),('high',2*q*q,3*q*q),('separated',5,q**3)]:
            g=prime_after(x); h=prime_after(max(y,norm(g)+1))
            while norm(g)*norm(h)<=2*(q-1)**2: h=prime_after(norm(h)+1)
            yield q,mode,g,h
    for q in (8,12,16,20):
        yield q,'composite',mul((1,2),(2,3)),mul((1,4),(2,5))

def trial(q,mode,g,h):
    a=mul(conj(g),h); b=conj(a); P=norm(a)
    assert P>2*(q-1)**2
    def emb(x,y,u,v): return (a[0]*x-a[1]*y+b[0]*u-b[1]*v,a[1]*x+a[0]*y+b[1]*u+b[0]*v)
    A=[]; B=[]
    for w in product(range(q),repeat=4):
        (B if sum(w)%2 else A).append(emb(*w))
    n=len(A); assert n==len(B)==q**4//2 and len(set(A+B))==2*n
    D=set(); V=set(); count=0
    for w in product(range(1-q,q),repeat=4):
        if sum(w)%2:
            z=emb(*w); V.add(z); D.add(norm(z)); count+=1
    assert min(D)>0 and gcd(*D)==1
    if q<=6:
        assert D=={(x-u)**2+(y-v)**2 for x,y in A for u,v in B}
    # exact compact-grid control, same n, no assumed full-box palette
    side=isqrt(2*n); assert side*side==2*n
    C={x*x+y*y for x,y in product(range(1-side,side),repeat=2) if (x+y)%2}
    c0=emb(q-1,q-1,q-1,q-1)
    radius4=max((2*x-c0[0])**2+(2*y-c0[1])**2 for x,y in A+B)
    Ls={}
    for x,y in product(range(q//2+1),repeat=2):
        if (x+y)%2: Ls[x*x+y*y]=Ls.get(x*x+y*y,0)+1
    L=max(Ls,key=lambda t:(Ls[t],-t)); selected=2*Ls[L]
    return dict(q=q,mode=mode,g=list(g),h=list(h),P=P,n=n,K=len(D),gridK=len(C),V=len(V),word_count=count,radius4=radius4,subperiod=radius4<4*P*P,selected_L=L,selected_lower=selected,direct_edge_replay=q<=6)

if __name__=='__main__':
    print(json.dumps([trial(*case) for case in cases()],separators=(',',':')))
