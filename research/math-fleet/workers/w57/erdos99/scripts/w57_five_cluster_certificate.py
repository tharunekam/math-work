"""Exact integer certificates for radius-2 patches of independent vacancy clusters.
NumPy floats propose integer matrices only. All certificate inequalities and
shape enumeration use exact integer arithmetic, including the rank test.
"""
from itertools import combinations
from platform import python_version
import numpy as np
U=((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
S=2**20
P=1009

def add(x,y):return x[0]+y[0],x[1]+y[1]
def sub(x,y):return x[0]-y[0],x[1]-y[1]
def dist(x,y):
    a,b=sub(x,y);return max(abs(a),abs(b),abs(a+b))
def ball(r):return {(i,j) for i in range(-r,r+1) for j in range(-r,r+1) if dist((i,j),(0,0))<=r}
def canonical(H):
    def rot(x):return -x[1],x[0]+x[1]
    cases=[]
    for reflection in [False,True]:
        X=[(x[1],x[0]) if reflection else x for x in H]
        for _ in range(6):
            cases.extend(tuple(sorted(sub(x,h) for x in X)) for h in X)
            X=[rot(x) for x in X]
    return min(cases)
def pivots(A):
    A=A.copy()%P;r=0;cs=[]
    for c in range(A.shape[1]):
        k=next((k for k in range(r,A.shape[0]) if A[k,c]),None)
        if k is None:continue
        A[[r,k]]=A[[k,r]]
        A[r]=A[r]*pow(int(A[r,c]),-1,P)%P
        A[r+1:]=(A[r+1:]-A[r+1:,c,None]*A[r])%P
        cs.append(c);r+=1
        if r==A.shape[0]:break
    return cs

def matrices(H):
    V=sorted({add(h,v) for h in H for v in ball(2)}-set(H));idx={v:i for i,v in enumerate(V)}
    def row(e,weights):
        a,b=e;a,b=2*a+b,a+2*b
        z=[0]*(2*len(V))
        for x,w in weights.items():
            i=2*idx[x];z[i:i+2]=[a*w,b*w]
        return z
    M=[row(sub(y,x),{x:-1,y:1}) for x,y in combinations(V,2) if dist(x,y)==1]
    N=[]
    for h in H:
        ring=[add(h,e) for e in U]
        assert all(x in idx for x in ring)
        for x in ring:
            weights={v:-1 for v in ring};weights[x]+=6
            N.append(row(sub(x,h),weights))
    return np.array(M,dtype=np.int64),np.array(N,dtype=np.int64)

def sumsq(A):return sum(int(x)**2 for x in A.flat)
def cert(H):
    M,N=matrices(H);d=M.shape[1];p=pivots(M);r=len(p)
    assert r==d-3,(H,d,r)
    C=M[:,p];N0=N[:,p]
    # Floating-point proposals; exact products below use Python integer objects.
    pinv=np.linalg.pinv(C.astype(float))
    Li=np.rint(S*pinv).astype(np.int64).astype(object)
    Bi=np.rint((S/6)*N0@pinv).astype(np.int64).astype(object)
    C=C.astype(object);N0=N0.astype(object)
    E=S*np.eye(r,dtype=np.int64).astype(object)-Li@C
    assert 4*sumsq(E)<S*S,(H,'left inverse')
    R=S*N0-6*Bi@C
    assert 400*sumsq(R)*sumsq(Li)<=36*S**4,(H,'residual')
    G=Bi@Bi.T
    g=max(sum(abs(int(v)) for v in row) for row in G)
    return g,r,d,M.shape[0]

def shapes(k):
    T={((0,0),)}
    for _ in range(1,k):
        T={canonical(set(H)|{x}) for H in T for h in H for x in (add(h,d) for d in ball(2)-ball(1)) if all(dist(x,y)>=2 for y in H)}
    return sorted(T)

def separation_number(V,delta):
    V=sorted(V);best=0
    def search(i,A):
        nonlocal best
        best=max(best,len(A))
        if len(A)+len(V)-i<=best:return
        if i==len(V):return
        if all(dist(V[i],x)>=delta for x in A):search(i+1,A+[V[i]])
        search(i+1,A)
    search(0,[]);return best

if __name__=='__main__':
    print('Python',python_version(),'NumPy',np.__version__,'scale',S,flush=True)
    counts=[];largest=0
    for k in range(1,6):
        T=shapes(k);counts.append(len(T));out=[cert(H) for H in T];g=max(x[0] for x in out);largest=max(largest,g)
        print('k',k,'shapes',len(T),'max rank',max(x[1] for x in out),'max Gram row sum numerator',g,'denominator',S*S,'ceil',(g+S*S-1)//(S*S),flush=True)
    assert counts==[1,2,8,45,322]
    # norm B <= sqrt(76)+1/10 < sqrt(78).
    assert largest<=76*S*S
    print('overall Gram ceiling',(largest+S*S-1)//(S*S),flush=True)
    alpha=separation_number(ball(2)-{(0,0)},3)
    assert alpha==4,alpha
    print('distance-three center multiplicity',alpha,'all exact assertions passed',flush=True)
