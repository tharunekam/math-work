"""Exact modular rank classification of six independent distance-two vacancies."""
from platform import python_version
import numpy as np

U=((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
P=1009
RING=((0,0),(1,-2),(1,1),(3,-3),(3,0),(4,-2))
CENTER=(2,-1)

def add(x,y):return x[0]+y[0],x[1]+y[1]
def sub(x,y):return x[0]-y[0],x[1]-y[1]
def dist(x,y):
    a,b=sub(x,y);return max(abs(a),abs(b),abs(a+b))
def ball(r):return {(i,j) for i in range(-r,r+1) for j in range(-r,r+1) if dist((i,j),(0,0))<=r}
B2=ball(2);R2=B2-ball(1)

def canonical(H):
    cases=[]
    for reflection in [False,True]:
        X=[(y,x) if reflection else (x,y) for x,y in H]
        for _ in range(6):
            h=min(X);cases.append(tuple(sorted(sub(x,h) for x in X)))
            X=[(-y,x+y) for x,y in X]
    return min(cases)

def rank_mod(A):
    A=A.copy()%P;r=0
    for c in range(A.shape[1]):
        k=next((k for k in range(r,A.shape[0]) if A[k,c]),None)
        if k is None:continue
        A[[r,k]]=A[[k,r]]
        A[r]=A[r]*pow(int(A[r,c]),-1,P)%P
        A[r+1:]=(A[r+1:]-A[r+1:,c,None]*A[r])%P
        r+=1
        if r==A.shape[0]:break
    return r

def matrices(H):
    V=sorted({add(h,v) for h in H for v in B2}-set(H));idx={v:i for i,v in enumerate(V)}
    def row(e,weights):
        a,b=e;a,b=2*a+b,a+2*b;z=[0]*(2*len(V))
        for x,w in weights.items():
            i=2*idx[x];z[i:i+2]=[a*w,b*w]
        return z
    M=[row(sub(y,x),{x:-1,y:1}) for x in V for e in U for y in [add(x,e)] if y in idx and x<y]
    N=[]
    for h in H:
        ring=[add(h,e) for e in U];assert all(x in idx for x in ring)
        for x in ring:
            weights={v:-1 for v in ring};weights[x]+=6
            N.append(row(sub(x,h),weights))
    return V,np.array(M,dtype=np.int64),np.array(N,dtype=np.int64)

if __name__=='__main__':
    print('Python',python_version(),'NumPy',np.__version__,'prime',P,flush=True)
    T={((0,0),)};counts=[1]
    for k in range(2,7):
        T={canonical(set(H)|{x}) for H in T for h in H for e in R2 for x in [add(h,e)] if all(dist(x,y)>=2 for y in H)}
        counts.append(len(T));print('shape count',k,len(T),flush=True)
    assert counts==[1,2,8,45,322,2859]
    bad=[]
    for H in sorted(T):
        V,M,N=matrices(H);r=rank_mod(M);d=M.shape[1]
        if r!=d-3:bad.append((H,r,d))
    assert bad==[(RING,94,98)],bad
    print('six shapes',len(T),'full infinitesimal rank',len(T)-len(bad),'exception',bad,flush=True)
    assert set(RING)=={add(CENTER,add(U[i],U[(i+1)%6])) for i in range(6)}
    V,M,N=matrices(RING);v=[]
    for x in V:
        a,b=sub(x,CENTER);v.extend((-a-2*b,2*a+b) if dist(x,CENTER)==1 else (0,0))
    v=np.array(v,dtype=np.int64)
    assert np.all(M@v==0)
    assert np.count_nonzero(N@v)==36
    print('exception center',CENTER,'Mv=0; nonzero Nv rows',np.count_nonzero(N@v),'max abs Nv',np.max(np.abs(N@v)),flush=True)
    print('all exact assertions passed',flush=True)
