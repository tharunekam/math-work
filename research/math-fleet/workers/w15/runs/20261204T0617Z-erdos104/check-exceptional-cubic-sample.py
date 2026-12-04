from itertools import product, combinations
from math import isqrt
assert all(100003 % d for d in range(2, isqrt(100003)+1))
p=100003
inv=lambda x:pow(x%p,-1,p)
a=16*inv(3)%p
b=(a-1)**2%p
A=-2*(a+1)%p
P=(1,8*inv(3)%p)
assert b*(A*A-4*b)%p!=0
assert (P[1]**2-P[0]**3-A*P[0]**2-b*P[0])%p==0

def add(Q,R):
    if Q is None:return R
    if R is None:return Q
    x,y=Q;u,v=R
    if x==u and (y+v)%p==0:return None
    s=((v-y)*inv(u-x) if x!=u else (3*x*x+2*A*x+b)*inv(2*y))%p
    z=(s*s-A-x-u)%p
    return z,(s*(x-z)-y)%p

def mul(n):
    if n<0:
        x,y=mul(-n);return x,-y%p
    Q=None; R=P
    while n:
        if n&1:Q=add(Q,R)
        R=add(R,R);n//=2
    return Q

def raw(n):
    x,y=mul(n)
    return (-4*x%p,2*y%p,(b-(a+1)*x)%p)

def det(U,V):return (U[0]*V[1]-U[1]*V[0])%p

def null(M):
    # right kernel by RREF
    M=[r[:] for r in M]; n=len(M[0]); row=0; piv=[]
    for j in range(n):
        k=next((i for i in range(row,len(M)) if M[i][j]%p),None)
        if k is None:continue
        M[row],M[k]=M[k],M[row]
        s=inv(M[row][j]);M[row]=[v*s%p for v in M[row]]
        for i in range(len(M)):
            if i!=row:
                s=M[i][j];M[i]=[(x-s*y)%p for x,y in zip(M[i],M[row])]
        piv.append(j);row+=1
    free=[j for j in range(n) if j not in piv];out=[]
    for j in free:
        v=[0]*n;v[j]=1
        for i,k in enumerate(piv):v[k]=-M[i][j]%p
        out.append(v)
    return row,out,piv

cells=[(i,j) for i in range(5) for j in range(5) if 2<=i+j<=6]
for a0,b0 in [(1,20)]:
    labels=[a0+i for i in range(5)]+[b0+j for j in range(5)]+[-a0-b0-k for k in range(2,7)]
    N=[raw(n) for n in labels]
    assert all(det(u,v)!=0 for u,v in combinations(N,2))
    M=[]; alphas=[]; centers=[]
    for i,j in cells:
        l=(i,5+j,10+i+j-2); u,v,w=[N[k] for k in l]
        d=det(u,v); cx=(u[2]*v[1]-v[2]*u[1])*inv(d)%p; cy=(u[0]*v[2]-v[0]*u[2])*inv(d)%p
        assert (w[0]*cx+w[1]*cy-w[2])%p==0
        alpha=[det(v,w),det(w,u),d];row=[0]*30
        for k,s in zip(l,alpha):
            nx,ny,_=N[k];row[2*k]=s;row[2*k+1]=(-s*(-ny*cx+nx*cy))%p
        M.append(row);alphas.append((l,alpha));centers.append((cx,cy))
    assert len(set(centers))==19
    rank,ker,_=null(list(map(list,zip(*M))))
    assert rank==18
    lam=ker[0];assert lam[cells.index((4,2))]!=0
    R=[0]*15
    for (l,alpha),(x,y),w in zip(alphas,centers,lam):
        for k,s in zip(l,alpha):R[k]=(R[k]+w*s*(x*x+y*y))%p
    # p=3 mod 4
    roots=[]
    for x,y,_ in N:
        q=(x*x+y*y)%p; z=pow(q,(p+1)//4,p);assert z*z%p==q and z!=0
        roots.append(z)
    f=[r*z%p for r,z in zip(R,roots)]
    counts=[]
    for k in (0,5,10):
        zeros=[s for s in product([1,-1],repeat=5) if sum(si*fi for si,fi in zip(s,f[k:k+5]))%p==0]
        counts.append(len(zeros))
    _,_,columns=null(M)
    print('a0,b0',a0,b0,'rank',rank,'columns',columns,'lambda',lam,'f',f,'zero counts',counts)
    assert counts==[0,0,0]

# Prime-to-prime torsion reduction proves that P is not rational torsion.
for p, expected in [(5,4),(7,3)]:
    a=16*inv(3)%p; b=(a-1)**2%p; A=-2*(a+1)%p
    assert b*(A*A-4*b)%p!=0
    P=(1,8*inv(3)%p)
    assert mul(expected) is None and all(mul(n) is not None for n in range(1,expected))
    print("good reduction order",p,expected)
