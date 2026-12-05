from itertools import combinations, product
from math import isqrt
p=100003
assert all(p%d for d in range(2,isqrt(p)+1))
inv=lambda x:pow(x%p,-1,p)

def mul(u,v):
    a,b=u;c,d=v
    return ((a*c-b*d)%p,(a*d+b*c)%p)

def power(n):
    if n<0:
        x,y=power(-n);return x,-y%p
    u=(1,0);v=(3*inv(5)%p,4*inv(5)%p)
    while n:
        if n&1:u=mul(u,v)
        v=mul(v,v);n//=2
    return u

def raw(n,third=False):
    x,y=power(n)
    if third:x,y=-y%p,x
    assert (x*x+y*y)%p==1 and x!=0
    return (x,y,(x*x*x-3*x*y*y)%p)

def det(u,v):return (u[0]*v[1]-u[1]*v[0])%p

def rref(M):
    M=[r[:] for r in M];n=len(M[0]);row=0;piv=[]
    for j in range(n):
        k=next((i for i in range(row,len(M)) if M[i][j]%p),None)
        if k is None:continue
        M[row],M[k]=M[k],M[row]
        q=inv(M[row][j]);M[row]=[x*q%p for x in M[row]]
        for i in range(len(M)):
            if i!=row:
                q=M[i][j];M[i]=[(a-q*b)%p for a,b in zip(M[i],M[row])]
        piv.append(j);row+=1
    return M,piv

N=[raw(i) for i in range(1,6)]+[raw(i) for i in range(20,25)]+[raw(-21-k,True) for k in range(2,7)]
assert all(det(u,v)!=0 for u,v in combinations(N,2))
cells=[(i,j) for i in range(5) for j in range(5) if 2<=i+j<=6]
M=[];alphas=[];centers=[]
for i,j in cells:
    labels=(i,5+j,10+i+j-2);u,v,w=[N[k] for k in labels]
    d=det(u,v);x=(u[2]*v[1]-v[2]*u[1])*inv(d)%p;y=(u[0]*v[2]-v[0]*u[2])*inv(d)%p
    assert (w[0]*x+w[1]*y-w[2])%p==0
    alpha=(det(v,w),det(w,u),d);row=[0]*30
    for k,s in zip(labels,alpha):
        nx,ny,_=N[k];row[2*k]=s;row[2*k+1]=-s*(-ny*x+nx*y)%p
    M.append(row);alphas.append((labels,alpha));centers.append((x,y))
assert len(set(centers))==19
T,piv=rref(list(map(list,zip(*M))))
assert len(piv)==18
free=next(i for i in range(19) if i not in piv)
lam=[0]*19;lam[free]=1
for i,k in enumerate(piv):lam[k]=-T[i][free]%p
assert lam[cells.index((4,2))]!=0
assert all(sum(lam[i]*M[i][j] for i in range(19))%p==0 for j in range(30))
f=[0]*15
for (labels,alpha),(x,y),l in zip(alphas,centers,lam):
    for k,s in zip(labels,alpha):f[k]=(f[k]+l*s*(x*x+y*y))%p
# All raw normal lengths are 1, so the positive rational root is 1.
zeros=[sum(sum(s*v for s,v in zip(word,f[k:k+5]))%p==0 for word in product((1,-1),repeat=5)) for k in (0,5,10)]
_,columns=rref(M)
print('prime',p,'rank',len(piv),'columns',columns)
print('lambda',lam)
print('family stresses',f,'zero counts',zeros)
assert zeros==[0,0,0]
