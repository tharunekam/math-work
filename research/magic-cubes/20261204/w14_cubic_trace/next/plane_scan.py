"""Planes containing visible divisors of length five."""
from itertools import combinations_with_replacement
from collections import Counter
import sys
import numpy as np

def test(p,u):
    inv=lambda x:pow(int(x)%p,-1,p)
    om=next(a for a in range(2,p) if a**3%p==1)
    a,b=1,u; raw=[]
    for i in range(5):
        if i%2==0:raw.append((a,b))
        if i<4:
            x,y=a**3%p,b**3%p
            a,b=b*(2*x-y)*inv(x+y)%p,a*(2*y-x)*inv(x+y)%p
    A,B=[(raw[i][0]**3-raw[0][0]**3)%p for i in (1,2)]
    if not A*B*(A-B):raise ValueError('singular')
    def expansion(c0,rhs):
        c=[c0]
        for d in range(1,10):
            e=sum(x*y*c[d-i-j] for i,x in enumerate(c) for j,y in enumerate(c) if 0<=d-i-j<d)
            c.append((rhs.get(d,0)-e)*inv(3*c0*c0)%p)
        return c
    J=[];cc=[]
    for row in (0,1,2):
        for a in range(1 if row==2 else 3):
            for b in range(3):
                for c in range(3):
                    h,j,k=[(1 if row==2 else raw[i][row])*pow(om,e,p)%p for i,e in enumerate((a,b,c))]
                    if row==2:
                        jet=list(zip([1]+[0]*9,expansion(j,{3:A}),expansion(k,{3:B}),[0,1]+[0]*8))
                    else:
                        rhs={1:3*h*h,2:3*h,3:1}
                        jet=list(zip([h,1]+[0]*8,expansion(j,rhs),expansion(k,rhs),[1]+[0]*9))
                    J.append(jet)
                    cc.append(27*row+9*(-a%3)+3*(-b%3)+(-c%3))
    J=np.array(J,dtype=np.int64)
    tri=np.array(list(combinations_with_replacement(range(63),3)),dtype=np.int32)
    ke=np.zeros_like(tri)
    ke[:,1]=tri[:,0]==tri[:,1]
    ke[:,2]=(tri[:,0]==tri[:,2]).astype(int)+(tri[:,1]==tri[:,2])
    V=J[tri,ke]
    N=[]
    for i in range(4):
        a,b,c=[V[:,:,k] for k in range(4) if k!=i]
        N.append(((-1)**i*(a[:,0]*(b[:,1]*c[:,2]-c[:,1]*b[:,2])+b[:,0]*(c[:,1]*a[:,2]-a[:,1]*c[:,2])+c[:,0]*(a[:,1]*b[:,2]-b[:,1]*a[:,2])))%p)
    N=np.column_stack(N);N=N[np.any(N!=0,axis=1)]
    I=N[np.arange(len(N)),np.argmax(N!=0,axis=1)]
    N=np.unique(N*np.array([inv(i) for i in I])[:,None]%p,axis=0)
    inventory={}
    for st in range(0,len(N),200):
        ns=N[st:st+200]
        val=(ns@J.reshape((-1,4)).T%p).reshape((-1,63,10))
        m=np.argmax(val!=0,axis=2)
        assert np.all(np.any(val!=0,axis=2))
        for n,r in zip(ns,m):
            # A rational generic plane may pick up extra unpaired points on reduction.
            r=np.minimum(r,r[cc])
            if sum(r)<5:continue
            sig=tuple((int(i),int(v)) for i,v in enumerate(r) if v)
            inventory.setdefault(sig,[]).append(tuple(map(int,n)))
    return inventory

if __name__=='__main__':
    d=test(int(sys.argv[1]),int(sys.argv[2]))
    print('visible_total, nonzero_coeffs, w_nonzero')
    print(Counter((sum(m for i,m in v),sum(n!=0 for n in N[0]),int(N[0][-1]!=0)) for v,N in d.items()))
    for v,N in sorted(d.items()):
        if N[0][-1] and sum(n!=0 for n in N[0])>=3:print(v,N)
