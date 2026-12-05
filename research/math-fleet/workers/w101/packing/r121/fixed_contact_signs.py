"""Enumerate integer oblong tilings on fixed square sides and contact graphs.

Every cut satisfies A v + b s = e for a width-minus-height sign e in {-1,1}.
Exact left-kernel equations and modular projections on the inverse of a row
basis allow a meet-in-the-middle over the signs. Every candidate is then
checked using all cut equations, pairwise tile separation, and exact area.
"""
from collections import Counter,defaultdict
from itertools import chain,combinations
from math import gcd
import numpy as np
import sympy as sp
from scipy.linalg import qr

def cut_classes(g,axis,split):
    outer=max(z[1+axis]+z[3+axis] for z in g);segments=[]
    for _,x,y,w,h in g:
        p,z,d,t=(x,y,w,h) if axis==0 else (y,x,h,w)
        segments.extend(((p,z,z+t),(p+d,z,z+t)))
    parent=list(range(len(segments)))
    def root(i):
        while parent[i]!=i:
            parent[i]=parent[parent[i]];i=parent[i]
        return i
    for i,(p,l,r) in enumerate(segments):
        for j,(q,L,R) in enumerate(segments[:i]):
            if p!=q:continue
            if p in (0,outer) or max(l,L)<min(r,R) or (not split and max(l,L)==min(r,R)):
                parent[root(i)]=root(j)
    order=sorted({root(i) for i in range(len(parent))},key=lambda k:(segments[k][0],k))
    idx={r:i for i,r in enumerate(order)}
    return [idx[root(i)] for i in range(len(parent))],len(order)

def topology(g,xsplit,ysplit):
    g=sorted(g,key=lambda a:(a[1],a[2],a[3],a[4]))
    x,nx=cut_classes(g,0,xsplit);y,ny=cut_classes(g,1,ysplit)
    ribs=tuple(sorted((x[2*i],x[2*i+1],y[2*i],y[2*i+1]) for i in range(len(g))))
    return ribs,nx-2,ny-2

def signs(v):
    out=np.asarray([0],dtype=np.int64)
    for p in v:out=np.r_[out-int(p),out+int(p)]
    return out

def prepare(topo):
    ribs,nx,ny=topo;m=len(ribs);d=nx+ny
    eye=np.eye(d+1,dtype=np.int64);z=np.zeros(d+1,dtype=np.int64)
    X=[z,*eye[:nx],eye[-1]];Y=[z,*eye[nx:d],eye[-1]]
    E=np.array([X[r]-X[l]-Y[t]+Y[b] for l,r,b,t in ribs]);b=E[:,-1]
    if d>m:return
    piv=list(map(int,qr(E[:,:d].T,pivoting=True,mode='economic')[2][:d]))
    D=sp.Matrix(E[piv,:d])
    if D.det()==0:return
    inv,den=D.to_DM().inv_den();C=inv.to_Matrix();den=int(den)
    if den<0:den=-den;C=-C
    assert C*D==den*sp.eye(d)
    eq=[]
    for j in set(range(m))-set(piv):
        L=[0]*m;L[j]=-den
        for u,v in zip(piv,sp.Matrix([list(E[j,:d])])*C):L[u]=int(v)
        div=gcd(*L);L=[p//div for p in L]
        eq.append((0,L,sum(p*int(q) for p,q in zip(L,b))))
    for seed in (3,13,17):
        alpha=[(i*i*seed+i**3+7*seed*i)%53-26 for i in range(d)]
        L=[0]*m
        for j,v in zip(piv,sp.Matrix([alpha])*C):L[j]=int(v)%den
        div=gcd(den,*L);mod=den//div
        if mod==1:continue
        L=[p//div for p in L];eq.append((mod,L,sum(p*int(q) for p,q in zip(L,b))%mod))
    if not eq or max(abs(int(v)) for v in C)*d*500>2**62:return
    return E,b,piv,np.asarray(C.tolist(),dtype=np.int64),den,eq

def enumerate_fixed(topo,model,sides,cap,stats):
    E,b,piv,C,den,eq=model;ribs,nx,ny=topo;d=len(piv);m=len(ribs);mid=m//2
    left=[];right=[]
    for mod,L,coef in eq:
        a=signs(L[:mid]);r=signs(L[mid:])
        left.append(a%mod if mod else a)
        right.append(r%mod if mod else r)
    table=defaultdict(list)
    for i,x in enumerate(zip(*left)):table[x].append(i)
    rid=np.asarray(right,dtype=np.int64);exp=np.arange(m,dtype=np.int64)
    li,ri,bi,ti=(np.asarray(v,dtype=int) for v in zip(*ribs))
    for s in sides:
        if s*s<m*(m+1)*(m+2)//3:continue
        keys=[]
        for j,(mod,L,coef) in enumerate(eq):
            k=s*coef-rid[j];keys.append(k%mod if mod else k)
        for off in range(0,len(keys[0]),512):
            matches=[table.get(k,()) for k in zip(*(r[off:off+512] for r in keys))]
            ns=list(map(len,matches));count=sum(ns)
            if not count:continue
            im=np.fromiter(chain.from_iterable(matches),dtype=np.int64,count=count)
            jm=np.repeat(np.arange(off,off+len(ns)),ns)
            for it in range(0,count,2048):
                mm=im[it:it+2048] | (jm[it:it+2048]<<mid)
                e=2*((mm[:,None]>>exp)&1)-1
                v=(e[:,piv]-s*b[piv])@C.T
                ok=(v%den==0).all(axis=1)
                if not ok.any():continue
                v=v[ok]//den;e=e[ok];ok=(v@E[:,:d].T+s*b==e).all(axis=1)
                ok&=(v>=0).all(axis=1)&(v<=s).all(axis=1)
                if not ok.any():continue
                v=v[ok];z=np.zeros(len(v),dtype=np.int64);S=np.full(len(v),s)
                X=np.column_stack((z,v[:,:nx],S));Y=np.column_stack((z,v[:,nx:],S))
                W=X[:,ri]-X[:,li];H=Y[:,ti]-Y[:,bi];K=np.minimum(W,H)
                ok=(K>0).all(axis=1)&(K<=cap).all(axis=1)
                ok&=(np.diff(np.sort(K,axis=1),axis=1)>0).all(axis=1)
                ok&=(W*H).sum(axis=1)==s*s
                for j in np.flatnonzero(ok):
                    g=[(int(K[j,i]),int(X[j,l]),int(Y[j,bot]),int(W[j,i]),int(H[j,i])) for i,(l,r,bot,t) in enumerate(ribs)]
                    if any(not(x+w<=X2 or X2+W2<=x or y+h<=Y2 or Y2+H2<=y) for (_,x,y,w,h),(_,X2,Y2,W2,H2) in combinations(g,2)):continue
                    yield sum(1<<(k-1) for k,*_ in g),s,g
