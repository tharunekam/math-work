"""Independent exact integer replay (NumPy, doubled Cartesian coordinates).
Use the pinned variable_radix.json when supplied; --rebuild reconstructs the
pinned seed algorithm for the five inputs in a network-isolated environment.
The carry field is independently checked by physical vector energy, not by
repeating the JS carry recurrence.
"""
import itertools as it
import json, math, sys
from collections import Counter
import numpy as np


def norm(z):
    a,b=z
    return a*a-a*b+b*b


def product(z,t):
    a,b=z;c,d=t
    return (a*c-b*d,a*d+b*c-b*d)


def conjugate(z):
    a,b=z
    return (a-b,-b)


def seed(g):
    q=norm(g)
    if q==7:
        return [(-1,-1),(-1,0),(0,-1),(0,0),(0,1),(1,0),(1,1)]
    def reps(h):
        m=sum(map(abs,h))+2
        return [x for x in it.product(range(-m,m+1),repeat=2)
                if all(-q<=2*a<q for a in product(x,conjugate(h)))]
    def residue(x,h):
        return tuple(t%q for t in product(x,conjugate(h)))
    h=conjugate(g);rows={}
    for a,b in it.product(reps(g),reps(h)):
        x=tuple(t+u for t,u in zip(a,b));u,v=residue(x,g),residue(x,h)
        row=rows.setdefault(u,{})
        if v not in row or (norm(x),x)<(norm(row[v]),row[v]):row[v]=x
    matching={}
    def visit(u,seen):
        for v,x in sorted(rows[u].items(),key=lambda p:(norm(p[1]),p[1],p[0])):
            if v in seen:continue
            seen.add(v)
            if v not in matching or visit(matching[v][0],seen):
                matching[v]=(u,x);return True
        return False
    assert all(visit(u,set()) for u in sorted(rows))
    T=sorted(x for u,x in matching.values());assert len(T)==q
    return T


def rebuild():
    gs=[(3,1),(4,1),(5,2),(6,1),(18,11)]
    return [{'gs':gs[:3],'qs':list(map(norm,gs[:3])),'seeds':list(map(seed,gs[:3]))},
            *[{'gs':[g],'qs':[norm(g)],'seeds':[seed(g)]} for g in gs[3:]]]


def cart(T):
    a=np.asarray(T,dtype=np.int64)
    return np.column_stack((2*a[:,0]-a[:,1],a[:,1]))


def axial(T):
    assert np.all((T[:,0]+T[:,1])%2==0)
    return np.column_stack(((T[:,0]+T[:,1])//2,T[:,1]))


def square(T):
    v=T[...,0]**2+3*T[...,1]**2
    assert np.all(v%4==0)
    return v//4


def cmul(z,t):
    u,v=z[...,0],z[...,1];a,b=t[...,0],t[...,1]
    x=u*a-3*v*b;y=u*b+v*a
    assert np.all(x%2==0) and np.all(y%2==0)
    return np.stack((x//2,y//2),axis=-1)


def histogram(D,weights=None):
    m=int(np.max(np.abs(D)));s=2*m+1
    idx=(D[:,0]+m)*s+D[:,1]+m
    if weights is None:
        counts=np.bincount(idx,minlength=s*s).astype(np.int64)
    else:
        counts=np.zeros(s*s,dtype=np.int64);np.add.at(counts,idx,weights)
    nz=np.flatnonzero(counts)
    return np.column_stack((nz//s-m,nz%s-m)),counts[nz]


def moment_record(q,g,T):
    C=cart(T);D,d=histogram((C[:,None,:]-C[None,:,:]).reshape(-1,2))
    E,e=histogram((D[:,None,:]+D[None,:,:]).reshape(-1,2),(d[:,None]*d[None,:]).ravel())
    a,b=axial(E).T
    M=np.stack((np.ones(len(E),dtype=np.int64),a,b,a*a,a*b,b*b,a*a*a,a*a*b,a*b*b,b*b*b),axis=1)*e[:,None]
    tot=M.sum(axis=0);out=[]
    for h in [g,conjugate(g)]:
        root=(-h[0]*pow(h[1],-1,q))%q
        residues=(a+root*b)%q
        S=np.zeros((q,10),dtype=np.int64);np.add.at(S,residues,M)
        assert np.all(q*S==tot[None,:]) and int(tot[0])==q**4
        out.append(dict(classes=q,checks=10*q,total=[str(int(x)) for x in tot]))
    return dict(q=q,support=len(E),orientations=out)


def digest(vals):
    h=14695981039346656037
    for v in vals:
        for c in (str(int(v))+'\n').encode():h=((h^c)*1099511628211)&((1<<64)-1)
    return f'{h:016x}'


def palette(A,B):
    L=np.unique(square(A[:,None,:]-B[None,:,:]));assert L[0]>0
    return dict(K=len(L),gcd=int(np.gcd.reduce(L)),X=int(L[-1]),hash=digest(L))


def main(records):
    seeds={q:(g,T) for r in records for q,g,T in zip(r['qs'],r['gs'],r['seeds'])}
    moments=[moment_record(q,*seeds[q]) for q in sorted(seeds)]
    r=next(r for r in records if r['qs']==[7,13,19]);P=math.prod(r['qs']);n=(P-1)//2
    configs=[]
    for order in it.permutations(range(3)):
        for mask in range(4):
            G=[];T=[]
            for j,i in enumerate(order):
                g=cart([r['gs'][i]])[0];t=cart(r['seeds'][i])
                if j and mask>>(j-1)&1:g=g*np.array([1,-1]);t=t*np.array([1,-1])
                G.append(g);T.append(t)
            W=np.array([[0,0]],dtype=np.int64);p=np.zeros(1,dtype=np.int64)
            for j in range(3):
                w=np.array([2,0],dtype=np.int64)
                for i,g in enumerate(G):
                    if i!=j:w=cmul(w,g if i<j else g*np.array([1,-1]))
                W=(W[:,None,:]+cmul(w,T[j])[None,:,:]).reshape(-1,2)
                p=(p[:,None]+np.arange(len(T[j]))[None,:]).ravel()%2
            assert len(np.unique(W,axis=0))==P
            V,c=histogram((W[:,None,:]-W[None,:,:]).reshape(-1,2));E=int(c@c)
            A=W[p==0][:-1];B=W[p==1];assert len(A)==len(B)==n
            palettes={'digit':palette(A,B)}
            a,b=axial(W).T;pos=(a>0)|((a==0)&(b>0));neg=~pos&((a!=0)|(b!=0))
            assert pos.sum()==neg.sum()==n
            palettes['antipodal']=palette(W[pos],W[neg])
            for name,f in [('x',a),('y',b),('sum',a+b)]:
                A=W[f%2==0];B=W[f%2==1]
                if len(A)==n+1 and len(B)==n:A=A[:-1]
                elif len(B)==n+1 and len(A)==n:B=B[:-1]
                else:continue
                palettes[name]=palette(A,B)
            configs.append(dict(order=[r['qs'][i] for i in order],mask=mask,n=n,E=E,carry=E,vec=len(V),radius2=int(max(square(W))),palettes=palettes))
    return dict(moments=moments,configs=configs)


if __name__=='__main__':
    records=rebuild() if len(sys.argv)>1 and sys.argv[1]=='--rebuild' else json.load(open(sys.argv[1]))
    print(json.dumps(main(records),separators=(',',':')))
