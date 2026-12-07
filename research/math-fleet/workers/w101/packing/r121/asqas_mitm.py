"""Enumerate integer square deformations of a 34-tile contact network by MITM.

A*v + b*s = e, where interior cuts v and final square side s are integers
and e contains the width-height signs (+1 or -1). A one-dimensional left
kernel fixes s. Two modular projections of adj(A_basis) eliminate sign
pairs that would yield nonintegral cuts. Every surviving full integer
coordinate vector and its rectangles are checked again.
"""
import argparse
from collections import Counter,defaultdict
import gzip
import json
from math import gcd,isqrt
from itertools import chain
from pathlib import Path
import numpy as np
import sympy as sp
from scipy.linalg import qr
from asqas_networks import network,variants
from balance import check_box

def coefficients(g):
    topo=network(g);ribs,nx,ny=topo[:3];m=len(g);dim=nx+ny
    d=np.zeros((m,dim+1),dtype=int);eye=np.eye(dim+1,dtype=int);z=np.zeros(dim+1,dtype=int)
    X=[z,*eye[:nx],eye[-1]];Y=[z,*eye[nx:nx+ny],eye[-1]]
    for i,(l,r,b,t) in enumerate(ribs):d[i]=X[r]-X[l]-(Y[t]-Y[b])
    if dim != m-1:
        raise ValueError('Enumerator requires one independent side balance.')
    basis=list(map(int,qr(d[:,:dim].T,pivoting=True,mode="economic")[2][:dim]));tail=next(i for i in range(m) if i not in basis)
    A=sp.Matrix(d[basis,:dim])
    M,D=A.to_DM().inv_den();C=M.to_Matrix();den=int(D)
    if den<0:den=-den;C=-C
    assert C*A==den*sp.eye(dim)
    last=sp.Matrix([list(d[tail,:dim])]);lb=list(last*C)
    L=[0]*m;L[tail]=-den
    for i,x in zip(basis,lb):L[i]=int(x)
    gg=gcd(*L);L=[v//gg for v in L];b=list(map(int,d[:,-1]));c=sum(x*y for x,y in zip(L,b))
    if c<0:c=-c;L=[-v for v in L]
    assert sp.Matrix([L])*sp.Matrix(d[:,:dim])==sp.zeros(1,dim)
    return topo,basis,b,C,den,L,c

def sums(coeff):
    # All assignments in binary mask order: absent bit gives a -1 sign.
    out=np.array([0],dtype=np.int64)
    for v in coeff:
        out=np.concatenate((out-int(v),out+int(v)))
    return out


def projections(basis,b,C,den,L,c):
    result=[(c,L)]
    modulus=den*c
    for seed in (3,11):
        weights=[(seed*(j+1)**2+7*j*j*j+19*seed*j)%53-26 for j in range(C.rows)]
        row=[0]*len(L)
        for i,v in zip(basis,list(sp.Matrix([weights])*C)):row[i]=int(v)
        rhs=sum(v*q for v,q in zip(row,b))
        a=[(c*w-rhs*l)%modulus for w,l in zip(row,L)]
        div=gcd(modulus,*a)
        result.append((modulus//div,[v//div for v in a]))
    return result


def enumerate_network(g,cap,stats):
    topo,basis,b,C,den,L,c=coefficients(g)
    if not c:
        raise ValueError("This graph has zero offset in its side equation.")
    cols=len(L)
    mods=projections(basis,b,C,den,L,c)
    # Hold e[0] = +1 and negate all signs if the resulting s is negative.
    split=1+(cols-1)//2
    left=[];right=[]
    for mod,row in mods:
        left.append((sums(row[1:split])+row[0])%mod)
        right.append((-sums(row[split:]))%mod)
    buckets=defaultdict(list)
    for i,key in enumerate(zip(*left)):buckets[key].append(i)
    lim=isqrt(sum(k*(k+1) for k in range(cap-cols+1,cap+1)))
    assert max(abs(int(v)) for v in C)*len(basis)*(lim+1)<2**62
    min_side=isqrt(cols*(cols+1)*(cols+2)//3-1)+1
    ribs,nx,ny=topo[:3]
    L=np.array(L,dtype=np.int64);bb=np.array(b,dtype=np.int64)
    inv=np.array(C.tolist(),dtype=np.int64);bits=np.arange(cols,dtype=np.int64)
    ll=sums(L[1:split])+L[0];rr=sums(L[split:])
    lo,hi,bot,top=(np.asarray(v,dtype=int) for v in zip(*ribs))
    right_keys=list(zip(*right))
    for off in range(0,len(right_keys),2048):
        keys=right_keys[off:off+2048]
        ids=[buckets.get(key,()) for key in keys]
        sizes=[len(v) for v in ids];nc=sum(sizes)
        if not nc:continue
        stats["modular_matches"]+=nc
        ii=np.fromiter(chain.from_iterable(ids),dtype=np.int64,count=nc)
        jj=np.repeat(np.arange(off,off+len(keys)),sizes)
        totals=ll[ii]+rr[jj]
        side=np.abs(totals)//c
        ok=(totals%c==0)&(side>=min_side)&(side<=lim)&(side%2==0)
        if not ok.any():continue
        ii,jj,side,totals=ii[ok],jj[ok],side[ok],totals[ok]
        masks=1|(ii<<1)|(jj<<split)
        e=2*((masks[:,None]>>bits)&1)-1
        e*=np.sign(totals)[:,None]
        u=(e[:,basis]-side[:,None]*bb[basis])@inv.T
        ok=(u%den==0).all(axis=1)
        if not ok.any():continue
        v=u[ok]//den;e=e[ok];side=side[ok];stats["integer_cuts"]+=len(side)
        zero=np.zeros(len(side),dtype=np.int64)
        X=np.column_stack((zero,v[:,:nx],side));Y=np.column_stack((zero,v[:,nx:],side))
        W=X[:,hi]-X[:,lo];H=Y[:,top]-Y[:,bot];K=np.minimum(W,H)
        ok=((K>=1)&(K<=cap)&(W-H==e)).all(axis=1)
        ok&=(np.diff(np.sort(K,axis=1),axis=1)>0).all(axis=1)
        ok&=(X>=0).all(axis=1)&(Y>=0).all(axis=1)
        ok&=(X<=side[:,None]).all(axis=1)&(Y<=side[:,None]).all(axis=1)
        ok&=(W*H).sum(axis=1)==side*side
        for idx in np.flatnonzero(ok):
            s=int(side[idx])
            boxes=[(int(K[idx,q]),int(X[idx,lo[q]]),int(Y[idx,bot[q]]),
                    int(W[idx,q]),int(H[idx,q])) for q in range(cols)]
            try:check_box(s,s,boxes)
            except ValueError:continue
            yield sum(1<<(k-1) for k,x,y,w,h in boxes),s,boxes


def enumerate_panel(g,limit,cap):
    out={};stats=Counter()
    for i,layout in enumerate(variants(g,limit)):
        check_box(119,120,layout)
        stats["networks"]+=1
        for m,s,boxes in enumerate_network(layout,cap,stats):
            out.setdefault(m,(s,i,boxes))
        if (i+1)%16==0:print(json.dumps({"done":i+1,"inventories":len(out),**stats}),flush=True)
    return out,stats

if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--panel",type=int,required=True)
    p.add_argument("--variants",type=int,default=280)
    p.add_argument("--cap",type=int,default=200);p.add_argument("--out",required=True)
    a=p.parse_args()
    if a.panel==2:
        data=json.loads(Path(__file__).with_name("prefix-dissection-data.json").read_text())
        g=next(rec["tiles"] for rec in data["prefixes"] if rec["n"]==34)
    else:
        data=json.loads(Path(__file__).with_name("asqas34-figure6.json").read_text())
        g=data["figures"][a.panel]["tiles"]
    fixture=[(2,9,8,3,2),(3,12,13,4,3),(4,12,8,4,5),(5,7,10,5,6),
             (6,0,10,7,6),(7,9,0,7,8),(9,0,0,9,10)]
    assert any(m==382 and s==16 for m,s,_ in enumerate_network(fixture,20,Counter()))
    print(json.dumps({"positive_fixture":"side 16","mask":"382"}),flush=True)
    out,stats=enumerate_panel(g,a.variants,a.cap)
    with gzip.open(a.out,"wt",encoding="utf8") as f:
        for mask,(side,layout,boxes) in out.items():
            print(json.dumps([str(mask),side,layout,boxes],separators=(",",":")),file=f)
    print(json.dumps({"panel":a.panel,"cap":a.cap,"inventories":len(out),"counts":stats}),flush=True)
