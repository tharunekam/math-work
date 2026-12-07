"""Recover primitive distinct k-by-2k square tilings from contact networks.

Orient each candidate domino on a fixed cut network. A square requires a
nonzero integer solution of one homogeneous width-height equation per tile.
Modulo three, both orientations give the same equation up to sign. Floating
determinants only select candidates; primitive integer cuts and the full
square tiling are verified independently for every saved witness.
"""
from collections import Counter
from math import gcd
import numpy as np
import sympy as sp
from lift import axis_segments

def patterns(side,height,g):
    seen=set()
    for split_x,split_y in ((True,True),(True,False),(False,True),(False,False)):
        X,nx=axis_segments(side,g,0,split_x);Y,ny=axis_segments(height,g,1,split_y)
        if nx+ny-3!=len(g):continue
        ribs=tuple((X[2*i],X[2*i+1],Y[2*i],Y[2*i+1]) for i in range(len(g)))
        if ribs not in seen:
            seen.add(ribs);yield ribs,nx-2,ny-2

def domino_network(ribs,nx,ny,cap,stats):
    m=len(ribs);eye=np.eye(m,dtype=np.int64);zero=np.zeros(m,dtype=np.int64)
    X=[zero,*eye[:nx],eye[-1]];Y=[zero,*eye[nx:nx+ny],eye[-1]]
    w=np.array([X[r]-X[l] for l,r,b,t in ribs])
    h=np.array([Y[t]-Y[b] for l,r,b,t in ribs])
    tall=2*w-h;wide=w-2*h
    # Modulo 3, tall = -wide. This filter is common to all 2**m orientations.
    if int(sp.Matrix(wide).det())%3:
        stats["eliminated_mod_three"]+=1;return
    masks=np.arange(m,dtype=np.int64)
    for start in range(0,1<<m,512):
        choices=np.arange(start,min(start+512,1<<m),dtype=np.int64)
        orient=(choices[:,None]>>masks)&1
        mat=tall+orient[:,:,None]*(wide-tall)
        det=np.linalg.det(mat)
        for j in np.flatnonzero(np.abs(det)<0.01):
            ns=sp.Matrix(mat[j]).nullspace()
            if len(ns)!=1 or ns[0][-1]==0:continue
            v=ns[0]
            den=sp.ilcm(*(c.q for c in v));v=[int(a*den) for a in v]
            if v[-1]<0:v=[-a for a in v]
            s=v[-1]
            if s<=0 or min(v)<0 or max(v)>s:continue
            assert all(a==0 for a in mat[j]@np.array(v,dtype=np.int64))
            XX=[0,*v[:nx],s];YY=[0,*v[nx:nx+ny],s]
            boxes=[]
            for l,r,b,t in ribs:
                W,H=XX[r]-XX[l],YY[t]-YY[b]
                k=min(W,H)
                if k<=0 or max(W,H)!=2*k:break
                boxes.append((k,XX[l],YY[b],W,H))
            if len(boxes)!=m or len({k for k,*_ in boxes})!=m:continue
            div=gcd(*(p[0] for p in boxes))
            if max(p[0] for p in boxes)>cap*div or s%div:continue
            if not all(a%div==0 for box in boxes for a in box):continue
            ss=s//div;bb=[tuple(a//div for a in box) for box in boxes]
            if sum(a*b for k,x,y,a,b in bb)!=ss*ss:continue
            if any(not(x+w<=X or X+W<=x or y+h<=Y or Y+H<=y) for i,(k,x,y,w,h) in enumerate(bb) for K,X,Y,W,H in bb[:i]):continue
            stat=sum(1<<(p[0]-1) for p in bb)
            yield stat,ss,bb
