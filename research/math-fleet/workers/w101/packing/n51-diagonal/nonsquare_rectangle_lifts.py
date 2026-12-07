"""Construct square boards and oblong substitution donors from nonsquare Bouwkamp networks."""
import argparse
from collections import Counter,defaultdict
from functools import lru_cache
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path
import re
from zipfile import ZipFile
import numpy as np
from scipy.linalg import qr


def geometry(width,height,groups):
    floor=[0]*width
    boxes=[]
    for group in groups:
        base=min(floor)
        x=floor.index(base)
        for k in group:
            assert x+k<=width and base+k<=height and all(t==base for t in floor[x:x+k])
            boxes.append((k,x,base))
            floor[x:x+k]=[base+k]*k
            x+=k
    assert min(floor)==max(floor)==height
    return boxes


def segments(boxes,vertical,extent,split):
    edges=[]
    for k,x,y in boxes:
        a,b=(x,y) if vertical else (y,x)
        edges.extend(((a,b,b+k),(a+k,b,b+k)))
    parent=list(range(len(edges)))
    def root(i):
        while i!=parent[i]:
            parent[i]=parent[parent[i]]
            i=parent[i]
        return i
    for i,(p,a,b) in enumerate(edges):
        for j,(q,c,d) in enumerate(edges[:i]):
            if q!=p:continue
            delta=min(b,d)-max(a,c)
            if p in (0,extent) or delta>0 or (delta==0 and not split):
                parent[root(i)]=root(j)
    groups=sorted({root(i) for i in range(len(edges))},key=lambda j:(edges[j][0],j))
    index={v:i for i,v in enumerate(groups)}
    return tuple(index[root(i)] for i in range(len(edges))),len(groups)


@lru_cache(None)
def signs(n):
    return 1-2*((np.arange(1<<n,dtype=np.int64)[:,None]>>np.arange(n))&1)


def inverse_model(boxes,width,height,axis):
    xs,nx=segments(boxes,True,width,axis==0)
    ys,ny=segments(boxes,False,height,axis==1)
    ribs=tuple((xs[2*i],xs[2*i+1],ys[2*i],ys[2*i+1]) for i in range(len(boxes)))
    d=nx+ny-3
    D=np.zeros((len(boxes),d),dtype=np.int64)
    for i,(l,r,b,t) in enumerate(ribs):
        for j,coef,s,off in ((l,-1,nx,0),(r,1,nx,0),(b,1,ny,nx-2),(t,-1,ny,nx-2)):
            if j==s-1:D[i,-1]+=coef
            elif j>0:D[i,off+j-1]+=coef
    return ribs,D,nx,ny


def models(ribs,D,nx,ny,minimum,maximum,cap,gap,stats):
    m,d=D.shape
    if d>m:
        stats['underdetermined']+=1;return
    piv=qr(D.T,pivoting=True,mode='economic')[2][:d]
    B=D[piv]
    den=abs(round(np.linalg.det(B)))
    if not den:
        stats['singular']+=1;return
    A=np.rint(np.linalg.inv(B)*den).astype(np.int64)
    assert np.array_equal(A@B,den*np.eye(d,dtype=np.int64))
    # Integral cuts require left and right half sums to be opposite modulo den.
    h=d//2
    offset=gap*np.array([int(b==ny-1)-int(t==ny-1) for _,_,b,t in ribs],dtype=np.int64)
    L=signs(h)@A[:,:h].T-A@offset[piv]
    R=signs(d-h)@A[:,h:].T
    if L[:,-1].max()+R[:,-1].max()<minimum*den:return
    buckets=defaultdict(list)
    for i,key in enumerate((-R%den).tolist()):buckets[tuple(key)].append(i)
    if not buckets:return
    # Sort each matching bucket by the square side contribution.
    idx={}
    for k,inds in buckets.items():
        arr=np.array(inds)
        indices=arr[np.argsort(R[arr,-1])]
        idx[k]=(indices,R[indices,-1])
    Lidx=[];Ridx=[]
    for i,key in enumerate((L%den).tolist()):
        match=idx.get(tuple(key))
        if match is None:continue
        indices,side=match
        lo=side.searchsorted(minimum*den-L[i,-1]);hi=side.searchsorted(maximum*den-L[i,-1],side='right')
        if hi>lo:
            Lidx.extend([i]*(hi-lo));Ridx.extend(indices[lo:hi])
    if not Ridx:return
    stats['integer_cut_candidates']+=len(Ridx)
    RIB=np.array(ribs).T
    l,r,b,t=RIB
    for o in range(0,len(Ridx),8192):
        z=(L[Lidx[o:o+8192]]+R[Ridx[o:o+8192]])//den
        side=z[:,-1]
        cand=(np.abs(z@D.T+offset)==1).all(axis=1)&((side*(side+gap))%2==0)
        if not cand.any():continue
        side=side[cand];z=z[cand]
        zeros=np.zeros(len(z),dtype=np.int64)
        X=np.column_stack((zeros,z[:,:nx-2],side));Y=np.column_stack((zeros,z[:,nx-2:-1],side+gap))
        W=X[:,r]-X[:,l];H=Y[:,t]-Y[:,b]
        labs=np.minimum(W,H);ordered=np.sort(labs,axis=1)
        good=(ordered[:,0]>=1)&(ordered[:,-1]<=cap)&(np.diff(ordered)>0).all(axis=1)
        good&=(X>=0).all(axis=1)&(Y>=0).all(axis=1)&(X<=side[:,None]).all(axis=1)&(Y<=side[:,None]+gap).all(axis=1)
        good&=(W*H).sum(axis=1)==side*(side+gap)
        for q in np.flatnonzero(good):
            pts=[tuple(map(int,(labs[q,j],X[q,l[j]],Y[q,b[j]],W[q,j],H[q,j]))) for j in range(m)]
            if any(x<X+w2 and X<x+w and y<Y+h2 and Y<y+h for j,(_,x,y,w,h) in enumerate(pts) for _,X,Y,w2,h2 in pts[:j]):continue
            yield int(side[q]),pts


def main():
    p=argparse.ArgumentParser()
    p.add_argument('source');p.add_argument('output');p.add_argument('--cap',type=int,default=126)
    p.add_argument('--outer-gap',choices=(0,1),type=int,default=0)
    p.add_argument('--max-parent',type=int)
    p.add_argument('--start',type=int,default=0);p.add_argument('--stop',type=int)
    args=p.parse_args();stats=Counter();known=set()
    with ZipFile(args.source) as z,open(args.output,'w') as sink:
        source=z.open(next(n for n in z.namelist() if n.lower().endswith('.bkp')))
        for line,row in enumerate(source):
            if line<args.start:continue
            if args.stop is not None and line>=args.stop:break
            if not row.strip():continue
            m,width,height,rest=row.split(None,3);m,width,height=map(int,(m,width,height))
            groups=[list(map(int,s.split(b','))) for s in re.findall(rb'\(([0-9, ]+)\)',rest.split(b'*')[0])]
            sizes=sum(groups,[]);assert len(sizes)==m and sum(k*k for k in sizes)==width*height
            stats['networks']+=1
            minimum=isqrt(m*(m+1)*(m+2)//3-1)+1
            maximum=isqrt(sum(k*(k+1) for k in range(args.cap-m+1,args.cap+1)))
            minimum-=args.outer_gap
            if args.max_parent is not None:maximum=min(maximum,args.max_parent)
            if minimum*abs(width-height)>sum(sizes)+args.outer_gap*width:continue
            stats['aspect_survives']+=1
            boxes=geometry(width,height,groups);seen=set()
            for axis in (0,1):
                ribs,D,nx,ny=inverse_model(boxes,width,height,axis)
                if ribs in seen:continue
                seen.add(ribs);stats['models']+=1
                for side,pts in models(ribs,D,nx,ny,minimum,maximum,args.cap,args.outer_gap,stats):
                    mask=sum(1<<(k-1) for k,x,y,w,h in pts)
                    if (side,mask) in known:continue
                    known.add((side,mask));stats['unique']+=1
                    print(json.dumps([f'{mask:x}',side,line,axis,pts],separators=(',',':')),file=sink)
                sink.flush()
            if line%2000==0:print(json.dumps([line,stats]),flush=True)
    print(json.dumps(dict(stats)),flush=True)

if __name__=='__main__':main()
