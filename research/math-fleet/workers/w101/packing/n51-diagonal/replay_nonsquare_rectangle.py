"""Expand compact cut-sign witnesses against one original nonsquare Bouwkamp catalogue."""
from collections import defaultdict
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile
import argparse
import re
import json
import numpy as np
from nonsquare_rectangle_lifts import geometry, inverse_model
from scipy.linalg import qr

def check(source, signature_file, order, requested=None,gap=0,catalog=None):
    raw=Path(signature_file).read_bytes()
    length=(order+1+32+7)//8
    assert len(raw)%length==0
    by_network=defaultdict(list)
    for offset in range(0,len(raw),length):
        z=int.from_bytes(raw[offset:offset+length],"little")
        signs=z%2**order
        axis=(z>>order)&1
        line=z>>(order+1)
        by_network[line,axis].append(signs)
    masks=set(); cells=0; found=[]; entries=[]
    with ZipFile(source) as archive:
        file=archive.open(next(x for x in archive.namelist() if x.lower().endswith(".bkp")))
        for line,row in enumerate(file):
            if (line,0) not in by_network and (line,1) not in by_network:continue
            n,w,h,tail=row.split(None,3);n,w,h=map(int,(n,w,h));assert n==order
            groups=[list(map(int,s.split(b","))) for s in re.findall(rb"\(([0-9, ]+)\)",tail.split(b"*")[0])]
            source_boxes=geometry(w,h,groups)
            for axis in (0,1):
                if (line,axis) not in by_network:continue
                codes=by_network.pop((line,axis))
                ribs,D,nx,ny=inverse_model(source_boxes,w,h,axis)
                d=D.shape[1];piv=qr(D.T,pivoting=True,mode='economic')[2][:d];B=D[piv]
                den=abs(round(np.linalg.det(B)))
                A=np.rint(np.linalg.inv(B)*den).astype(np.int64)
                assert den and np.array_equal(A@B,den*np.eye(d,dtype=np.int64))
                signs=1-2*((np.array(codes,dtype=np.int64)[:,None]>>np.arange(n))&1)
                offset=gap*np.array([int(b==ny-1)-int(t==ny-1) for _,_,b,t in ribs],dtype=np.int64)
                nums=(signs-offset)[:,piv]@A.T
                assert (nums%den==0).all()
                z=nums//den
                assert np.array_equal(z@D.T+offset,signs)
                zero=np.zeros(len(codes),dtype=np.int64);side=z[:,-1]
                X=np.column_stack((zero,z[:,:nx-2],side))
                Y=np.column_stack((zero,z[:,nx-2:-1],side+gap))
                l,r,b,t=np.array(ribs).T
                x,y=X[:,l],Y[:,b];w0,h0=X[:,r]-x,Y[:,t]-y
                ks=np.minimum(w0,h0);ordered=np.sort(ks,axis=1)
                assert (ordered[:,0]>0).all() and (ordered[:,-1]<=126).all() and (np.diff(ordered)>0).all()
                assert (np.abs(w0-h0)==1).all() and (x>=0).all() and (y>=0).all()
                assert (x+w0<=side[:,None]).all() and (y+h0<=side[:,None]+gap).all()
                assert ((w0*h0).sum(axis=1)==side*(side+gap)).all()
                for i in range(n):
                    for j in range(i):
                        assert ((x[:,i]+w0[:,i]<=x[:,j])|(x[:,j]+w0[:,j]<=x[:,i])|
                                (y[:,i]+h0[:,i]<=y[:,j])|(y[:,j]+h0[:,j]<=y[:,i])).all()
                cells+=int((side*(side+gap)).sum())
                for i,labels in enumerate(ks):
                    mask=sum(1<<(int(k)-1) for k in labels)
                    assert mask not in masks;masks.add(mask)
                    if catalog is not None:entries.append((mask,int(side[i])))
                    if mask==requested:
                        found.append(dict(mask=f"{mask:x}",side=int(side[i]),sourceLine=line,axis=axis,
                            placements=[list(map(int,p)) for p in zip(labels,x[i],y[i],w0[i],h0[i])]))
    assert not by_network and len(masks)==len(raw)//length
    if catalog is not None:
        with Path(catalog).open('w') as out:
            for mask,side in sorted(entries):print(side,f'{mask:x}',file=out)
    return dict(sourceSHA256=sha256(Path(source).read_bytes()).hexdigest(),witnessSHA256=sha256(raw).hexdigest(),
                order=order,records=len(masks),totalTiledArea=cells,match=found)

if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("source");p.add_argument("signatures");p.add_argument("order",type=int)
    p.add_argument("--catalog");p.add_argument("--mask",type=lambda s:int(s,16));p.add_argument("--outer-gap",type=int,choices=(0,1),default=0)
    a=p.parse_args();print(json.dumps(check(a.source,a.signatures,a.order,a.mask,a.outer_gap,a.catalog)))
