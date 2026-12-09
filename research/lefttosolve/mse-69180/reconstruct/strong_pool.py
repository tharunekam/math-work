import argparse
from itertools import combinations
import json
import math
import numpy as np
from analyze import DIR,dif,mul
from metadata import classify,catalog
from spacing import distances_for,numeric
def make(name,threshold,angle,power_only):
    src=DIR/'extended-pool.bin';raw=src.read_bytes();n,m,ne=np.frombuffer(raw,dtype='<i4',count=3)
    off=(3+2*ne+n*n)*4
    legal=np.frombuffer(raw,np.uint8,count=m,offset=off).copy()
    collision=np.frombuffer(raw,np.uint8,count=m*m,offset=off+m).reshape(m,m).copy()
    exact=json.loads((DIR/'extended-pool-points.json').read_text())
    edges=np.asarray(list(combinations(range(n),2)))
    xyz=numeric(exact);catalogue=catalog()
    phi=(1,0);permitted=set()
    for k in range(10):permitted.add(phi);phi=mul(phi,(0,1))
    if power_only:
        for i,(a,b) in enumerate(edges):
            if legal[i] and classify(dif(exact[b],exact[a]),catalogue)[3] not in permitted:legal[i]=0
    cos=math.cos(math.radians(angle));d=xyz[edges[:,1]]-xyz[edges[:,0]];norm=np.linalg.norm(d,axis=1)
    for i,(shared,dist) in enumerate(distances_for(edges,xyz)):
        a,b=edges[i]
        incident=shared.copy();incident[i]=False
        mask=(edges[:,0]==a)|(edges[:,1]==b)
        result=np.where(mask,1.,-1.)*np.sum(d[i]*d,axis=1)/(norm[i]*norm)
        collision[i, (incident&(result>cos))|(~shared&(dist<threshold*threshold))]=1
    out=DIR/(name+'.bin')
    with out.open('wb') as f:f.write(raw[:off]);f.write(legal.tobytes());f.write(collision.tobytes())
    print('available',int(legal.sum()),'of',m,'threshold',threshold,'angle',angle,'powers only',power_only,'constraints',np.sum(collision)//2)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('name');p.add_argument('clearance',type=float);p.add_argument('angle',type=float);p.add_argument('--power-only',action='store_true');a=p.parse_args(); make(a.name,a.clearance,a.angle,a.power_only)
