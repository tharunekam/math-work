from itertools import combinations
import json
from pathlib import Path
import sys
import numpy as np
from analyze import DIR
sys.path.insert(0,str(DIR.parent/'source-review'))
from port_check import generate,key,diff,vraw

def add_sockets(input_bin,out,strong=False):
    data=input_bin.read_bytes();n,m,ne=np.frombuffer(data,dtype='<i4',count=3)
    off=(3+2*ne+n*n)*4
    legal=np.frombuffer(data,np.uint8,count=m,offset=off)
    conflict=np.frombuffer(data,np.uint8,count=m*m,offset=off+m).reshape(m,m).copy()
    poolname='full-pool-points.json' if 'full' in input_bin.name else 'extended-pool-points.json'
    pts=list(map(vraw,json.loads((DIR/poolname).read_text())))
    edges=list(combinations(range(n),2));rays,_=generate()
    ix={k:i for i,k in enumerate(sorted(rays))}
    raw=DIR.parent/'source-review'/'compatible-rays.bin'
    net=np.fromfile(raw,dtype=np.uint8).reshape(len(ix),len(ix)) if strong else None
    endpoints=[[] for _ in pts]
    for i,(a,b) in enumerate(edges):
        if legal[i]:
            kb=key(diff(pts[b],pts[a]));ka=key(diff(pts[a],pts[b]))
            endpoints[a].append((i,ix[kb] if strong else rays[kb][1]))
            endpoints[b].append((i,ix[ka] if strong else rays[ka][1]))
    new=0
    for e in endpoints:
        for (i,fi),(j,fj) in combinations(e,2):
            if (not net[fi,fj]) if strong else (fi==fj):
                if not conflict[i,j]:new+=1
                conflict[i,j]=conflict[j,i]=1
    with out.open('wb') as f:f.write(data[:off+m]);f.write(conflict.tobytes())
    print('duplicate socket forbidden pairs added',new,flush=True)
if __name__=='__main__':add_sockets(Path(sys.argv[1]),Path(sys.argv[2]),"--strong" in sys.argv)
