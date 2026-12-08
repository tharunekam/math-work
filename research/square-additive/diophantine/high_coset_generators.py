"""Certify extra three-square points outside the entire marked subgroup by good-prime images."""
import argparse,gzip,json,math,subprocess,time
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from exotic_d1 import root
from marked_four_lattice import pplus
from pyth_elliptic_box import modpoint,modrat

def curve_rows(points,maps):
    data={(int(d),F(z)):list(map(F,xs)) for d,z,xs in json.loads(gzip.decompress(points.read_bytes()))}
    for i,(gid,d,rr,known,scale,shift) in enumerate(json.loads(gzip.decompress(maps.read_bytes()))):
        extras=list(map(F,rr));old=list(map(F,known))
        for j,z in enumerate(extras):
            other=[v for k,v in enumerate(extras) if k!=j]
            fresh=sorted(set(data[d,z])-set(old));xs=old+fresh
            pts=[(x,root(x)*root(x+d)*root(x+z)) for x in xs]
            yield 3*i+j,gid,(F(d),z,*other),pts,(F(scale),F(shift))

def subgroup(pts,p,l,r):
    H={None}
    for s in pts:
        if s in H:continue
        previous=frozenset(H);t=s
        while t not in H:
            H.update(pplus(u,t,p,(l+r)%p,l*r%p) for u in previous)
            t=pplus(t,s,p,(l+r)%p,l*r%p)
    return H

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    for k in ['points','maps','binary','out']:ap.add_argument('--'+k,required=True,type=Path)
    ap.add_argument('--reuse-raw',action='store_true');ap.add_argument('--primes',type=int,default=40);o=ap.parse_args();rows=list(curve_rows(o.points,o.maps));stream=[]
    for i,gid,gaps,pts,gauge in rows:
        stream.append(' '.join(map(str,[i,*gaps,len(pts)])));stream.extend(f'{x} {y}' for x,y in pts)
    req=('\n'.join(stream)+'\n').encode();del stream
    start=time.monotonic();raw=gzip.decompress(Path(str(o.out)+'.raw.gz').read_bytes()) if o.reuse_raw else subprocess.check_output([o.binary.resolve(),str(o.primes)],input=req)
    Path(str(o.out)+'.raw.gz').write_bytes(gzip.compress(raw,mtime=0));outside={};finished=0
    groups={}
    for line in raw.decode().splitlines():
        typ,*fields=line.split();v=list(map(int,fields))
        if typ=='outside':
            i,k,p,size,x,y=v;assert 4<=k<len(rows[i][3]);key=i,p
            if key not in groups:
                l,r=map(lambda z:modrat(z,p),rows[i][2][:2]);assert l and r and l!=r
                groups[key]=subgroup([modpoint(T,p) for T in rows[i][3][:4]],p,l,r)
            H=groups[key];T=modpoint(rows[i][3][k],p)
            assert len(H)==size and T==(x,y) and T not in H
            outside.setdefault(i,[]).append((k,p,size));continue
        assert typ=='chart';i,n,npr,c=v
        assert n==len(rows[i][3])-4 and c==len(outside.get(i,[])) and npr<=o.primes;finished+=1
    assert finished==len(rows)
    st=dict(points_sha256=sha256(o.points.read_bytes()).hexdigest(),maps_sha256=sha256(o.maps.read_bytes()).hexdigest(),
            prime_limit=o.primes,charts=len(rows),total_extra_points=sum(len(x[3])-4 for x in rows),presentations_with_outside=len(outside),
            certified_outside=sum(map(len,outside.values())),good_prime_subgroups_verified=len(groups),native_input_sha256=sha256(req).hexdigest(),
            native_output_sha256=sha256(raw).hexdigest(),seconds=time.monotonic()-start,outside=outside)
    Path(str(o.out)+'.json.gz').write_bytes(gzip.compress((json.dumps(st,separators=(',',':'))+'\n').encode(),mtime=0))
    print(st['charts'],st['total_extra_points'],st['certified_outside'],st['presentations_with_outside'],flush=True)
if __name__=='__main__':main()
