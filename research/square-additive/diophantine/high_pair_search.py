"""Search mixtures of two independently enumerated extra points on each elliptic presentation."""
import os
import argparse,gzip,io,itertools,json,math,subprocess,time
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
from asymmetric_report import certificate
from exotic_d1 import root
from exotic_elliptic import plus
from marked_census import read_census
from pyth_elliptic_box import rational_multiple
from transpose_search import rational_square

def projections(point,l,r):
    if point is None:return [None,None]
    x=point[0]
    return [x,l*r/x if x else None]

def point(x,l,r):
    return (x,root(x)*root(x+l)*root(x+r))

def wide_rows(files,maps):
    pts=defaultdict(set)
    for f in files:
        for d,z,xx in json.loads(gzip.decompress(f.read_bytes())):pts[d,F(z)].update(map(F,xx))
    for ix,(gid,d,ext,known,sc,sh) in enumerate(json.loads(gzip.decompress(maps.read_bytes()))):
        old=list(map(F,known));l=F(d);ext=list(map(F,ext))
        for c,r in enumerate(ext):
            a,b=(g for i,g in enumerate(ext) if i!=c)
            xs=old+sorted(pts[d,r]-set(old))
            yield 3*ix+c,gid,(l,r,a,b),[point(x,l,r) for x in xs],F(sc),F(sh)

def blocks(entries,n=35):
    it=iter(entries)
    while b:=list(itertools.islice(it,n)):yield b

def stream(rows):
    lines=[]
    for i,gid,gaps,pts,sc,sh in rows:
        lines.append(' '.join(map(str,[i,*gaps,len(pts)])))
        lines.extend(f'{x} {y}' for x,y in pts)
    return ('\n'.join(lines)+'\n').encode()

def possible(points,values,l,r):
    a=l+r;b=l*r
    @lru_cache(None)
    def mult(j,n):return rational_multiple(points[j],n,a,b)
    @lru_cache(128)
    def mix(i,m,j,n):return plus(mult(i,m),mult(j,n),a,b)
    for i,j,m,n,k,mask in values:
        T=mix(i,m,j,n)
        if k:T=plus(T,mult((k-1)//2,1 if k%2 else -1),a,b)
        for branch,x in enumerate(projections(T,l,r)):
            if x is not None and (mask>>branch)&1:yield x,(i,j,m,n,k,branch)

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    for n in ['census','maps','binary','out']:ap.add_argument('--'+n,type=Path,required=True)
    ap.add_argument('--points',type=Path,nargs='+',required=True);ap.add_argument('--primes',type=int,default=34)
    ap.add_argument('--limit',type=int);ap.add_argument('--require-extra',type=int,choices=[0,1])
    ap.add_argument('--digest-only',action='store_true');o=ap.parse_args();start=time.monotonic();gs,info=read_census(o.census);rows=wide_rows(o.points,o.maps)
    if o.limit:rows=itertools.islice(rows,o.limit)
    counts=defaultdict(int);records=[];input_sha=sha256();raw_sha=sha256();results=[];near={};sample=[]
    rawpath=Path(str(o.out)+'.raw.gz')
    with (Path(os.devnull) if o.digest_only else rawpath).open('wb') as rawf,gzip.GzipFile(fileobj=rawf,mode='wb',filename='',mtime=0) as compressed:
        for batch in blocks(rows):
            if o.require_extra is None:wire=batch
            else:wire=[(i,gid,(l,r,(a,b)[o.require_extra],(a,b)[o.require_extra]),pts,sc,sh) for i,gid,(l,r,a,b),pts,sc,sh in batch]
            request=stream(wire);input_sha.update(request)
            output=subprocess.check_output([o.binary.resolve(),str(o.primes)],input=request)
            compressed.write(output);raw_sha.update(output);hits=defaultdict(list);summary={}
            for line in output.decode().splitlines():
                tag,*v=line.split();i,*bb=map(int,v)
                if tag=='hit':hits[i].append(bb);continue
                assert tag=='curve' and len(bb)==1+2*o.primes and bb[-1]==len(hits[i])
                summary[i]=bb[0]
            for i,gid,(l,r,a,b),pts,sc,sh in batch:
                assert summary[i]==math.comb(len(pts)-4,2)*72
                joined=set();zs=set();nexact=0;marked=gs[gid]['known'];cols=[z*z for z in gs[gid]['roots']]
                for x,code in possible(pts,hits[i],l,r):
                    if x in joined:continue
                    joined.add(x);nexact+=1
                    if not all(rational_square(x+c) for c in [0,l,r]):continue
                    v=sc*x+sh
                    yes=tuple(k for k,c in enumerate(cols) if rational_square(v+c))
                    if len(yes)<(5 if o.require_extra is None else 4):continue
                    zs.add(v)
                    if v in marked:continue
                    if len(yes)==5:
                        w=certificate([*marked,v],cols);results.append(w)
                        Path(str(o.out)+'.fifth.json').write_text(json.dumps(results)+'\n');print('FIVE',i,gid,json.dumps(w),flush=True)
                    elif (gid,v) not in near:
                        near[gid,v]=[gid,str(v),yes,i,code]
                row=[i,len(pts)-4,summary[i],len(hits[i]),nexact,len(zs)]
                records.append(row)
                for k,v in zip(['extra_chart_points','signed_vectors','native_survivors','exact_distinct_x','recovered_offsets'],row[1:]):counts[k]+=v
            if len(records)%700==0:print('curves',len(records),'native survivors',counts['native_survivors'],flush=True)
    st=dict(census=info,points=[[f.name,sha256(f.read_bytes()).hexdigest()] for f in o.points],maps_sha256=sha256(o.maps.read_bytes()).hexdigest(),
            curves=len(records),prime_count=o.primes,input_sha256=input_sha.hexdigest(),raw_sha256=raw_sha.hexdigest(),raw_retained=not o.digest_only,counts=counts,
            matched_single_extra=o.require_extra,records=records,near_rows=list(near.values()),witnesses=results,seconds=time.monotonic()-start)
    Path(str(o.out)+'.json').write_text(json.dumps(st,separators=(',',':'))+'\n')
    print(len(records),dict(counts),'additional rows',len(near),'witnesses',len(results),flush=True)
if __name__=='__main__':main()
