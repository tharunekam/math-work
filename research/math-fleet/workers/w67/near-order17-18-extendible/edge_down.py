"""Classify all one-triple deletions of complete finite parent catalogues."""
import argparse,collections,gzip,hashlib,itertools,json,time
from pathlib import Path
import pynauty
from marked19 import make_graph,relabel,tuples
CONFIG={17:('parents17.gz',85,'67867f8a630f9c6a278625963dd8bcbb41257f0773d4006e5331fa406c677ed9',2028,405,335),
        18:('roster823.gz',102,'c8d03e2005eed1fcc5617f7c6305da317696f1e072eac743dc8cdcba59426257',823,485,405)}
p=argparse.ArgumentParser()
p.add_argument('--n',type=int,choices=CONFIG,required=True);p.add_argument('--first',type=int,default=0);p.add_argument('--past-last',type=int)
p.add_argument('--out',type=Path,required=True);args=p.parse_args();args.out.mkdir(exist_ok=True)
n=args.n;file,width,sha,number,m,upper=CONFIG[n]
base=gzip.decompress(Path(file).read_bytes());assert len(base)==width*number and hashlib.sha256(base).hexdigest()==sha
ps=[int.from_bytes(base[j:j+width],'little') for j in range(0,len(base),width)]
ts=tuples(n,3)
def encode(v,bits):
 return sum(x<<(i*bits) for i,x in enumerate(v)).to_bytes((len(v)*bits+7)//8,'little')
for first in range(args.first,min(args.past_last or number,number),20):
    hi=min(first+20,args.past_last or number,number);stem=args.out/f'{first:04d}-{hi:04d}'
    receipt=stem.with_suffix('.json');data=stem.with_suffix('.gz')
    if receipt.exists():
        info=json.loads(receipt.read_bytes());assert info['data_sha256']==hashlib.sha256(data.read_bytes()).hexdigest();continue
    start=time.monotonic();seen={};oc=0;hist=collections.Counter()
    for i in range(first,hi):
        H=ps[i];ids=[j for j,t in enumerate(ts) if H>>j&1];et=[ts[j] for j in ids]
        assert len(et)==m
        d=[sum(v in t for t in et) for v in range(n)]
        origin={v for v,z in enumerate(d) if z==m-upper}
        orbs=pynauty.autgrp(make_graph(n,et))[3][n:]
        cls={}
        for j,orb in enumerate(orbs):cls.setdefault(orb,j)
        for j in cls.values():
            K,pi=relabel(n,et[:j]+et[j+1:]);oc+=1
            if K in seen:continue
            a=len(origin.intersection(et[j]));hist[a]+=1
            seen[K]=(i,ids[j],pi,a)
    size=(n-1).bit_length();stream=bytearray()
    for face,(row,idx,perm,high_count) in sorted(seen.items()):
        stream+=face.to_bytes(width,'little')+row.to_bytes(2,'little')+idx.to_bytes(2,'little')+encode(perm,size)+bytes([high_count])
    packed=gzip.compress(stream,mtime=0);data.write_bytes(packed)
    rec={'n':n,'start':first,'stop':hi,'parents':hi-first,'edge_orbits':oc,'distinct_in_shard':len(seen),'extremal_deletions_histogram':hist,'data_sha256':hashlib.sha256(packed).hexdigest(),'seconds':round(time.monotonic()-start,2)}
    receipt.write_text(json.dumps(rec,sort_keys=True)+'\n');print(json.dumps(rec),flush=True)
