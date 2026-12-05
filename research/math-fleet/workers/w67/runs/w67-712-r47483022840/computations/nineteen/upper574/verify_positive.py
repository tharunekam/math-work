"""Digest-checked replay of every stored marked deletion and positive 485-edge witness."""
import argparse,collections,gzip,hashlib,itertools,json,struct
from pathlib import Path
p=argparse.ArgumentParser()
p.add_argument("--parents17",type=Path,required=True,help="gzip canonical published 85-byte masks")
p.add_argument("--marked",type=Path,required=True,help="gzip little-endian <HQ per marking")
p.add_argument("--parents18",type=Path,required=True,help="gzip 102-byte masks sorted ascending")
p.add_argument("--maps",type=Path,required=True,help="gzip JSON list of positive 485 gluing witnesses")
opt=p.parse_args()
def raw(f,h):
    b=gzip.decompress(f.read_bytes());assert hashlib.sha256(b).hexdigest()==h;return b
def fixed_masks(b,w):
    assert len(b)%w==0
    return [int.from_bytes(b[i:i+w],"little") for i in range(0,len(b),w)]
old=fixed_masks(raw(opt.parents17,"67867f8a630f9c6a278625963dd8bcbb41257f0773d4006e5331fa406c677ed9"),85)
new=fixed_masks(raw(opt.parents18,"c8d03e2005eed1fcc5617f7c6305da317696f1e072eac743dc8cdcba59426257"),102)
marks=list(struct.iter_unpack("<HQ",raw(opt.marked,"38ba7f8be0c26c02ee59d925e401ac92e845688f220ad658694a7f9a08d402f2")))
maps=json.loads(raw(opt.maps,"68e27e9fe3e414c76596ff3b2f9ee8568cfaa543d044ef18cc24f24b9e185788"))
assert len(old)==2028 and len(marks)==len(old)*17 and len(maps)==len(new)==823
T={n:list(itertools.combinations(range(n),3)) for n in [16,17,18]};P=list(itertools.combinations(range(16),2))
I={n:{t:i for i,t in enumerate(ts)} for n,ts in T.items()};PI={t:i for i,t in enumerate(P)}
def remap(edges,pi,pos):
    return sum(1<<pos[tuple(sorted(pi[v] for v in t))] for t in edges)
def support(x,arr):
    return [t for j,t in enumerate(arr) if (x>>j)&1]
cores={};links={}
for i,mask in enumerate(old):
    h=support(mask,T[17]);assert len(h)==405
    for u in range(17):
        k,p=marks[17*i+u];pi=tuple((p>>(4*v))&15 for v in range(16))
        assert sorted(pi)==list(range(16))
        def drop(t):return tuple(v-(v>u) for v in t if v!=u)
        core=remap([drop(t) for t in h if u not in t],pi,I[16])
        link=remap([drop(t) for t in h if u in t],pi,PI)
        if k in cores:assert cores[k]==core
        cores[k]=core;links[i,u]=(k,link)
assert len(cores)==11119 and [cores[x] for x in range(11119)]==sorted(set(cores.values()))
reached=set()
for k,rowP,uP,rowQ,uQ,perm,C,rename in maps:
    (kp,Pm),(kq,Qm)=links[rowP,uP],links[rowQ,uQ]
    assert k==kp==kq and sorted(perm)==list(range(16)) and sorted(rename)==list(range(18))
    hs=support(cores[k],T[16])
    assert remap(hs,perm,I[16])==cores[k]
    q=remap(support(Qm,P),perm,PI)
    H=hs+[(x,y,16) for x,y in support(Pm,P)]+[(x,y,17) for x,y in support(q,P)]+[(v,16,17) for v in range(16) if C>>v&1]
    assert len(set(H))==len(H)==485 and q&Pm&sum(1<<i for i,(x,y) in enumerate(P) if (C>>x)&(C>>y)&1)==0
    m=remap(H,rename,I[18])
    assert m in new and m not in reached
    reached.add(m)
    h=set(H)
    assert not any(all(t in h for t in itertools.combinations(Q,3)) for Q in itertools.combinations(range(18),4))
assert reached==set(new)
print(json.dumps({"marked_deletions_reconstructed":len(marks),"canonical_fibres":len(cores),"positive_485_witnesses_reconstructed":len(reached),"tested_quads_per_485_parent":3060}))
