"""Audit every forced-pair incidence on a self-translate witness for a single short sum."""
from pathlib import Path
import argparse,array,base64,collections,hashlib,json,sys,zlib
from importlib.machinery import SourceFileLoader
N=2187
def sha(b):return hashlib.sha256(b).hexdigest()
def main():
    p=argparse.ArgumentParser(description=__doc__)
    for k in ("geometry","mask","roots","tsv","out"):p.add_argument(k,type=Path)
    a=p.parse_args();g=SourceFileLoader("geom",str(a.geometry/"verify-short-companion-pairs.py")).load_module()
    F=(a.geometry/"physical-1352-saturated.u8").read_bytes();R=(a.geometry/"classes-1352.u32").read_bytes()
    assert sha(F)=="155cedd988dac3abf156017a33bb0b325e9c3ec94fe4a48b4015e234eb3198e9" and sha(R)=="76ebfc25d49f67978013a77db9b5e7d4541c1d9038ec93eda69abd203929efa4"
    K=array.array("I");K.frombytes(R)
    if sys.byteorder!="little":K.byteswap()
    known=dict(tuple(map(int,l.split())) for l in (a.geometry/"known.tsv").read_bytes().splitlines())
    mask=a.mask.read_bytes();assert sha(mask)=="88cd77d42fa5a48d400867629fc9781ce8e092683c6f79ebb713523e934f0e74"
    seen=[];stats=collections.Counter();proofs={}
    for line in a.tsv.read_bytes().splitlines():
        w=iter(line.split());k,ch,gn=map(int,(next(w),next(w),next(w)));seen.append(k)
        short,t=divmod(k,N);assert t==0 and short not in known and not mask[k//8]>>(k%8)&1
        mark=next(w).decode();stats[mark]+=1
        if mark=="U":assert next(w,None) is None;continue
        assert mark=="T"
        def get(n):return [int(next(w)) for _ in range(n)]
        m,r,sep,ext,n=get(5);overlap=get(n);assert n in (3,4) and len(set(overlap))==n
        assert 0<r<N and r<g.inv[r] and g.ax(ext,sep)==r and F[m*N+ext]==2
        sites={sep}|set(overlap)|{g.add(x,g.inv[r]) for x in overlap}
        pairs=[get(2) for _ in range(int(next(w)))];assert {x for x,y in pairs}=={m*N+x for x in sites}
        signed=dict(known);signed[short]=0;eq={}
        def root(v):
            while v in eq:v=eq[v]
            return v
        edges=[]
        for _ in range(int(next(w))):
            mi,x,y,z,s,src=get(6)
            assert all(0<=v<N for v in (x,y,z)) and len({x,y,z})==3 and 0<=mi<3481
            assert F[src]==1 and root(K[mi*N+x])==root(K[src])
            assert g.add(g.add(x,y),z)==s and all(signed.get(d)==s for d in (g.ax(x,y),g.ax(y,z),g.ax(z,x)))
            lhs,rhs=root(K[mi*N+y]),root(K[mi*N+z])
            if lhs!=rhs:eq[rhs]=lhs
            edges.append([mi,x,y,z,s,src])
        assert next(w,None) is None
        assert all(F[y]==1 and root(K[x])==root(K[y]) for x,y in pairs)
        reason=[]
        if n==3:
            x,y,z=overlap;s=g.add(g.add(x,y),z)
            for d in {g.ax(x,y),g.ax(y,z),g.ax(z,x)}:
                ix=N*d+s
                if d in signed and signed[d]!=s:reason.append(["signed",d,signed[d]])
                if mask[ix//8]>>(ix%8)&1:reason.append(["forbidden",d,s])
            assert reason
        proofs[k]=dict(mark=m,translate=r,positive_separator=sep,exterior=ext,overlap=overlap,positive_sources=pairs,
            noncollinear=reason,edges=edges)
    assert seen==list(map(int,a.roots.read_text().split())) and len(set(seen))==699
    raw=a.tsv.read_bytes()
    out=dict(condition="Specimen 323, original signed native host 7#1352",cases=len(seen),outcomes=dict(stats),proofs=proofs,
        mask_sha256=sha(mask),physical_sha256=sha(F),classes_sha256=sha(R),tsv_sha256=sha(raw),tsv_zlib_base64=base64.b64encode(zlib.compress(raw,9)).decode())
    a.out.write_text(json.dumps(out,separators=(",",":"))+"\n")
    print(dict(stats),len(proofs),sum(len(p["edges"]) for p in proofs.values()))
if __name__=="__main__":main()
