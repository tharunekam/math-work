"""Replay conditional positive membership implications for every previously open short key."""
import argparse,array,base64,hashlib,json,sys,zlib
from pathlib import Path
from importlib.machinery import SourceFileLoader
N=2187
def sha(b):return hashlib.sha256(b).hexdigest()
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("geometry",type=Path);p.add_argument("source",type=Path);p.add_argument("out",type=Path);a=p.parse_args()
    g=SourceFileLoader("g",str(a.geometry/"verify-short-companion-pairs.py")).load_module()
    F=(a.geometry/"physical-1352-saturated.u8").read_bytes();raw=(a.geometry/"classes-1352.u32").read_bytes();K=array.array("I");K.frombytes(raw)
    if sys.byteorder!="little":K.byteswap()
    assert sha(F)=="155cedd988dac3abf156017a33bb0b325e9c3ec94fe4a48b4015e234eb3198e9" and sha(raw)=="76ebfc25d49f67978013a77db9b5e7d4541c1d9038ec93eda69abd203929efa4"
    known=dict(tuple(map(int,l.split())) for l in (a.geometry/"known.tsv").read_bytes().splitlines())
    roots=[];sites={};total=0
    for line in a.source.read_bytes().splitlines():
        w=iter(line.split());num=lambda:int(next(w))
        k,numchecks,gains=num(),num(),num();d,r=divmod(k,N);assert not r and d not in known and next(w)==b"P" and num()==gains
        ps=[(num(),num()) for _ in range(gains)];assert len({x for x,y in ps})==gains
        tot=num();total+=tot;parent={}
        def root(x):
            while x in parent:x=parent[x]
            return x
        signed=dict(known);signed[d]=0
        for _ in range(tot):
            m,x,y,z,t,src=[num() for j in range(6)]
            assert 0<=m<3481 and len({x,y,z})==3 and min(x,y,z)>=0 and max(x,y,z)<N
            assert F[src]==1 and root(K[src])==root(K[m*N+x])
            assert g.add(g.add(x,y),z)==t and all(signed.get(v)==t for v in [g.ax(x,y),g.ax(y,z),g.ax(z,x)])
            a1,b1=root(K[m*N+y]),root(K[m*N+z])
            if a1!=b1:parent[b1]=a1
        assert next(w,None) is None
        for x,y in ps:assert F[x]==0 and F[y]==1 and root(K[x])==root(K[y])
        roots.append(k);sites[k]=sorted(x for x,y in ps)
    expect=list(map(int,(a.geometry/"host-supply/global-short/roots.txt").read_text().split()))
    assert roots==expect and len(expect)==699 and sum(map(len,sites.values()))==23839
    proof=a.source.read_bytes();keys=json.dumps(sites,separators=(",",":")).encode()
    out=dict(condition="D393=1865 and the specified additional short direction",roots=len(roots),
        proved_incidence_implications=sum(map(len,sites.values())),distinct_physical_targets=len(set().union(*map(set,sites.values()))),
        verified_signed_links=total,physical_sha256=sha(F),classes_sha256=sha(raw),positive_sites_sha256=sha(keys),
        positive_sites_zlib_base64=base64.b64encode(zlib.compress(keys,9)).decode(),proof_sha256=sha(proof),
        proof_tsv_zlib_base64=base64.b64encode(zlib.compress(proof,9)).decode())
    a.out.write_text(json.dumps(out,separators=(",",":"))+"\n")
    print(out["proved_incidence_implications"],out["distinct_physical_targets"],total,len(proof))
if __name__=="__main__":main()
