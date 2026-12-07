"""Replay physical intersections of two different fragment planes after a single short assumption."""
import argparse,base64,hashlib,json,zlib
from pathlib import Path
from importlib.machinery import SourceFileLoader
N=2187
def sha(b):return hashlib.sha256(b).hexdigest()
def decode(s):return zlib.decompress(base64.b64decode(s))
def encode(data):return base64.b64encode(zlib.compress(data,9)).decode()
def main():
    p=argparse.ArgumentParser(description=__doc__)
    for n in ("geometry","proven_sites","frozen_mask","raw_result","out"):p.add_argument(n,type=Path)
    a=p.parse_args();g=SourceFileLoader("g",str(a.geometry/"verify-short-companion-pairs.py")).load_module()
    F=(a.geometry/"physical-1352-saturated.u8").read_bytes();assert sha(F)=="155cedd988dac3abf156017a33bb0b325e9c3ec94fe4a48b4015e234eb3198e9"
    given=json.loads(a.proven_sites.read_bytes());raw=decode(given["positive_sites_zlib_base64"]);assert sha(raw)==given["positive_sites_sha256"]
    gains={int(k):set(vs) for k,vs in json.loads(raw).items()};assert sum(map(len,gains.values()))==23839
    cold=json.loads(a.frozen_mask.read_bytes());mask=decode(cold["bitmask_zlib_base64"]);assert sha(mask)=="133eb972c27d37e1bcf953ae6541bf0ac565aa76345bf383b0970e3a42a5389a"
    fixed=dict(tuple(map(int,l.split())) for l in (a.geometry/"known.tsv").read_bytes().splitlines())
    updates=[];new=bytearray(mask);seen=set();proved={};checks=0
    for l in a.raw_result.read_bytes().splitlines():
        w=iter(l.split());take=lambda n:[int(next(w)) for _ in range(n)]
        k,ng,hits,npos,nneg=take(5);assert k not in seen and k%N==0 and len(gains[k])==ng;seen.add(k);checks+=hits
        if not npos and not nneg:assert next(w,None) is None;continue
        local=dict(fixed);local[k//N]=0;cases=[]
        def interior(m,x):return F[m*N+x]==1 or m*N+x in gains[k]
        for j in range(npos+nneg):
            target,m,n,r,x,y,z,side,p,e=take(10)
            assert m!=n or r and all(0<=q<N for q in (r,x,y,z,p,e));assert len({x,y,z})==3
            assert all(interior(m,pt) and interior(n,g.add(pt,r)) for pt in (x,y,z))
            # Translating the left plane by r gives the common triple in the right plane.
            if side==0:assert g.add(p,r)==e and interior(m,p) and F[n*N+e]==2
            else:assert side==1 and g.add(e,r)==p and interior(n,p) and F[m*N+e]==2
            s=g.add(g.add(x,y),z);axes={g.ax(x,y),g.ax(x,z),g.ax(y,z)}
            assert target==N*min(axes)+s
            reason=[]
            for d in sorted(axes):
                ix=N*d+s
                if d in local and s!=local[d]:reason.append(["existing_signed_sum",d,local[d]])
                if mask[ix//8]>>(ix%8)&1:reason.append(["existing_exclusion",d,s])
            assert bool(reason)==(j>=npos)
            cases.append(dict(required=target,left_mark=m,right_mark=n,shift=r,left_common=[x,y,z],
                separator_source_side=side,interior_point=p,exterior_point=e,conflicts=reason))
        assert next(w,None) is None;proved[k]=cases
        if nneg:
            assert not new[k//8]>>(k%8)&1;new[k//8]|=1<<(k%8);updates.append(k)
    assert seen==gains.keys()
    surviving={str(k):[q["required"] for q in cs] for k,cs in proved.items() if k not in updates}
    document=dict(condition="Original native 7#1352 and one extra short direction",prior_signed_sha256=sha(mask),
        physical_sha256=sha(F),positive_site_archive_sha256=sha(a.proven_sites.read_bytes()),case_count=len(seen),
        compared_alignments=checks,proved_signed_consequences=proved,newly_excluded_short_keys=sorted(updates),
        additional_implications_for_unexcluded_shorts=surviving,updated_cells=sum(n.bit_count() for n in new),
        bitmask_sha256=sha(new),bitmask_zlib_base64=encode(new))
    a.out.write_text(json.dumps(document,separators=(",",":"))+"\n")
    print("short exclusions",[k//N for k in sorted(updates)],"remaining implications",surviving,document["updated_cells"],sha(new))
if __name__=="__main__":main()
